import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block54528
theorem hp675823 : Nat.Prime 675823 := by norm_num
theorem hc1675823 : (K28Cubic.c1 : ZMod 675823) ≠ 0 := by decide
theorem hpExp675823 : ¬ 675823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 675823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp675827 : Nat.Prime 675827 := by norm_num
theorem hc1675827 : (K28Cubic.c1 : ZMod 675827) ≠ 0 := by decide
theorem hpExp675827 : ¬ 675827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 675827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp675839 : Nat.Prime 675839 := by norm_num
theorem hc1675839 : (K28Cubic.c1 : ZMod 675839) ≠ 0 := by decide
theorem hpExp675839 : ¬ 675839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 675839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp675841 : Nat.Prime 675841 := by norm_num
theorem hc1675841 : (K28Cubic.c1 : ZMod 675841) ≠ 0 := by decide
theorem hpExp675841 : ¬ 675841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 675841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp675863 : Nat.Prime 675863 := by norm_num
theorem hc1675863 : (K28Cubic.c1 : ZMod 675863) ≠ 0 := by decide
theorem hpExp675863 : ¬ 675863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 675863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp675881 : Nat.Prime 675881 := by norm_num
theorem hc1675881 : (K28Cubic.c1 : ZMod 675881) ≠ 0 := by decide
theorem hpExp675881 : ¬ 675881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 675881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp675889 : Nat.Prime 675889 := by norm_num
theorem hc1675889 : (K28Cubic.c1 : ZMod 675889) ≠ 0 := by decide
theorem hpExp675889 : ¬ 675889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 675889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp675929 : Nat.Prime 675929 := by norm_num
theorem hc1675929 : (K28Cubic.c1 : ZMod 675929) ≠ 0 := by decide
theorem hpExp675929 : ¬ 675929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 675929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp675931 : Nat.Prime 675931 := by norm_num
theorem hc1675931 : (K28Cubic.c1 : ZMod 675931) ≠ 0 := by decide
theorem hpExp675931 : ¬ 675931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 675931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp675977 : Nat.Prime 675977 := by norm_num
theorem hc1675977 : (K28Cubic.c1 : ZMod 675977) ≠ 0 := by decide
theorem hpExp675977 : ¬ 675977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 675977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp675979 : Nat.Prime 675979 := by norm_num
theorem hc1675979 : (K28Cubic.c1 : ZMod 675979) ≠ 0 := by decide
theorem hpExp675979 : ¬ 675979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 675979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp676007 : Nat.Prime 676007 := by norm_num
theorem hc1676007 : (K28Cubic.c1 : ZMod 676007) ≠ 0 := by decide
theorem hpExp676007 : ¬ 676007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 676007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp676031 : Nat.Prime 676031 := by norm_num
theorem hc1676031 : (K28Cubic.c1 : ZMod 676031) ≠ 0 := by decide
theorem hpExp676031 : ¬ 676031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 676031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp676037 : Nat.Prime 676037 := by norm_num
theorem hc1676037 : (K28Cubic.c1 : ZMod 676037) ≠ 0 := by decide
theorem hpExp676037 : ¬ 676037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 676037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp676043 : Nat.Prime 676043 := by norm_num
theorem hc1676043 : (K28Cubic.c1 : ZMod 676043) ≠ 0 := by decide
theorem hpExp676043 : ¬ 676043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 676043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp676061 : Nat.Prime 676061 := by norm_num
theorem hc1676061 : (K28Cubic.c1 : ZMod 676061) ≠ 0 := by decide
theorem hpExp676061 : ¬ 676061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 676061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp676069 : Nat.Prime 676069 := by norm_num
theorem hc1676069 : (K28Cubic.c1 : ZMod 676069) ≠ 0 := by decide
theorem hpExp676069 : ¬ 676069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 676069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp676099 : Nat.Prime 676099 := by norm_num
theorem hc1676099 : (K28Cubic.c1 : ZMod 676099) ≠ 0 := by decide
theorem hpExp676099 : ¬ 676099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 676099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp676103 : Nat.Prime 676103 := by norm_num
theorem hc1676103 : (K28Cubic.c1 : ZMod 676103) ≠ 0 := by decide
theorem hpExp676103 : ¬ 676103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 676103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp676111 : Nat.Prime 676111 := by norm_num
theorem hc1676111 : (K28Cubic.c1 : ZMod 676111) ≠ 0 := by decide
theorem hpExp676111 : ¬ 676111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 676111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp676171 : Nat.Prime 676171 := by norm_num
theorem hc1676171 : (K28Cubic.c1 : ZMod 676171) ≠ 0 := by decide
theorem hpExp676171 : ¬ 676171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 676171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp676211 : Nat.Prime 676211 := by norm_num
theorem hc1676211 : (K28Cubic.c1 : ZMod 676211) ≠ 0 := by decide
theorem hpExp676211 : ¬ 676211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 676211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp676217 : Nat.Prime 676217 := by norm_num
theorem hc1676217 : (K28Cubic.c1 : ZMod 676217) ≠ 0 := by decide
theorem hpExp676217 : ¬ 676217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 676217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp676219 : Nat.Prime 676219 := by norm_num
theorem hc1676219 : (K28Cubic.c1 : ZMod 676219) ≠ 0 := by decide
theorem hpExp676219 : ¬ 676219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 676219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp676241 : Nat.Prime 676241 := by norm_num
theorem hc1676241 : (K28Cubic.c1 : ZMod 676241) ≠ 0 := by decide
theorem hpExp676241 : ¬ 676241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 676241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp676259 : Nat.Prime 676259 := by norm_num
theorem hc1676259 : (K28Cubic.c1 : ZMod 676259) ≠ 0 := by decide
theorem hpExp676259 : ¬ 676259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 676259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp676279 : Nat.Prime 676279 := by norm_num
theorem hc1676279 : (K28Cubic.c1 : ZMod 676279) ≠ 0 := by decide
theorem hpExp676279 : ¬ 676279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 676279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp676289 : Nat.Prime 676289 := by norm_num
theorem hc1676289 : (K28Cubic.c1 : ZMod 676289) ≠ 0 := by decide
theorem hpExp676289 : ¬ 676289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 676289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp676297 : Nat.Prime 676297 := by norm_num
theorem hc1676297 : (K28Cubic.c1 : ZMod 676297) ≠ 0 := by decide
theorem hpExp676297 : ¬ 676297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 676297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp676337 : Nat.Prime 676337 := by norm_num
theorem hc1676337 : (K28Cubic.c1 : ZMod 676337) ≠ 0 := by decide
theorem hpExp676337 : ¬ 676337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 676337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp676339 : Nat.Prime 676339 := by norm_num
theorem hc1676339 : (K28Cubic.c1 : ZMod 676339) ≠ 0 := by decide
theorem hpExp676339 : ¬ 676339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 676339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp676363 : Nat.Prime 676363 := by norm_num
theorem hc1676363 : (K28Cubic.c1 : ZMod 676363) ≠ 0 := by decide
theorem hpExp676363 : ¬ 676363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 676363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp676391 : Nat.Prime 676391 := by norm_num
theorem hc1676391 : (K28Cubic.c1 : ZMod 676391) ≠ 0 := by decide
theorem hpExp676391 : ¬ 676391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 676391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp676409 : Nat.Prime 676409 := by norm_num
theorem hc1676409 : (K28Cubic.c1 : ZMod 676409) ≠ 0 := by decide
theorem hpExp676409 : ¬ 676409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 676409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp676463 : Nat.Prime 676463 := by norm_num
theorem hc1676463 : (K28Cubic.c1 : ZMod 676463) ≠ 0 := by decide
theorem hpExp676463 : ¬ 676463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 676463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp676493 : Nat.Prime 676493 := by norm_num
theorem hc1676493 : (K28Cubic.c1 : ZMod 676493) ≠ 0 := by decide
theorem hpExp676493 : ¬ 676493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 676493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp676589 : Nat.Prime 676589 := by norm_num
theorem hc1676589 : (K28Cubic.c1 : ZMod 676589) ≠ 0 := by decide
theorem hpExp676589 : ¬ 676589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 676589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp676601 : Nat.Prime 676601 := by norm_num
theorem hc1676601 : (K28Cubic.c1 : ZMod 676601) ≠ 0 := by decide
theorem hpExp676601 : ¬ 676601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 676601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp676649 : Nat.Prime 676649 := by norm_num
theorem hc1676649 : (K28Cubic.c1 : ZMod 676649) ≠ 0 := by decide
theorem hpExp676649 : ¬ 676649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 676649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp676661 : Nat.Prime 676661 := by norm_num
theorem hc1676661 : (K28Cubic.c1 : ZMod 676661) ≠ 0 := by decide
theorem hpExp676661 : ¬ 676661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 676661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp676679 : Nat.Prime 676679 := by norm_num
theorem hc1676679 : (K28Cubic.c1 : ZMod 676679) ≠ 0 := by decide
theorem hpExp676679 : ¬ 676679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 676679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp676703 : Nat.Prime 676703 := by norm_num
theorem hc1676703 : (K28Cubic.c1 : ZMod 676703) ≠ 0 := by decide
theorem hpExp676703 : ¬ 676703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 676703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp676721 : Nat.Prime 676721 := by norm_num
theorem hc1676721 : (K28Cubic.c1 : ZMod 676721) ≠ 0 := by decide
theorem hpExp676721 : ¬ 676721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 676721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp676727 : Nat.Prime 676727 := by norm_num
theorem hc1676727 : (K28Cubic.c1 : ZMod 676727) ≠ 0 := by decide
theorem hpExp676727 : ¬ 676727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 676727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp676733 : Nat.Prime 676733 := by norm_num
theorem hc1676733 : (K28Cubic.c1 : ZMod 676733) ≠ 0 := by decide
theorem hpExp676733 : ¬ 676733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 676733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp676751 : Nat.Prime 676751 := by norm_num
theorem hc1676751 : (K28Cubic.c1 : ZMod 676751) ≠ 0 := by decide
theorem hpExp676751 : ¬ 676751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 676751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp676763 : Nat.Prime 676763 := by norm_num
theorem hc1676763 : (K28Cubic.c1 : ZMod 676763) ≠ 0 := by decide
theorem hpExp676763 : ¬ 676763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 676763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp676771 : Nat.Prime 676771 := by norm_num
theorem hc1676771 : (K28Cubic.c1 : ZMod 676771) ≠ 0 := by decide
theorem hpExp676771 : ¬ 676771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 676771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp676807 : Nat.Prime 676807 := by norm_num
theorem hc1676807 : (K28Cubic.c1 : ZMod 676807) ≠ 0 := by decide
theorem hpExp676807 : ¬ 676807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 676807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp676829 : Nat.Prime 676829 := by norm_num
theorem hc1676829 : (K28Cubic.c1 : ZMod 676829) ≠ 0 := by decide
theorem hpExp676829 : ¬ 676829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 676829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp676891 : Nat.Prime 676891 := by norm_num
theorem hc1676891 : (K28Cubic.c1 : ZMod 676891) ≠ 0 := by decide
theorem hpExp676891 : ¬ 676891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 676891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp676903 : Nat.Prime 676903 := by norm_num
theorem hc1676903 : (K28Cubic.c1 : ZMod 676903) ≠ 0 := by decide
theorem hpExp676903 : ¬ 676903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 676903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp676909 : Nat.Prime 676909 := by norm_num
theorem hc1676909 : (K28Cubic.c1 : ZMod 676909) ≠ 0 := by decide
theorem hpExp676909 : ¬ 676909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 676909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp676919 : Nat.Prime 676919 := by norm_num
theorem hc1676919 : (K28Cubic.c1 : ZMod 676919) ≠ 0 := by decide
theorem hpExp676919 : ¬ 676919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 676919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp676927 : Nat.Prime 676927 := by norm_num
theorem hc1676927 : (K28Cubic.c1 : ZMod 676927) ≠ 0 := by decide
theorem hpExp676927 : ¬ 676927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 676927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp676943 : Nat.Prime 676943 := by norm_num
theorem hc1676943 : (K28Cubic.c1 : ZMod 676943) ≠ 0 := by decide
theorem hpExp676943 : ¬ 676943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 676943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp676961 : Nat.Prime 676961 := by norm_num
theorem hc1676961 : (K28Cubic.c1 : ZMod 676961) ≠ 0 := by decide
theorem hpExp676961 : ¬ 676961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 676961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp676967 : Nat.Prime 676967 := by norm_num
theorem hc1676967 : (K28Cubic.c1 : ZMod 676967) ≠ 0 := by decide
theorem hpExp676967 : ¬ 676967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 676967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp676979 : Nat.Prime 676979 := by norm_num
theorem hc1676979 : (K28Cubic.c1 : ZMod 676979) ≠ 0 := by decide
theorem hpExp676979 : ¬ 676979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 676979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp676981 : Nat.Prime 676981 := by norm_num
theorem hc1676981 : (K28Cubic.c1 : ZMod 676981) ≠ 0 := by decide
theorem hpExp676981 : ¬ 676981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 676981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp676987 : Nat.Prime 676987 := by norm_num
theorem hc1676987 : (K28Cubic.c1 : ZMod 676987) ≠ 0 := by decide
theorem hpExp676987 : ¬ 676987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 676987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp677011 : Nat.Prime 677011 := by norm_num
theorem hc1677011 : (K28Cubic.c1 : ZMod 677011) ≠ 0 := by decide
theorem hpExp677011 : ¬ 677011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 677011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp677021 : Nat.Prime 677021 := by norm_num
theorem hc1677021 : (K28Cubic.c1 : ZMod 677021) ≠ 0 := by decide
theorem hpExp677021 : ¬ 677021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 677021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp677041 : Nat.Prime 677041 := by norm_num
theorem hc1677041 : (K28Cubic.c1 : ZMod 677041) ≠ 0 := by decide
theorem hpExp677041 : ¬ 677041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 677041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp677077 : Nat.Prime 677077 := by norm_num
theorem hc1677077 : (K28Cubic.c1 : ZMod 677077) ≠ 0 := by decide
theorem hpExp677077 : ¬ 677077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 677077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp677081 : Nat.Prime 677081 := by norm_num
theorem hc1677081 : (K28Cubic.c1 : ZMod 677081) ≠ 0 := by decide
theorem hpExp677081 : ¬ 677081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 677081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp677107 : Nat.Prime 677107 := by norm_num
theorem hc1677107 : (K28Cubic.c1 : ZMod 677107) ≠ 0 := by decide
theorem hpExp677107 : ¬ 677107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 677107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp677111 : Nat.Prime 677111 := by norm_num
theorem hc1677111 : (K28Cubic.c1 : ZMod 677111) ≠ 0 := by decide
theorem hpExp677111 : ¬ 677111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 677111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp677113 : Nat.Prime 677113 := by norm_num
theorem hc1677113 : (K28Cubic.c1 : ZMod 677113) ≠ 0 := by decide
theorem hpExp677113 : ¬ 677113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 677113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp677119 : Nat.Prime 677119 := by norm_num
theorem hc1677119 : (K28Cubic.c1 : ZMod 677119) ≠ 0 := by decide
theorem hpExp677119 : ¬ 677119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 677119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp677147 : Nat.Prime 677147 := by norm_num
theorem hc1677147 : (K28Cubic.c1 : ZMod 677147) ≠ 0 := by decide
theorem hpExp677147 : ¬ 677147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 677147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp677167 : Nat.Prime 677167 := by norm_num
theorem hc1677167 : (K28Cubic.c1 : ZMod 677167) ≠ 0 := by decide
theorem hpExp677167 : ¬ 677167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 677167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp677177 : Nat.Prime 677177 := by norm_num
theorem hc1677177 : (K28Cubic.c1 : ZMod 677177) ≠ 0 := by decide
theorem hpExp677177 : ¬ 677177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 677177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp677213 : Nat.Prime 677213 := by norm_num
theorem hc1677213 : (K28Cubic.c1 : ZMod 677213) ≠ 0 := by decide
theorem hpExp677213 : ¬ 677213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 677213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp677227 : Nat.Prime 677227 := by norm_num
theorem hc1677227 : (K28Cubic.c1 : ZMod 677227) ≠ 0 := by decide
theorem hpExp677227 : ¬ 677227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 677227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp677231 : Nat.Prime 677231 := by norm_num
theorem hc1677231 : (K28Cubic.c1 : ZMod 677231) ≠ 0 := by decide
theorem hpExp677231 : ¬ 677231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 677231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp677233 : Nat.Prime 677233 := by norm_num
theorem hc1677233 : (K28Cubic.c1 : ZMod 677233) ≠ 0 := by decide
theorem hpExp677233 : ¬ 677233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 677233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp677239 : Nat.Prime 677239 := by norm_num
theorem hc1677239 : (K28Cubic.c1 : ZMod 677239) ≠ 0 := by decide
theorem hpExp677239 : ¬ 677239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 677239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp677323 : Nat.Prime 677323 := by norm_num
theorem hc1677323 : (K28Cubic.c1 : ZMod 677323) ≠ 0 := by decide
theorem hpExp677323 : ¬ 677323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 677323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp677333 : Nat.Prime 677333 := by norm_num
theorem hc1677333 : (K28Cubic.c1 : ZMod 677333) ≠ 0 := by decide
theorem hpExp677333 : ¬ 677333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 677333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp677357 : Nat.Prime 677357 := by norm_num
theorem hc1677357 : (K28Cubic.c1 : ZMod 677357) ≠ 0 := by decide
theorem hpExp677357 : ¬ 677357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 677357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp677371 : Nat.Prime 677371 := by norm_num
theorem hc1677371 : (K28Cubic.c1 : ZMod 677371) ≠ 0 := by decide
theorem hpExp677371 : ¬ 677371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 677371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp677441 : Nat.Prime 677441 := by norm_num
theorem hc1677441 : (K28Cubic.c1 : ZMod 677441) ≠ 0 := by decide
theorem hpExp677441 : ¬ 677441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 677441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp677447 : Nat.Prime 677447 := by norm_num
theorem hc1677447 : (K28Cubic.c1 : ZMod 677447) ≠ 0 := by decide
theorem hpExp677447 : ¬ 677447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 677447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp677461 : Nat.Prime 677461 := by norm_num
theorem hc1677461 : (K28Cubic.c1 : ZMod 677461) ≠ 0 := by decide
theorem hpExp677461 : ¬ 677461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 677461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp677471 : Nat.Prime 677471 := by norm_num
theorem hc1677471 : (K28Cubic.c1 : ZMod 677471) ≠ 0 := by decide
theorem hpExp677471 : ¬ 677471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 677471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp677473 : Nat.Prime 677473 := by norm_num
theorem hc1677473 : (K28Cubic.c1 : ZMod 677473) ≠ 0 := by decide
theorem hpExp677473 : ¬ 677473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 677473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp677531 : Nat.Prime 677531 := by norm_num
theorem hc1677531 : (K28Cubic.c1 : ZMod 677531) ≠ 0 := by decide
theorem hpExp677531 : ¬ 677531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 677531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp677533 : Nat.Prime 677533 := by norm_num
theorem hc1677533 : (K28Cubic.c1 : ZMod 677533) ≠ 0 := by decide
theorem hpExp677533 : ¬ 677533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 677533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp677561 : Nat.Prime 677561 := by norm_num
theorem hc1677561 : (K28Cubic.c1 : ZMod 677561) ≠ 0 := by decide
theorem hpExp677561 : ¬ 677561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 677561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp677563 : Nat.Prime 677563 := by norm_num
theorem hc1677563 : (K28Cubic.c1 : ZMod 677563) ≠ 0 := by decide
theorem hpExp677563 : ¬ 677563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 677563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp677627 : Nat.Prime 677627 := by norm_num
theorem hc1677627 : (K28Cubic.c1 : ZMod 677627) ≠ 0 := by decide
theorem hpExp677627 : ¬ 677627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 677627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp677647 : Nat.Prime 677647 := by norm_num
theorem hc1677647 : (K28Cubic.c1 : ZMod 677647) ≠ 0 := by decide
theorem hpExp677647 : ¬ 677647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 677647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp677681 : Nat.Prime 677681 := by norm_num
theorem hc1677681 : (K28Cubic.c1 : ZMod 677681) ≠ 0 := by decide
theorem hpExp677681 : ¬ 677681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 677681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp677683 : Nat.Prime 677683 := by norm_num
theorem hc1677683 : (K28Cubic.c1 : ZMod 677683) ≠ 0 := by decide
theorem hpExp677683 : ¬ 677683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 677683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp677687 : Nat.Prime 677687 := by norm_num
theorem hc1677687 : (K28Cubic.c1 : ZMod 677687) ≠ 0 := by decide
theorem hpExp677687 : ¬ 677687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 677687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp677717 : Nat.Prime 677717 := by norm_num
theorem hc1677717 : (K28Cubic.c1 : ZMod 677717) ≠ 0 := by decide
theorem hpExp677717 : ¬ 677717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 677717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp677737 : Nat.Prime 677737 := by norm_num
theorem hc1677737 : (K28Cubic.c1 : ZMod 677737) ≠ 0 := by decide
theorem hpExp677737 : ¬ 677737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 677737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp677779 : Nat.Prime 677779 := by norm_num
theorem hc1677779 : (K28Cubic.c1 : ZMod 677779) ≠ 0 := by decide
theorem hpExp677779 : ¬ 677779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 677779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp677791 : Nat.Prime 677791 := by norm_num
theorem hc1677791 : (K28Cubic.c1 : ZMod 677791) ≠ 0 := by decide
theorem hpExp677791 : ¬ 677791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 677791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp677813 : Nat.Prime 677813 := by norm_num
theorem hc1677813 : (K28Cubic.c1 : ZMod 677813) ≠ 0 := by decide
theorem hpExp677813 : ¬ 677813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 677813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp677827 : Nat.Prime 677827 := by norm_num
theorem hc1677827 : (K28Cubic.c1 : ZMod 677827) ≠ 0 := by decide
theorem hpExp677827 : ¬ 677827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 677827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp677891 : Nat.Prime 677891 := by norm_num
theorem hc1677891 : (K28Cubic.c1 : ZMod 677891) ≠ 0 := by decide
theorem hpExp677891 : ¬ 677891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 677891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp677927 : Nat.Prime 677927 := by norm_num
theorem hc1677927 : (K28Cubic.c1 : ZMod 677927) ≠ 0 := by decide
theorem hpExp677927 : ¬ 677927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 677927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp677947 : Nat.Prime 677947 := by norm_num
theorem hc1677947 : (K28Cubic.c1 : ZMod 677947) ≠ 0 := by decide
theorem hpExp677947 : ¬ 677947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 677947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp677953 : Nat.Prime 677953 := by norm_num
theorem hc1677953 : (K28Cubic.c1 : ZMod 677953) ≠ 0 := by decide
theorem hpExp677953 : ¬ 677953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 677953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp677959 : Nat.Prime 677959 := by norm_num
theorem hc1677959 : (K28Cubic.c1 : ZMod 677959) ≠ 0 := by decide
theorem hpExp677959 : ¬ 677959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 677959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp678037 : Nat.Prime 678037 := by norm_num
theorem hc1678037 : (K28Cubic.c1 : ZMod 678037) ≠ 0 := by decide
theorem hpExp678037 : ¬ 678037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 678037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp678047 : Nat.Prime 678047 := by norm_num
theorem hc1678047 : (K28Cubic.c1 : ZMod 678047) ≠ 0 := by decide
theorem hpExp678047 : ¬ 678047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 678047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp678061 : Nat.Prime 678061 := by norm_num
theorem hc1678061 : (K28Cubic.c1 : ZMod 678061) ≠ 0 := by decide
theorem hpExp678061 : ¬ 678061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 678061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp678077 : Nat.Prime 678077 := by norm_num
theorem hc1678077 : (K28Cubic.c1 : ZMod 678077) ≠ 0 := by decide
theorem hpExp678077 : ¬ 678077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 678077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp678101 : Nat.Prime 678101 := by norm_num
theorem hc1678101 : (K28Cubic.c1 : ZMod 678101) ≠ 0 := by decide
theorem hpExp678101 : ¬ 678101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 678101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp678133 : Nat.Prime 678133 := by norm_num
theorem hc1678133 : (K28Cubic.c1 : ZMod 678133) ≠ 0 := by decide
theorem hpExp678133 : ¬ 678133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 678133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp678203 : Nat.Prime 678203 := by norm_num
theorem hc1678203 : (K28Cubic.c1 : ZMod 678203) ≠ 0 := by decide
theorem hpExp678203 : ¬ 678203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 678203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp678217 : Nat.Prime 678217 := by norm_num
theorem hc1678217 : (K28Cubic.c1 : ZMod 678217) ≠ 0 := by decide
theorem hpExp678217 : ¬ 678217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 678217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp678229 : Nat.Prime 678229 := by norm_num
theorem hc1678229 : (K28Cubic.c1 : ZMod 678229) ≠ 0 := by decide
theorem hpExp678229 : ¬ 678229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 678229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp678329 : Nat.Prime 678329 := by norm_num
theorem hc1678329 : (K28Cubic.c1 : ZMod 678329) ≠ 0 := by decide
theorem hpExp678329 : ¬ 678329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 678329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp678343 : Nat.Prime 678343 := by norm_num
theorem hc1678343 : (K28Cubic.c1 : ZMod 678343) ≠ 0 := by decide
theorem hpExp678343 : ¬ 678343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 678343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp678367 : Nat.Prime 678367 := by norm_num
theorem hc1678367 : (K28Cubic.c1 : ZMod 678367) ≠ 0 := by decide
theorem hpExp678367 : ¬ 678367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 678367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp678371 : Nat.Prime 678371 := by norm_num
theorem hc1678371 : (K28Cubic.c1 : ZMod 678371) ≠ 0 := by decide
theorem hpExp678371 : ¬ 678371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 678371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp678401 : Nat.Prime 678401 := by norm_num
theorem hc1678401 : (K28Cubic.c1 : ZMod 678401) ≠ 0 := by decide
theorem hpExp678401 : ¬ 678401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 678401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp678407 : Nat.Prime 678407 := by norm_num
theorem hc1678407 : (K28Cubic.c1 : ZMod 678407) ≠ 0 := by decide
theorem hpExp678407 : ¬ 678407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 678407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp678421 : Nat.Prime 678421 := by norm_num
theorem hc1678421 : (K28Cubic.c1 : ZMod 678421) ≠ 0 := by decide
theorem hpExp678421 : ¬ 678421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 678421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp678463 : Nat.Prime 678463 := by norm_num
theorem hc1678463 : (K28Cubic.c1 : ZMod 678463) ≠ 0 := by decide
theorem hpExp678463 : ¬ 678463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 678463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp678499 : Nat.Prime 678499 := by norm_num
theorem hc1678499 : (K28Cubic.c1 : ZMod 678499) ≠ 0 := by decide
theorem hpExp678499 : ¬ 678499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 678499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp678533 : Nat.Prime 678533 := by norm_num
theorem hc1678533 : (K28Cubic.c1 : ZMod 678533) ≠ 0 := by decide
theorem hpExp678533 : ¬ 678533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 678533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp678553 : Nat.Prime 678553 := by norm_num
theorem hc1678553 : (K28Cubic.c1 : ZMod 678553) ≠ 0 := by decide
theorem hpExp678553 : ¬ 678553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 678553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp678563 : Nat.Prime 678563 := by norm_num
theorem hc1678563 : (K28Cubic.c1 : ZMod 678563) ≠ 0 := by decide
theorem hpExp678563 : ¬ 678563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 678563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp678577 : Nat.Prime 678577 := by norm_num
theorem hc1678577 : (K28Cubic.c1 : ZMod 678577) ≠ 0 := by decide
theorem hpExp678577 : ¬ 678577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 678577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp678581 : Nat.Prime 678581 := by norm_num
theorem hc1678581 : (K28Cubic.c1 : ZMod 678581) ≠ 0 := by decide
theorem hpExp678581 : ¬ 678581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 678581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp678593 : Nat.Prime 678593 := by norm_num
theorem hc1678593 : (K28Cubic.c1 : ZMod 678593) ≠ 0 := by decide
theorem hpExp678593 : ¬ 678593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 678593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp678599 : Nat.Prime 678599 := by norm_num
theorem hc1678599 : (K28Cubic.c1 : ZMod 678599) ≠ 0 := by decide
theorem hpExp678599 : ¬ 678599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 678599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp678607 : Nat.Prime 678607 := by norm_num
theorem hc1678607 : (K28Cubic.c1 : ZMod 678607) ≠ 0 := by decide
theorem hpExp678607 : ¬ 678607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 678607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp678649 : Nat.Prime 678649 := by norm_num
theorem hc1678649 : (K28Cubic.c1 : ZMod 678649) ≠ 0 := by decide
theorem hpExp678649 : ¬ 678649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 678649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp678653 : Nat.Prime 678653 := by norm_num
theorem hc1678653 : (K28Cubic.c1 : ZMod 678653) ≠ 0 := by decide
theorem hpExp678653 : ¬ 678653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 678653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp678659 : Nat.Prime 678659 := by norm_num
theorem hc1678659 : (K28Cubic.c1 : ZMod 678659) ≠ 0 := by decide
theorem hpExp678659 : ¬ 678659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 678659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp678719 : Nat.Prime 678719 := by norm_num
theorem hc1678719 : (K28Cubic.c1 : ZMod 678719) ≠ 0 := by decide
theorem hpExp678719 : ¬ 678719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 678719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp678721 : Nat.Prime 678721 := by norm_num
theorem hc1678721 : (K28Cubic.c1 : ZMod 678721) ≠ 0 := by decide
theorem hpExp678721 : ¬ 678721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 678721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp678731 : Nat.Prime 678731 := by norm_num
theorem hc1678731 : (K28Cubic.c1 : ZMod 678731) ≠ 0 := by decide
theorem hpExp678731 : ¬ 678731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 678731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp678761 : Nat.Prime 678761 := by norm_num
theorem hc1678761 : (K28Cubic.c1 : ZMod 678761) ≠ 0 := by decide
theorem hpExp678761 : ¬ 678761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 678761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp678763 : Nat.Prime 678763 := by norm_num
theorem hc1678763 : (K28Cubic.c1 : ZMod 678763) ≠ 0 := by decide
theorem hpExp678763 : ¬ 678763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 678763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp678767 : Nat.Prime 678767 := by norm_num
theorem hc1678767 : (K28Cubic.c1 : ZMod 678767) ≠ 0 := by decide
theorem hpExp678767 : ¬ 678767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 678767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp678773 : Nat.Prime 678773 := by norm_num
theorem hc1678773 : (K28Cubic.c1 : ZMod 678773) ≠ 0 := by decide
theorem hpExp678773 : ¬ 678773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 678773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp678809 : Nat.Prime 678809 := by norm_num
theorem hc1678809 : (K28Cubic.c1 : ZMod 678809) ≠ 0 := by decide
theorem hpExp678809 : ¬ 678809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 678809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp678823 : Nat.Prime 678823 := by norm_num
theorem hc1678823 : (K28Cubic.c1 : ZMod 678823) ≠ 0 := by decide
theorem hpExp678823 : ¬ 678823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 678823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp678829 : Nat.Prime 678829 := by norm_num
theorem hc1678829 : (K28Cubic.c1 : ZMod 678829) ≠ 0 := by decide
theorem hpExp678829 : ¬ 678829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 678829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp678871 : Nat.Prime 678871 := by norm_num
theorem hc1678871 : (K28Cubic.c1 : ZMod 678871) ≠ 0 := by decide
theorem hpExp678871 : ¬ 678871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 678871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp678883 : Nat.Prime 678883 := by norm_num
theorem hc1678883 : (K28Cubic.c1 : ZMod 678883) ≠ 0 := by decide
theorem hpExp678883 : ¬ 678883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 678883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp678901 : Nat.Prime 678901 := by norm_num
theorem hc1678901 : (K28Cubic.c1 : ZMod 678901) ≠ 0 := by decide
theorem hpExp678901 : ¬ 678901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 678901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp678907 : Nat.Prime 678907 := by norm_num
theorem hc1678907 : (K28Cubic.c1 : ZMod 678907) ≠ 0 := by decide
theorem hpExp678907 : ¬ 678907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 678907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp678943 : Nat.Prime 678943 := by norm_num
theorem hc1678943 : (K28Cubic.c1 : ZMod 678943) ≠ 0 := by decide
theorem hpExp678943 : ¬ 678943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 678943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp678949 : Nat.Prime 678949 := by norm_num
theorem hc1678949 : (K28Cubic.c1 : ZMod 678949) ≠ 0 := by decide
theorem hpExp678949 : ¬ 678949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 678949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp678959 : Nat.Prime 678959 := by norm_num
theorem hc1678959 : (K28Cubic.c1 : ZMod 678959) ≠ 0 := by decide
theorem hpExp678959 : ¬ 678959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 678959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp678971 : Nat.Prime 678971 := by norm_num
theorem hc1678971 : (K28Cubic.c1 : ZMod 678971) ≠ 0 := by decide
theorem hpExp678971 : ¬ 678971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 678971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp679051 : Nat.Prime 679051 := by norm_num
theorem hc1679051 : (K28Cubic.c1 : ZMod 679051) ≠ 0 := by decide
theorem hpExp679051 : ¬ 679051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 679051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp679087 : Nat.Prime 679087 := by norm_num
theorem hc1679087 : (K28Cubic.c1 : ZMod 679087) ≠ 0 := by decide
theorem hpExp679087 : ¬ 679087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 679087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp679123 : Nat.Prime 679123 := by norm_num
theorem hc1679123 : (K28Cubic.c1 : ZMod 679123) ≠ 0 := by decide
theorem hpExp679123 : ¬ 679123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 679123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp679153 : Nat.Prime 679153 := by norm_num
theorem hc1679153 : (K28Cubic.c1 : ZMod 679153) ≠ 0 := by decide
theorem hpExp679153 : ¬ 679153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 679153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block54528

/-- Raw-root certificates 54528 through 54783; original columns are stored explicitly. -/
def cert54528 : Fin 256 → RootCert := ![
  { original := ⟨54545, by norm_num⟩, p := 675823, hp := Block54528.hp675823, r := 542220, t := 551768, hrt := by decide, hc1 := Block54528.hc1675823, hpExp := Block54528.hpExp675823, ht := by decide },
  { original := ⟨54546, by norm_num⟩, p := 675827, hp := Block54528.hp675827, r := 656338, t := 385774, hrt := by decide, hc1 := Block54528.hc1675827, hpExp := Block54528.hpExp675827, ht := by decide },
  { original := ⟨54547, by norm_num⟩, p := 675839, hp := Block54528.hp675839, r := 139959, t := 59960, hrt := by decide, hc1 := Block54528.hc1675839, hpExp := Block54528.hpExp675839, ht := by decide },
  { original := ⟨54548, by norm_num⟩, p := 675839, hp := Block54528.hp675839, r := 308935, t := 422411, hrt := by decide, hc1 := Block54528.hc1675839, hpExp := Block54528.hpExp675839, ht := by decide },
  { original := ⟨54549, by norm_num⟩, p := 675839, hp := Block54528.hp675839, r := 650243, t := 193468, hrt := by decide, hc1 := Block54528.hc1675839, hpExp := Block54528.hpExp675839, ht := by decide },
  { original := ⟨54550, by norm_num⟩, p := 675841, hp := Block54528.hp675841, r := 255989, t := 332283, hrt := by decide, hc1 := Block54528.hc1675841, hpExp := Block54528.hpExp675841, ht := by decide },
  { original := ⟨54551, by norm_num⟩, p := 675841, hp := Block54528.hp675841, r := 322514, t := 280407, hrt := by decide, hc1 := Block54528.hc1675841, hpExp := Block54528.hpExp675841, ht := by decide },
  { original := ⟨54552, by norm_num⟩, p := 675841, hp := Block54528.hp675841, r := 461199, t := 63151, hrt := by decide, hc1 := Block54528.hc1675841, hpExp := Block54528.hpExp675841, ht := by decide },
  { original := ⟨54553, by norm_num⟩, p := 675863, hp := Block54528.hp675863, r := 56955, t := 35109, hrt := by decide, hc1 := Block54528.hc1675863, hpExp := Block54528.hpExp675863, ht := by decide },
  { original := ⟨54554, by norm_num⟩, p := 675881, hp := Block54528.hp675881, r := 542924, t := 603986, hrt := by decide, hc1 := Block54528.hc1675881, hpExp := Block54528.hpExp675881, ht := by decide },
  { original := ⟨54555, by norm_num⟩, p := 675889, hp := Block54528.hp675889, r := 120619, t := 115, hrt := by decide, hc1 := Block54528.hc1675889, hpExp := Block54528.hpExp675889, ht := by decide },
  { original := ⟨54556, by norm_num⟩, p := 675889, hp := Block54528.hp675889, r := 292735, t := 292982, hrt := by decide, hc1 := Block54528.hc1675889, hpExp := Block54528.hpExp675889, ht := by decide },
  { original := ⟨54557, by norm_num⟩, p := 675889, hp := Block54528.hp675889, r := 387943, t := 382792, hrt := by decide, hc1 := Block54528.hc1675889, hpExp := Block54528.hpExp675889, ht := by decide },
  { original := ⟨54558, by norm_num⟩, p := 675929, hp := Block54528.hp675929, r := 144020, t := 274893, hrt := by decide, hc1 := Block54528.hc1675929, hpExp := Block54528.hpExp675929, ht := by decide },
  { original := ⟨54559, by norm_num⟩, p := 675929, hp := Block54528.hp675929, r := 160636, t := 8322, hrt := by decide, hc1 := Block54528.hc1675929, hpExp := Block54528.hpExp675929, ht := by decide },
  { original := ⟨54560, by norm_num⟩, p := 675929, hp := Block54528.hp675929, r := 519089, t := 392714, hrt := by decide, hc1 := Block54528.hc1675929, hpExp := Block54528.hpExp675929, ht := by decide },
  { original := ⟨54561, by norm_num⟩, p := 675931, hp := Block54528.hp675931, r := 534855, t := 560848, hrt := by decide, hc1 := Block54528.hc1675931, hpExp := Block54528.hpExp675931, ht := by decide },
  { original := ⟨54562, by norm_num⟩, p := 675977, hp := Block54528.hp675977, r := 588442, t := 413168, hrt := by decide, hc1 := Block54528.hc1675977, hpExp := Block54528.hpExp675977, ht := by decide },
  { original := ⟨54563, by norm_num⟩, p := 675979, hp := Block54528.hp675979, r := 218440, t := 223115, hrt := by decide, hc1 := Block54528.hc1675979, hpExp := Block54528.hpExp675979, ht := by decide },
  { original := ⟨54564, by norm_num⟩, p := 675979, hp := Block54528.hp675979, r := 331251, t := 2720, hrt := by decide, hc1 := Block54528.hc1675979, hpExp := Block54528.hpExp675979, ht := by decide },
  { original := ⟨54565, by norm_num⟩, p := 675979, hp := Block54528.hp675979, r := 429744, t := 450144, hrt := by decide, hc1 := Block54528.hc1675979, hpExp := Block54528.hpExp675979, ht := by decide },
  { original := ⟨54566, by norm_num⟩, p := 676007, hp := Block54528.hp676007, r := 205326, t := 559968, hrt := by decide, hc1 := Block54528.hc1676007, hpExp := Block54528.hpExp676007, ht := by decide },
  { original := ⟨54567, by norm_num⟩, p := 676007, hp := Block54528.hp676007, r := 367658, t := 45644, hrt := by decide, hc1 := Block54528.hc1676007, hpExp := Block54528.hpExp676007, ht := by decide },
  { original := ⟨54568, by norm_num⟩, p := 676007, hp := Block54528.hp676007, r := 494773, t := 70395, hrt := by decide, hc1 := Block54528.hc1676007, hpExp := Block54528.hpExp676007, ht := by decide },
  { original := ⟨54569, by norm_num⟩, p := 676031, hp := Block54528.hp676031, r := 588526, t := 67779, hrt := by decide, hc1 := Block54528.hc1676031, hpExp := Block54528.hpExp676031, ht := by decide },
  { original := ⟨54570, by norm_num⟩, p := 676037, hp := Block54528.hp676037, r := 214062, t := 638696, hrt := by decide, hc1 := Block54528.hc1676037, hpExp := Block54528.hpExp676037, ht := by decide },
  { original := ⟨54571, by norm_num⟩, p := 676037, hp := Block54528.hp676037, r := 324077, t := 71587, hrt := by decide, hc1 := Block54528.hc1676037, hpExp := Block54528.hpExp676037, ht := by decide },
  { original := ⟨54572, by norm_num⟩, p := 676037, hp := Block54528.hp676037, r := 541174, t := 641791, hrt := by decide, hc1 := Block54528.hc1676037, hpExp := Block54528.hpExp676037, ht := by decide },
  { original := ⟨54573, by norm_num⟩, p := 676043, hp := Block54528.hp676043, r := 84036, t := 249684, hrt := by decide, hc1 := Block54528.hc1676043, hpExp := Block54528.hpExp676043, ht := by decide },
  { original := ⟨54574, by norm_num⟩, p := 676061, hp := Block54528.hp676061, r := 294147, t := 551841, hrt := by decide, hc1 := Block54528.hc1676061, hpExp := Block54528.hpExp676061, ht := by decide },
  { original := ⟨54575, by norm_num⟩, p := 676069, hp := Block54528.hp676069, r := 599805, t := 298239, hrt := by decide, hc1 := Block54528.hc1676069, hpExp := Block54528.hpExp676069, ht := by decide },
  { original := ⟨54576, by norm_num⟩, p := 676099, hp := Block54528.hp676099, r := 28672, t := 110732, hrt := by decide, hc1 := Block54528.hc1676099, hpExp := Block54528.hpExp676099, ht := by decide },
  { original := ⟨54577, by norm_num⟩, p := 676103, hp := Block54528.hp676103, r := 31982, t := 658082, hrt := by decide, hc1 := Block54528.hc1676103, hpExp := Block54528.hpExp676103, ht := by decide },
  { original := ⟨54578, by norm_num⟩, p := 676111, hp := Block54528.hp676111, r := 347420, t := 64447, hrt := by decide, hc1 := Block54528.hc1676111, hpExp := Block54528.hpExp676111, ht := by decide },
  { original := ⟨54579, by norm_num⟩, p := 676111, hp := Block54528.hp676111, r := 374792, t := 576489, hrt := by decide, hc1 := Block54528.hc1676111, hpExp := Block54528.hpExp676111, ht := by decide },
  { original := ⟨54580, by norm_num⟩, p := 676111, hp := Block54528.hp676111, r := 454819, t := 35175, hrt := by decide, hc1 := Block54528.hc1676111, hpExp := Block54528.hpExp676111, ht := by decide },
  { original := ⟨54581, by norm_num⟩, p := 676171, hp := Block54528.hp676171, r := 249143, t := 270861, hrt := by decide, hc1 := Block54528.hc1676171, hpExp := Block54528.hpExp676171, ht := by decide },
  { original := ⟨54582, by norm_num⟩, p := 676171, hp := Block54528.hp676171, r := 388230, t := 180901, hrt := by decide, hc1 := Block54528.hc1676171, hpExp := Block54528.hpExp676171, ht := by decide },
  { original := ⟨54583, by norm_num⟩, p := 676171, hp := Block54528.hp676171, r := 447207, t := 224409, hrt := by decide, hc1 := Block54528.hc1676171, hpExp := Block54528.hpExp676171, ht := by decide },
  { original := ⟨54584, by norm_num⟩, p := 676211, hp := Block54528.hp676211, r := 615253, t := 561474, hrt := by decide, hc1 := Block54528.hc1676211, hpExp := Block54528.hpExp676211, ht := by decide },
  { original := ⟨54585, by norm_num⟩, p := 676217, hp := Block54528.hp676217, r := 86480, t := 102024, hrt := by decide, hc1 := Block54528.hc1676217, hpExp := Block54528.hpExp676217, ht := by decide },
  { original := ⟨54586, by norm_num⟩, p := 676217, hp := Block54528.hp676217, r := 240327, t := 516815, hrt := by decide, hc1 := Block54528.hc1676217, hpExp := Block54528.hpExp676217, ht := by decide },
  { original := ⟨54587, by norm_num⟩, p := 676217, hp := Block54528.hp676217, r := 304502, t := 57378, hrt := by decide, hc1 := Block54528.hc1676217, hpExp := Block54528.hpExp676217, ht := by decide },
  { original := ⟨54588, by norm_num⟩, p := 676219, hp := Block54528.hp676219, r := 240973, t := 273786, hrt := by decide, hc1 := Block54528.hc1676219, hpExp := Block54528.hpExp676219, ht := by decide },
  { original := ⟨54589, by norm_num⟩, p := 676241, hp := Block54528.hp676241, r := 139921, t := 44836, hrt := by decide, hc1 := Block54528.hc1676241, hpExp := Block54528.hpExp676241, ht := by decide },
  { original := ⟨54590, by norm_num⟩, p := 676241, hp := Block54528.hp676241, r := 593067, t := 525028, hrt := by decide, hc1 := Block54528.hc1676241, hpExp := Block54528.hpExp676241, ht := by decide },
  { original := ⟨54591, by norm_num⟩, p := 676241, hp := Block54528.hp676241, r := 625612, t := 106377, hrt := by decide, hc1 := Block54528.hc1676241, hpExp := Block54528.hpExp676241, ht := by decide },
  { original := ⟨54592, by norm_num⟩, p := 676259, hp := Block54528.hp676259, r := 179387, t := 141276, hrt := by decide, hc1 := Block54528.hc1676259, hpExp := Block54528.hpExp676259, ht := by decide },
  { original := ⟨54593, by norm_num⟩, p := 676259, hp := Block54528.hp676259, r := 421895, t := 463109, hrt := by decide, hc1 := Block54528.hc1676259, hpExp := Block54528.hpExp676259, ht := by decide },
  { original := ⟨54594, by norm_num⟩, p := 676259, hp := Block54528.hp676259, r := 469233, t := 71874, hrt := by decide, hc1 := Block54528.hc1676259, hpExp := Block54528.hpExp676259, ht := by decide },
  { original := ⟨54595, by norm_num⟩, p := 676279, hp := Block54528.hp676279, r := 362269, t := 307304, hrt := by decide, hc1 := Block54528.hc1676279, hpExp := Block54528.hpExp676279, ht := by decide },
  { original := ⟨54596, by norm_num⟩, p := 676289, hp := Block54528.hp676289, r := 82772, t := 82238, hrt := by decide, hc1 := Block54528.hc1676289, hpExp := Block54528.hpExp676289, ht := by decide },
  { original := ⟨54597, by norm_num⟩, p := 676289, hp := Block54528.hp676289, r := 184170, t := 220747, hrt := by decide, hc1 := Block54528.hc1676289, hpExp := Block54528.hpExp676289, ht := by decide },
  { original := ⟨54598, by norm_num⟩, p := 676289, hp := Block54528.hp676289, r := 497378, t := 373304, hrt := by decide, hc1 := Block54528.hc1676289, hpExp := Block54528.hpExp676289, ht := by decide },
  { original := ⟨54599, by norm_num⟩, p := 676297, hp := Block54528.hp676297, r := 604572, t := 362390, hrt := by decide, hc1 := Block54528.hc1676297, hpExp := Block54528.hpExp676297, ht := by decide },
  { original := ⟨54600, by norm_num⟩, p := 676337, hp := Block54528.hp676337, r := 352854, t := 63610, hrt := by decide, hc1 := Block54528.hc1676337, hpExp := Block54528.hpExp676337, ht := by decide },
  { original := ⟨54601, by norm_num⟩, p := 676339, hp := Block54528.hp676339, r := 73185, t := 137905, hrt := by decide, hc1 := Block54528.hc1676339, hpExp := Block54528.hpExp676339, ht := by decide },
  { original := ⟨54602, by norm_num⟩, p := 676339, hp := Block54528.hp676339, r := 533096, t := 331662, hrt := by decide, hc1 := Block54528.hc1676339, hpExp := Block54528.hpExp676339, ht := by decide },
  { original := ⟨54603, by norm_num⟩, p := 676339, hp := Block54528.hp676339, r := 539256, t := 206772, hrt := by decide, hc1 := Block54528.hc1676339, hpExp := Block54528.hpExp676339, ht := by decide },
  { original := ⟨54604, by norm_num⟩, p := 676363, hp := Block54528.hp676363, r := 40170, t := 112221, hrt := by decide, hc1 := Block54528.hc1676363, hpExp := Block54528.hpExp676363, ht := by decide },
  { original := ⟨54605, by norm_num⟩, p := 676363, hp := Block54528.hp676363, r := 453275, t := 93594, hrt := by decide, hc1 := Block54528.hc1676363, hpExp := Block54528.hpExp676363, ht := by decide },
  { original := ⟨54606, by norm_num⟩, p := 676363, hp := Block54528.hp676363, r := 601324, t := 470548, hrt := by decide, hc1 := Block54528.hc1676363, hpExp := Block54528.hpExp676363, ht := by decide },
  { original := ⟨54607, by norm_num⟩, p := 676391, hp := Block54528.hp676391, r := 476341, t := 530009, hrt := by decide, hc1 := Block54528.hc1676391, hpExp := Block54528.hpExp676391, ht := by decide },
  { original := ⟨54608, by norm_num⟩, p := 676409, hp := Block54528.hp676409, r := 302581, t := 203950, hrt := by decide, hc1 := Block54528.hc1676409, hpExp := Block54528.hpExp676409, ht := by decide },
  { original := ⟨54609, by norm_num⟩, p := 676409, hp := Block54528.hp676409, r := 394242, t := 443862, hrt := by decide, hc1 := Block54528.hc1676409, hpExp := Block54528.hpExp676409, ht := by decide },
  { original := ⟨54610, by norm_num⟩, p := 676409, hp := Block54528.hp676409, r := 409523, t := 28597, hrt := by decide, hc1 := Block54528.hc1676409, hpExp := Block54528.hpExp676409, ht := by decide },
  { original := ⟨54611, by norm_num⟩, p := 676463, hp := Block54528.hp676463, r := 661668, t := 219103, hrt := by decide, hc1 := Block54528.hc1676463, hpExp := Block54528.hpExp676463, ht := by decide },
  { original := ⟨54612, by norm_num⟩, p := 676493, hp := Block54528.hp676493, r := 576030, t := 439704, hrt := by decide, hc1 := Block54528.hc1676493, hpExp := Block54528.hpExp676493, ht := by decide },
  { original := ⟨54613, by norm_num⟩, p := 676589, hp := Block54528.hp676589, r := 356277, t := 569161, hrt := by decide, hc1 := Block54528.hc1676589, hpExp := Block54528.hpExp676589, ht := by decide },
  { original := ⟨54614, by norm_num⟩, p := 676601, hp := Block54528.hp676601, r := 540884, t := 666617, hrt := by decide, hc1 := Block54528.hc1676601, hpExp := Block54528.hpExp676601, ht := by decide },
  { original := ⟨54615, by norm_num⟩, p := 676649, hp := Block54528.hp676649, r := 330469, t := 112647, hrt := by decide, hc1 := Block54528.hc1676649, hpExp := Block54528.hpExp676649, ht := by decide },
  { original := ⟨54616, by norm_num⟩, p := 676661, hp := Block54528.hp676661, r := 58715, t := 452341, hrt := by decide, hc1 := Block54528.hc1676661, hpExp := Block54528.hpExp676661, ht := by decide },
  { original := ⟨54617, by norm_num⟩, p := 676679, hp := Block54528.hp676679, r := 403227, t := 530317, hrt := by decide, hc1 := Block54528.hc1676679, hpExp := Block54528.hpExp676679, ht := by decide },
  { original := ⟨54618, by norm_num⟩, p := 676703, hp := Block54528.hp676703, r := 121441, t := 263905, hrt := by decide, hc1 := Block54528.hc1676703, hpExp := Block54528.hpExp676703, ht := by decide },
  { original := ⟨54619, by norm_num⟩, p := 676703, hp := Block54528.hp676703, r := 510031, t := 17882, hrt := by decide, hc1 := Block54528.hc1676703, hpExp := Block54528.hpExp676703, ht := by decide },
  { original := ⟨54620, by norm_num⟩, p := 676703, hp := Block54528.hp676703, r := 552970, t := 394916, hrt := by decide, hc1 := Block54528.hc1676703, hpExp := Block54528.hpExp676703, ht := by decide },
  { original := ⟨54621, by norm_num⟩, p := 676721, hp := Block54528.hp676721, r := 118655, t := 406285, hrt := by decide, hc1 := Block54528.hc1676721, hpExp := Block54528.hpExp676721, ht := by decide },
  { original := ⟨54622, by norm_num⟩, p := 676727, hp := Block54528.hp676727, r := 620404, t := 656721, hrt := by decide, hc1 := Block54528.hc1676727, hpExp := Block54528.hpExp676727, ht := by decide },
  { original := ⟨54623, by norm_num⟩, p := 676733, hp := Block54528.hp676733, r := 560976, t := 561775, hrt := by decide, hc1 := Block54528.hc1676733, hpExp := Block54528.hpExp676733, ht := by decide },
  { original := ⟨54624, by norm_num⟩, p := 676751, hp := Block54528.hp676751, r := 129863, t := 358024, hrt := by decide, hc1 := Block54528.hc1676751, hpExp := Block54528.hpExp676751, ht := by decide },
  { original := ⟨54625, by norm_num⟩, p := 676751, hp := Block54528.hp676751, r := 576048, t := 20352, hrt := by decide, hc1 := Block54528.hc1676751, hpExp := Block54528.hpExp676751, ht := by decide },
  { original := ⟨54626, by norm_num⟩, p := 676751, hp := Block54528.hp676751, r := 578764, t := 298375, hrt := by decide, hc1 := Block54528.hc1676751, hpExp := Block54528.hpExp676751, ht := by decide },
  { original := ⟨54627, by norm_num⟩, p := 676763, hp := Block54528.hp676763, r := 270497, t := 398425, hrt := by decide, hc1 := Block54528.hc1676763, hpExp := Block54528.hpExp676763, ht := by decide },
  { original := ⟨54628, by norm_num⟩, p := 676763, hp := Block54528.hp676763, r := 295377, t := 416381, hrt := by decide, hc1 := Block54528.hc1676763, hpExp := Block54528.hpExp676763, ht := by decide },
  { original := ⟨54629, by norm_num⟩, p := 676763, hp := Block54528.hp676763, r := 478761, t := 538720, hrt := by decide, hc1 := Block54528.hc1676763, hpExp := Block54528.hpExp676763, ht := by decide },
  { original := ⟨54630, by norm_num⟩, p := 676771, hp := Block54528.hp676771, r := 15208, t := 201274, hrt := by decide, hc1 := Block54528.hc1676771, hpExp := Block54528.hpExp676771, ht := by decide },
  { original := ⟨54631, by norm_num⟩, p := 676771, hp := Block54528.hp676771, r := 56913, t := 107273, hrt := by decide, hc1 := Block54528.hc1676771, hpExp := Block54528.hpExp676771, ht := by decide },
  { original := ⟨54632, by norm_num⟩, p := 676771, hp := Block54528.hp676771, r := 211210, t := 368224, hrt := by decide, hc1 := Block54528.hc1676771, hpExp := Block54528.hpExp676771, ht := by decide },
  { original := ⟨54633, by norm_num⟩, p := 676807, hp := Block54528.hp676807, r := 358749, t := 443873, hrt := by decide, hc1 := Block54528.hc1676807, hpExp := Block54528.hpExp676807, ht := by decide },
  { original := ⟨54634, by norm_num⟩, p := 676829, hp := Block54528.hp676829, r := 360679, t := 504428, hrt := by decide, hc1 := Block54528.hc1676829, hpExp := Block54528.hpExp676829, ht := by decide },
  { original := ⟨54635, by norm_num⟩, p := 676891, hp := Block54528.hp676891, r := 565409, t := 275158, hrt := by decide, hc1 := Block54528.hc1676891, hpExp := Block54528.hpExp676891, ht := by decide },
  { original := ⟨54636, by norm_num⟩, p := 676903, hp := Block54528.hp676903, r := 302161, t := 78683, hrt := by decide, hc1 := Block54528.hc1676903, hpExp := Block54528.hpExp676903, ht := by decide },
  { original := ⟨54637, by norm_num⟩, p := 676903, hp := Block54528.hp676903, r := 561204, t := 473088, hrt := by decide, hc1 := Block54528.hc1676903, hpExp := Block54528.hpExp676903, ht := by decide },
  { original := ⟨54638, by norm_num⟩, p := 676903, hp := Block54528.hp676903, r := 665591, t := 125132, hrt := by decide, hc1 := Block54528.hc1676903, hpExp := Block54528.hpExp676903, ht := by decide },
  { original := ⟨54639, by norm_num⟩, p := 676909, hp := Block54528.hp676909, r := 151070, t := 4086, hrt := by decide, hc1 := Block54528.hc1676909, hpExp := Block54528.hpExp676909, ht := by decide },
  { original := ⟨54640, by norm_num⟩, p := 676909, hp := Block54528.hp676909, r := 203711, t := 652320, hrt := by decide, hc1 := Block54528.hc1676909, hpExp := Block54528.hpExp676909, ht := by decide },
  { original := ⟨54641, by norm_num⟩, p := 676909, hp := Block54528.hp676909, r := 511214, t := 20503, hrt := by decide, hc1 := Block54528.hc1676909, hpExp := Block54528.hpExp676909, ht := by decide },
  { original := ⟨54642, by norm_num⟩, p := 676919, hp := Block54528.hp676919, r := 532117, t := 431670, hrt := by decide, hc1 := Block54528.hc1676919, hpExp := Block54528.hpExp676919, ht := by decide },
  { original := ⟨54643, by norm_num⟩, p := 676927, hp := Block54528.hp676927, r := 27595, t := 254351, hrt := by decide, hc1 := Block54528.hc1676927, hpExp := Block54528.hpExp676927, ht := by decide },
  { original := ⟨54644, by norm_num⟩, p := 676943, hp := Block54528.hp676943, r := 353555, t := 386154, hrt := by decide, hc1 := Block54528.hc1676943, hpExp := Block54528.hpExp676943, ht := by decide },
  { original := ⟨54645, by norm_num⟩, p := 676943, hp := Block54528.hp676943, r := 404405, t := 549023, hrt := by decide, hc1 := Block54528.hc1676943, hpExp := Block54528.hpExp676943, ht := by decide },
  { original := ⟨54646, by norm_num⟩, p := 676943, hp := Block54528.hp676943, r := 412120, t := 418709, hrt := by decide, hc1 := Block54528.hc1676943, hpExp := Block54528.hpExp676943, ht := by decide },
  { original := ⟨54647, by norm_num⟩, p := 676961, hp := Block54528.hp676961, r := 400383, t := 4666, hrt := by decide, hc1 := Block54528.hc1676961, hpExp := Block54528.hpExp676961, ht := by decide },
  { original := ⟨54648, by norm_num⟩, p := 676967, hp := Block54528.hp676967, r := 269994, t := 26260, hrt := by decide, hc1 := Block54528.hc1676967, hpExp := Block54528.hpExp676967, ht := by decide },
  { original := ⟨54649, by norm_num⟩, p := 676979, hp := Block54528.hp676979, r := 252918, t := 605226, hrt := by decide, hc1 := Block54528.hc1676979, hpExp := Block54528.hpExp676979, ht := by decide },
  { original := ⟨54650, by norm_num⟩, p := 676981, hp := Block54528.hp676981, r := 238332, t := 77177, hrt := by decide, hc1 := Block54528.hc1676981, hpExp := Block54528.hpExp676981, ht := by decide },
  { original := ⟨54651, by norm_num⟩, p := 676981, hp := Block54528.hp676981, r := 274235, t := 674512, hrt := by decide, hc1 := Block54528.hc1676981, hpExp := Block54528.hpExp676981, ht := by decide },
  { original := ⟨54652, by norm_num⟩, p := 676981, hp := Block54528.hp676981, r := 276752, t := 602273, hrt := by decide, hc1 := Block54528.hc1676981, hpExp := Block54528.hpExp676981, ht := by decide },
  { original := ⟨54653, by norm_num⟩, p := 676987, hp := Block54528.hp676987, r := 557355, t := 236390, hrt := by decide, hc1 := Block54528.hc1676987, hpExp := Block54528.hpExp676987, ht := by decide },
  { original := ⟨54654, by norm_num⟩, p := 677011, hp := Block54528.hp677011, r := 462802, t := 326892, hrt := by decide, hc1 := Block54528.hc1677011, hpExp := Block54528.hpExp677011, ht := by decide },
  { original := ⟨54655, by norm_num⟩, p := 677011, hp := Block54528.hp677011, r := 526940, t := 231414, hrt := by decide, hc1 := Block54528.hc1677011, hpExp := Block54528.hpExp677011, ht := by decide },
  { original := ⟨54656, by norm_num⟩, p := 677011, hp := Block54528.hp677011, r := 533972, t := 118705, hrt := by decide, hc1 := Block54528.hc1677011, hpExp := Block54528.hpExp677011, ht := by decide },
  { original := ⟨54657, by norm_num⟩, p := 677021, hp := Block54528.hp677021, r := 17036, t := 285143, hrt := by decide, hc1 := Block54528.hc1677021, hpExp := Block54528.hpExp677021, ht := by decide },
  { original := ⟨54658, by norm_num⟩, p := 677041, hp := Block54528.hp677041, r := 123707, t := 611474, hrt := by decide, hc1 := Block54528.hc1677041, hpExp := Block54528.hpExp677041, ht := by decide },
  { original := ⟨54659, by norm_num⟩, p := 677041, hp := Block54528.hp677041, r := 260075, t := 69580, hrt := by decide, hc1 := Block54528.hc1677041, hpExp := Block54528.hpExp677041, ht := by decide },
  { original := ⟨54660, by norm_num⟩, p := 677041, hp := Block54528.hp677041, r := 269739, t := 673028, hrt := by decide, hc1 := Block54528.hc1677041, hpExp := Block54528.hpExp677041, ht := by decide },
  { original := ⟨54661, by norm_num⟩, p := 677077, hp := Block54528.hp677077, r := 231299, t := 261189, hrt := by decide, hc1 := Block54528.hc1677077, hpExp := Block54528.hpExp677077, ht := by decide },
  { original := ⟨54662, by norm_num⟩, p := 677077, hp := Block54528.hp677077, r := 466386, t := 126022, hrt := by decide, hc1 := Block54528.hc1677077, hpExp := Block54528.hpExp677077, ht := by decide },
  { original := ⟨54663, by norm_num⟩, p := 677077, hp := Block54528.hp677077, r := 574479, t := 289866, hrt := by decide, hc1 := Block54528.hc1677077, hpExp := Block54528.hpExp677077, ht := by decide },
  { original := ⟨54664, by norm_num⟩, p := 677081, hp := Block54528.hp677081, r := 111171, t := 84115, hrt := by decide, hc1 := Block54528.hc1677081, hpExp := Block54528.hpExp677081, ht := by decide },
  { original := ⟨54665, by norm_num⟩, p := 677081, hp := Block54528.hp677081, r := 639136, t := 140421, hrt := by decide, hc1 := Block54528.hc1677081, hpExp := Block54528.hpExp677081, ht := by decide },
  { original := ⟨54666, by norm_num⟩, p := 677081, hp := Block54528.hp677081, r := 658061, t := 452545, hrt := by decide, hc1 := Block54528.hc1677081, hpExp := Block54528.hpExp677081, ht := by decide },
  { original := ⟨54667, by norm_num⟩, p := 677107, hp := Block54528.hp677107, r := 539523, t := 492839, hrt := by decide, hc1 := Block54528.hc1677107, hpExp := Block54528.hpExp677107, ht := by decide },
  { original := ⟨54668, by norm_num⟩, p := 677111, hp := Block54528.hp677111, r := 593397, t := 366737, hrt := by decide, hc1 := Block54528.hc1677111, hpExp := Block54528.hpExp677111, ht := by decide },
  { original := ⟨54669, by norm_num⟩, p := 677113, hp := Block54528.hp677113, r := 580469, t := 299917, hrt := by decide, hc1 := Block54528.hc1677113, hpExp := Block54528.hpExp677113, ht := by decide },
  { original := ⟨54670, by norm_num⟩, p := 677119, hp := Block54528.hp677119, r := 610943, t := 344356, hrt := by decide, hc1 := Block54528.hc1677119, hpExp := Block54528.hpExp677119, ht := by decide },
  { original := ⟨54671, by norm_num⟩, p := 677147, hp := Block54528.hp677147, r := 541540, t := 263584, hrt := by decide, hc1 := Block54528.hc1677147, hpExp := Block54528.hpExp677147, ht := by decide },
  { original := ⟨54672, by norm_num⟩, p := 677167, hp := Block54528.hp677167, r := 76393, t := 151316, hrt := by decide, hc1 := Block54528.hc1677167, hpExp := Block54528.hpExp677167, ht := by decide },
  { original := ⟨54673, by norm_num⟩, p := 677177, hp := Block54528.hp677177, r := 297391, t := 632042, hrt := by decide, hc1 := Block54528.hc1677177, hpExp := Block54528.hpExp677177, ht := by decide },
  { original := ⟨54674, by norm_num⟩, p := 677177, hp := Block54528.hp677177, r := 348920, t := 493836, hrt := by decide, hc1 := Block54528.hc1677177, hpExp := Block54528.hpExp677177, ht := by decide },
  { original := ⟨54675, by norm_num⟩, p := 677177, hp := Block54528.hp677177, r := 476080, t := 228476, hrt := by decide, hc1 := Block54528.hc1677177, hpExp := Block54528.hpExp677177, ht := by decide },
  { original := ⟨54676, by norm_num⟩, p := 677213, hp := Block54528.hp677213, r := 267307, t := 91625, hrt := by decide, hc1 := Block54528.hc1677213, hpExp := Block54528.hpExp677213, ht := by decide },
  { original := ⟨54677, by norm_num⟩, p := 677227, hp := Block54528.hp677227, r := 554133, t := 87583, hrt := by decide, hc1 := Block54528.hc1677227, hpExp := Block54528.hpExp677227, ht := by decide },
  { original := ⟨54678, by norm_num⟩, p := 677231, hp := Block54528.hp677231, r := 140857, t := 643994, hrt := by decide, hc1 := Block54528.hc1677231, hpExp := Block54528.hpExp677231, ht := by decide },
  { original := ⟨54679, by norm_num⟩, p := 677231, hp := Block54528.hp677231, r := 634617, t := 242545, hrt := by decide, hc1 := Block54528.hc1677231, hpExp := Block54528.hpExp677231, ht := by decide },
  { original := ⟨54680, by norm_num⟩, p := 677231, hp := Block54528.hp677231, r := 651468, t := 467923, hrt := by decide, hc1 := Block54528.hc1677231, hpExp := Block54528.hpExp677231, ht := by decide },
  { original := ⟨54681, by norm_num⟩, p := 677233, hp := Block54528.hp677233, r := 275385, t := 562054, hrt := by decide, hc1 := Block54528.hc1677233, hpExp := Block54528.hpExp677233, ht := by decide },
  { original := ⟨54682, by norm_num⟩, p := 677239, hp := Block54528.hp677239, r := 497905, t := 13994, hrt := by decide, hc1 := Block54528.hc1677239, hpExp := Block54528.hpExp677239, ht := by decide },
  { original := ⟨54683, by norm_num⟩, p := 677323, hp := Block54528.hp677323, r := 388200, t := 318210, hrt := by decide, hc1 := Block54528.hc1677323, hpExp := Block54528.hpExp677323, ht := by decide },
  { original := ⟨54684, by norm_num⟩, p := 677333, hp := Block54528.hp677333, r := 233218, t := 191261, hrt := by decide, hc1 := Block54528.hc1677333, hpExp := Block54528.hpExp677333, ht := by decide },
  { original := ⟨54685, by norm_num⟩, p := 677357, hp := Block54528.hp677357, r := 566888, t := 564308, hrt := by decide, hc1 := Block54528.hc1677357, hpExp := Block54528.hpExp677357, ht := by decide },
  { original := ⟨54686, by norm_num⟩, p := 677371, hp := Block54528.hp677371, r := 147205, t := 225808, hrt := by decide, hc1 := Block54528.hc1677371, hpExp := Block54528.hpExp677371, ht := by decide },
  { original := ⟨54687, by norm_num⟩, p := 677441, hp := Block54528.hp677441, r := 318682, t := 376088, hrt := by decide, hc1 := Block54528.hc1677441, hpExp := Block54528.hpExp677441, ht := by decide },
  { original := ⟨54688, by norm_num⟩, p := 677447, hp := Block54528.hp677447, r := 518470, t := 457604, hrt := by decide, hc1 := Block54528.hc1677447, hpExp := Block54528.hpExp677447, ht := by decide },
  { original := ⟨54689, by norm_num⟩, p := 677461, hp := Block54528.hp677461, r := 97261, t := 651809, hrt := by decide, hc1 := Block54528.hc1677461, hpExp := Block54528.hpExp677461, ht := by decide },
  { original := ⟨54690, by norm_num⟩, p := 677471, hp := Block54528.hp677471, r := 420835, t := 572734, hrt := by decide, hc1 := Block54528.hc1677471, hpExp := Block54528.hpExp677471, ht := by decide },
  { original := ⟨54691, by norm_num⟩, p := 677473, hp := Block54528.hp677473, r := 322728, t := 641663, hrt := by decide, hc1 := Block54528.hc1677473, hpExp := Block54528.hpExp677473, ht := by decide },
  { original := ⟨54692, by norm_num⟩, p := 677531, hp := Block54528.hp677531, r := 177467, t := 359459, hrt := by decide, hc1 := Block54528.hc1677531, hpExp := Block54528.hpExp677531, ht := by decide },
  { original := ⟨54693, by norm_num⟩, p := 677531, hp := Block54528.hp677531, r := 460546, t := 474557, hrt := by decide, hc1 := Block54528.hc1677531, hpExp := Block54528.hpExp677531, ht := by decide },
  { original := ⟨54694, by norm_num⟩, p := 677531, hp := Block54528.hp677531, r := 651415, t := 521046, hrt := by decide, hc1 := Block54528.hc1677531, hpExp := Block54528.hpExp677531, ht := by decide },
  { original := ⟨54695, by norm_num⟩, p := 677533, hp := Block54528.hp677533, r := 22030, t := 560174, hrt := by decide, hc1 := Block54528.hc1677533, hpExp := Block54528.hpExp677533, ht := by decide },
  { original := ⟨54696, by norm_num⟩, p := 677561, hp := Block54528.hp677561, r := 61294, t := 191731, hrt := by decide, hc1 := Block54528.hc1677561, hpExp := Block54528.hpExp677561, ht := by decide },
  { original := ⟨54697, by norm_num⟩, p := 677563, hp := Block54528.hp677563, r := 92174, t := 415905, hrt := by decide, hc1 := Block54528.hc1677563, hpExp := Block54528.hpExp677563, ht := by decide },
  { original := ⟨54698, by norm_num⟩, p := 677627, hp := Block54528.hp677627, r := 20184, t := 171227, hrt := by decide, hc1 := Block54528.hc1677627, hpExp := Block54528.hpExp677627, ht := by decide },
  { original := ⟨54699, by norm_num⟩, p := 677647, hp := Block54528.hp677647, r := 543798, t := 52676, hrt := by decide, hc1 := Block54528.hc1677647, hpExp := Block54528.hpExp677647, ht := by decide },
  { original := ⟨54700, by norm_num⟩, p := 677681, hp := Block54528.hp677681, r := 126433, t := 456200, hrt := by decide, hc1 := Block54528.hc1677681, hpExp := Block54528.hpExp677681, ht := by decide },
  { original := ⟨54701, by norm_num⟩, p := 677683, hp := Block54528.hp677683, r := 564321, t := 79253, hrt := by decide, hc1 := Block54528.hc1677683, hpExp := Block54528.hpExp677683, ht := by decide },
  { original := ⟨54702, by norm_num⟩, p := 677687, hp := Block54528.hp677687, r := 331716, t := 670093, hrt := by decide, hc1 := Block54528.hc1677687, hpExp := Block54528.hpExp677687, ht := by decide },
  { original := ⟨54703, by norm_num⟩, p := 677717, hp := Block54528.hp677717, r := 625389, t := 272727, hrt := by decide, hc1 := Block54528.hc1677717, hpExp := Block54528.hpExp677717, ht := by decide },
  { original := ⟨54704, by norm_num⟩, p := 677737, hp := Block54528.hp677737, r := 498375, t := 382905, hrt := by decide, hc1 := Block54528.hc1677737, hpExp := Block54528.hpExp677737, ht := by decide },
  { original := ⟨54705, by norm_num⟩, p := 677779, hp := Block54528.hp677779, r := 502752, t := 559333, hrt := by decide, hc1 := Block54528.hc1677779, hpExp := Block54528.hpExp677779, ht := by decide },
  { original := ⟨54706, by norm_num⟩, p := 677791, hp := Block54528.hp677791, r := 423574, t := 306852, hrt := by decide, hc1 := Block54528.hc1677791, hpExp := Block54528.hpExp677791, ht := by decide },
  { original := ⟨54707, by norm_num⟩, p := 677791, hp := Block54528.hp677791, r := 557849, t := 199193, hrt := by decide, hc1 := Block54528.hc1677791, hpExp := Block54528.hpExp677791, ht := by decide },
  { original := ⟨54708, by norm_num⟩, p := 677791, hp := Block54528.hp677791, r := 606184, t := 171746, hrt := by decide, hc1 := Block54528.hc1677791, hpExp := Block54528.hpExp677791, ht := by decide },
  { original := ⟨54709, by norm_num⟩, p := 677813, hp := Block54528.hp677813, r := 78738, t := 255443, hrt := by decide, hc1 := Block54528.hc1677813, hpExp := Block54528.hpExp677813, ht := by decide },
  { original := ⟨54710, by norm_num⟩, p := 677813, hp := Block54528.hp677813, r := 571716, t := 366654, hrt := by decide, hc1 := Block54528.hc1677813, hpExp := Block54528.hpExp677813, ht := by decide },
  { original := ⟨54711, by norm_num⟩, p := 677813, hp := Block54528.hp677813, r := 598574, t := 55716, hrt := by decide, hc1 := Block54528.hc1677813, hpExp := Block54528.hpExp677813, ht := by decide },
  { original := ⟨54712, by norm_num⟩, p := 677827, hp := Block54528.hp677827, r := 623687, t := 468959, hrt := by decide, hc1 := Block54528.hc1677827, hpExp := Block54528.hpExp677827, ht := by decide },
  { original := ⟨54713, by norm_num⟩, p := 677891, hp := Block54528.hp677891, r := 132534, t := 64385, hrt := by decide, hc1 := Block54528.hc1677891, hpExp := Block54528.hpExp677891, ht := by decide },
  { original := ⟨54714, by norm_num⟩, p := 677927, hp := Block54528.hp677927, r := 103073, t := 184590, hrt := by decide, hc1 := Block54528.hc1677927, hpExp := Block54528.hpExp677927, ht := by decide },
  { original := ⟨54715, by norm_num⟩, p := 677947, hp := Block54528.hp677947, r := 591533, t := 599132, hrt := by decide, hc1 := Block54528.hc1677947, hpExp := Block54528.hpExp677947, ht := by decide },
  { original := ⟨54716, by norm_num⟩, p := 677953, hp := Block54528.hp677953, r := 189508, t := 541203, hrt := by decide, hc1 := Block54528.hc1677953, hpExp := Block54528.hpExp677953, ht := by decide },
  { original := ⟨54717, by norm_num⟩, p := 677953, hp := Block54528.hp677953, r := 222043, t := 418456, hrt := by decide, hc1 := Block54528.hc1677953, hpExp := Block54528.hpExp677953, ht := by decide },
  { original := ⟨54718, by norm_num⟩, p := 677953, hp := Block54528.hp677953, r := 410697, t := 396247, hrt := by decide, hc1 := Block54528.hc1677953, hpExp := Block54528.hpExp677953, ht := by decide },
  { original := ⟨54719, by norm_num⟩, p := 677959, hp := Block54528.hp677959, r := 517254, t := 430165, hrt := by decide, hc1 := Block54528.hc1677959, hpExp := Block54528.hpExp677959, ht := by decide },
  { original := ⟨54720, by norm_num⟩, p := 678037, hp := Block54528.hp678037, r := 157564, t := 642710, hrt := by decide, hc1 := Block54528.hc1678037, hpExp := Block54528.hpExp678037, ht := by decide },
  { original := ⟨54721, by norm_num⟩, p := 678047, hp := Block54528.hp678047, r := 467163, t := 653057, hrt := by decide, hc1 := Block54528.hc1678047, hpExp := Block54528.hpExp678047, ht := by decide },
  { original := ⟨54722, by norm_num⟩, p := 678061, hp := Block54528.hp678061, r := 644661, t := 56076, hrt := by decide, hc1 := Block54528.hc1678061, hpExp := Block54528.hpExp678061, ht := by decide },
  { original := ⟨54723, by norm_num⟩, p := 678077, hp := Block54528.hp678077, r := 578167, t := 600250, hrt := by decide, hc1 := Block54528.hc1678077, hpExp := Block54528.hpExp678077, ht := by decide },
  { original := ⟨54724, by norm_num⟩, p := 678101, hp := Block54528.hp678101, r := 97718, t := 351077, hrt := by decide, hc1 := Block54528.hc1678101, hpExp := Block54528.hpExp678101, ht := by decide },
  { original := ⟨54725, by norm_num⟩, p := 678133, hp := Block54528.hp678133, r := 491501, t := 466521, hrt := by decide, hc1 := Block54528.hc1678133, hpExp := Block54528.hpExp678133, ht := by decide },
  { original := ⟨54726, by norm_num⟩, p := 678203, hp := Block54528.hp678203, r := 185596, t := 2959, hrt := by decide, hc1 := Block54528.hc1678203, hpExp := Block54528.hpExp678203, ht := by decide },
  { original := ⟨54727, by norm_num⟩, p := 678217, hp := Block54528.hp678217, r := 590366, t := 329402, hrt := by decide, hc1 := Block54528.hc1678217, hpExp := Block54528.hpExp678217, ht := by decide },
  { original := ⟨54728, by norm_num⟩, p := 678229, hp := Block54528.hp678229, r := 21134, t := 454258, hrt := by decide, hc1 := Block54528.hc1678229, hpExp := Block54528.hpExp678229, ht := by decide },
  { original := ⟨54729, by norm_num⟩, p := 678229, hp := Block54528.hp678229, r := 388050, t := 545472, hrt := by decide, hc1 := Block54528.hc1678229, hpExp := Block54528.hpExp678229, ht := by decide },
  { original := ⟨54730, by norm_num⟩, p := 678229, hp := Block54528.hp678229, r := 461403, t := 356728, hrt := by decide, hc1 := Block54528.hc1678229, hpExp := Block54528.hpExp678229, ht := by decide },
  { original := ⟨54731, by norm_num⟩, p := 678329, hp := Block54528.hp678329, r := 292513, t := 516771, hrt := by decide, hc1 := Block54528.hc1678329, hpExp := Block54528.hpExp678329, ht := by decide },
  { original := ⟨54732, by norm_num⟩, p := 678343, hp := Block54528.hp678343, r := 545117, t := 496285, hrt := by decide, hc1 := Block54528.hc1678343, hpExp := Block54528.hpExp678343, ht := by decide },
  { original := ⟨54733, by norm_num⟩, p := 678367, hp := Block54528.hp678367, r := 487728, t := 85891, hrt := by decide, hc1 := Block54528.hc1678367, hpExp := Block54528.hpExp678367, ht := by decide },
  { original := ⟨54734, by norm_num⟩, p := 678371, hp := Block54528.hp678371, r := 182496, t := 326455, hrt := by decide, hc1 := Block54528.hc1678371, hpExp := Block54528.hpExp678371, ht := by decide },
  { original := ⟨54735, by norm_num⟩, p := 678371, hp := Block54528.hp678371, r := 223756, t := 27105, hrt := by decide, hc1 := Block54528.hc1678371, hpExp := Block54528.hpExp678371, ht := by decide },
  { original := ⟨54736, by norm_num⟩, p := 678371, hp := Block54528.hp678371, r := 263760, t := 324811, hrt := by decide, hc1 := Block54528.hc1678371, hpExp := Block54528.hpExp678371, ht := by decide },
  { original := ⟨54737, by norm_num⟩, p := 678401, hp := Block54528.hp678401, r := 211981, t := 58337, hrt := by decide, hc1 := Block54528.hc1678401, hpExp := Block54528.hpExp678401, ht := by decide },
  { original := ⟨54738, by norm_num⟩, p := 678407, hp := Block54528.hp678407, r := 510698, t := 521455, hrt := by decide, hc1 := Block54528.hc1678407, hpExp := Block54528.hpExp678407, ht := by decide },
  { original := ⟨54739, by norm_num⟩, p := 678421, hp := Block54528.hp678421, r := 661949, t := 185404, hrt := by decide, hc1 := Block54528.hc1678421, hpExp := Block54528.hpExp678421, ht := by decide },
  { original := ⟨54740, by norm_num⟩, p := 678463, hp := Block54528.hp678463, r := 312150, t := 499792, hrt := by decide, hc1 := Block54528.hc1678463, hpExp := Block54528.hpExp678463, ht := by decide },
  { original := ⟨54741, by norm_num⟩, p := 678499, hp := Block54528.hp678499, r := 605342, t := 598456, hrt := by decide, hc1 := Block54528.hc1678499, hpExp := Block54528.hpExp678499, ht := by decide },
  { original := ⟨54742, by norm_num⟩, p := 678533, hp := Block54528.hp678533, r := 122002, t := 600796, hrt := by decide, hc1 := Block54528.hc1678533, hpExp := Block54528.hpExp678533, ht := by decide },
  { original := ⟨54743, by norm_num⟩, p := 678553, hp := Block54528.hp678553, r := 105746, t := 548096, hrt := by decide, hc1 := Block54528.hc1678553, hpExp := Block54528.hpExp678553, ht := by decide },
  { original := ⟨54744, by norm_num⟩, p := 678553, hp := Block54528.hp678553, r := 386215, t := 648132, hrt := by decide, hc1 := Block54528.hc1678553, hpExp := Block54528.hpExp678553, ht := by decide },
  { original := ⟨54745, by norm_num⟩, p := 678553, hp := Block54528.hp678553, r := 442022, t := 160878, hrt := by decide, hc1 := Block54528.hc1678553, hpExp := Block54528.hpExp678553, ht := by decide },
  { original := ⟨54746, by norm_num⟩, p := 678563, hp := Block54528.hp678563, r := 10554, t := 328487, hrt := by decide, hc1 := Block54528.hc1678563, hpExp := Block54528.hpExp678563, ht := by decide },
  { original := ⟨54747, by norm_num⟩, p := 678563, hp := Block54528.hp678563, r := 275345, t := 616385, hrt := by decide, hc1 := Block54528.hc1678563, hpExp := Block54528.hpExp678563, ht := by decide },
  { original := ⟨54748, by norm_num⟩, p := 678563, hp := Block54528.hp678563, r := 341878, t := 412254, hrt := by decide, hc1 := Block54528.hc1678563, hpExp := Block54528.hpExp678563, ht := by decide },
  { original := ⟨54749, by norm_num⟩, p := 678577, hp := Block54528.hp678577, r := 285760, t := 117908, hrt := by decide, hc1 := Block54528.hc1678577, hpExp := Block54528.hpExp678577, ht := by decide },
  { original := ⟨54750, by norm_num⟩, p := 678581, hp := Block54528.hp678581, r := 89020, t := 613693, hrt := by decide, hc1 := Block54528.hc1678581, hpExp := Block54528.hpExp678581, ht := by decide },
  { original := ⟨54751, by norm_num⟩, p := 678593, hp := Block54528.hp678593, r := 45836, t := 215045, hrt := by decide, hc1 := Block54528.hc1678593, hpExp := Block54528.hpExp678593, ht := by decide },
  { original := ⟨54752, by norm_num⟩, p := 678593, hp := Block54528.hp678593, r := 48023, t := 241001, hrt := by decide, hc1 := Block54528.hc1678593, hpExp := Block54528.hpExp678593, ht := by decide },
  { original := ⟨54753, by norm_num⟩, p := 678593, hp := Block54528.hp678593, r := 274705, t := 222547, hrt := by decide, hc1 := Block54528.hc1678593, hpExp := Block54528.hpExp678593, ht := by decide },
  { original := ⟨54754, by norm_num⟩, p := 678599, hp := Block54528.hp678599, r := 109611, t := 304554, hrt := by decide, hc1 := Block54528.hc1678599, hpExp := Block54528.hpExp678599, ht := by decide },
  { original := ⟨54755, by norm_num⟩, p := 678607, hp := Block54528.hp678607, r := 420687, t := 665649, hrt := by decide, hc1 := Block54528.hc1678607, hpExp := Block54528.hpExp678607, ht := by decide },
  { original := ⟨54756, by norm_num⟩, p := 678649, hp := Block54528.hp678649, r := 94478, t := 611530, hrt := by decide, hc1 := Block54528.hc1678649, hpExp := Block54528.hpExp678649, ht := by decide },
  { original := ⟨54757, by norm_num⟩, p := 678649, hp := Block54528.hp678649, r := 191283, t := 624607, hrt := by decide, hc1 := Block54528.hc1678649, hpExp := Block54528.hpExp678649, ht := by decide },
  { original := ⟨54758, by norm_num⟩, p := 678649, hp := Block54528.hp678649, r := 568601, t := 121161, hrt := by decide, hc1 := Block54528.hc1678649, hpExp := Block54528.hpExp678649, ht := by decide },
  { original := ⟨54759, by norm_num⟩, p := 678653, hp := Block54528.hp678653, r := 252701, t := 67022, hrt := by decide, hc1 := Block54528.hc1678653, hpExp := Block54528.hpExp678653, ht := by decide },
  { original := ⟨54760, by norm_num⟩, p := 678659, hp := Block54528.hp678659, r := 387380, t := 366793, hrt := by decide, hc1 := Block54528.hc1678659, hpExp := Block54528.hpExp678659, ht := by decide },
  { original := ⟨54761, by norm_num⟩, p := 678659, hp := Block54528.hp678659, r := 506099, t := 94331, hrt := by decide, hc1 := Block54528.hc1678659, hpExp := Block54528.hpExp678659, ht := by decide },
  { original := ⟨54762, by norm_num⟩, p := 678659, hp := Block54528.hp678659, r := 660884, t := 217535, hrt := by decide, hc1 := Block54528.hc1678659, hpExp := Block54528.hpExp678659, ht := by decide },
  { original := ⟨54763, by norm_num⟩, p := 678719, hp := Block54528.hp678719, r := 130108, t := 99063, hrt := by decide, hc1 := Block54528.hc1678719, hpExp := Block54528.hpExp678719, ht := by decide },
  { original := ⟨54764, by norm_num⟩, p := 678719, hp := Block54528.hp678719, r := 286681, t := 458112, hrt := by decide, hc1 := Block54528.hc1678719, hpExp := Block54528.hpExp678719, ht := by decide },
  { original := ⟨54765, by norm_num⟩, p := 678719, hp := Block54528.hp678719, r := 639802, t := 121544, hrt := by decide, hc1 := Block54528.hc1678719, hpExp := Block54528.hpExp678719, ht := by decide },
  { original := ⟨54766, by norm_num⟩, p := 678721, hp := Block54528.hp678721, r := 71083, t := 428865, hrt := by decide, hc1 := Block54528.hc1678721, hpExp := Block54528.hpExp678721, ht := by decide },
  { original := ⟨54767, by norm_num⟩, p := 678721, hp := Block54528.hp678721, r := 314812, t := 518565, hrt := by decide, hc1 := Block54528.hc1678721, hpExp := Block54528.hpExp678721, ht := by decide },
  { original := ⟨54768, by norm_num⟩, p := 678721, hp := Block54528.hp678721, r := 603216, t := 410012, hrt := by decide, hc1 := Block54528.hc1678721, hpExp := Block54528.hpExp678721, ht := by decide },
  { original := ⟨54769, by norm_num⟩, p := 678731, hp := Block54528.hp678731, r := 598505, t := 326249, hrt := by decide, hc1 := Block54528.hc1678731, hpExp := Block54528.hpExp678731, ht := by decide },
  { original := ⟨54770, by norm_num⟩, p := 678761, hp := Block54528.hp678761, r := 577302, t := 335024, hrt := by decide, hc1 := Block54528.hc1678761, hpExp := Block54528.hpExp678761, ht := by decide },
  { original := ⟨54771, by norm_num⟩, p := 678763, hp := Block54528.hp678763, r := 128723, t := 404645, hrt := by decide, hc1 := Block54528.hc1678763, hpExp := Block54528.hpExp678763, ht := by decide },
  { original := ⟨54772, by norm_num⟩, p := 678767, hp := Block54528.hp678767, r := 10127, t := 345188, hrt := by decide, hc1 := Block54528.hc1678767, hpExp := Block54528.hpExp678767, ht := by decide },
  { original := ⟨54773, by norm_num⟩, p := 678767, hp := Block54528.hp678767, r := 228224, t := 1163, hrt := by decide, hc1 := Block54528.hc1678767, hpExp := Block54528.hpExp678767, ht := by decide },
  { original := ⟨54774, by norm_num⟩, p := 678767, hp := Block54528.hp678767, r := 526469, t := 332416, hrt := by decide, hc1 := Block54528.hc1678767, hpExp := Block54528.hpExp678767, ht := by decide },
  { original := ⟨54775, by norm_num⟩, p := 678773, hp := Block54528.hp678773, r := 195457, t := 598290, hrt := by decide, hc1 := Block54528.hc1678773, hpExp := Block54528.hpExp678773, ht := by decide },
  { original := ⟨54776, by norm_num⟩, p := 678809, hp := Block54528.hp678809, r := 183193, t := 496540, hrt := by decide, hc1 := Block54528.hc1678809, hpExp := Block54528.hpExp678809, ht := by decide },
  { original := ⟨54777, by norm_num⟩, p := 678809, hp := Block54528.hp678809, r := 291111, t := 41861, hrt := by decide, hc1 := Block54528.hc1678809, hpExp := Block54528.hpExp678809, ht := by decide },
  { original := ⟨54778, by norm_num⟩, p := 678809, hp := Block54528.hp678809, r := 465237, t := 140408, hrt := by decide, hc1 := Block54528.hc1678809, hpExp := Block54528.hpExp678809, ht := by decide },
  { original := ⟨54779, by norm_num⟩, p := 678823, hp := Block54528.hp678823, r := 238632, t := 389330, hrt := by decide, hc1 := Block54528.hc1678823, hpExp := Block54528.hpExp678823, ht := by decide },
  { original := ⟨54780, by norm_num⟩, p := 678823, hp := Block54528.hp678823, r := 278689, t := 513057, hrt := by decide, hc1 := Block54528.hc1678823, hpExp := Block54528.hpExp678823, ht := by decide },
  { original := ⟨54781, by norm_num⟩, p := 678823, hp := Block54528.hp678823, r := 529285, t := 455259, hrt := by decide, hc1 := Block54528.hc1678823, hpExp := Block54528.hpExp678823, ht := by decide },
  { original := ⟨54782, by norm_num⟩, p := 678829, hp := Block54528.hp678829, r := 53095, t := 213924, hrt := by decide, hc1 := Block54528.hc1678829, hpExp := Block54528.hpExp678829, ht := by decide },
  { original := ⟨54783, by norm_num⟩, p := 678871, hp := Block54528.hp678871, r := 556671, t := 625309, hrt := by decide, hc1 := Block54528.hc1678871, hpExp := Block54528.hpExp678871, ht := by decide },
  { original := ⟨54784, by norm_num⟩, p := 678883, hp := Block54528.hp678883, r := 255637, t := 240001, hrt := by decide, hc1 := Block54528.hc1678883, hpExp := Block54528.hpExp678883, ht := by decide },
  { original := ⟨54785, by norm_num⟩, p := 678901, hp := Block54528.hp678901, r := 89818, t := 322302, hrt := by decide, hc1 := Block54528.hc1678901, hpExp := Block54528.hpExp678901, ht := by decide },
  { original := ⟨54786, by norm_num⟩, p := 678901, hp := Block54528.hp678901, r := 137669, t := 348612, hrt := by decide, hc1 := Block54528.hc1678901, hpExp := Block54528.hpExp678901, ht := by decide },
  { original := ⟨54787, by norm_num⟩, p := 678901, hp := Block54528.hp678901, r := 399236, t := 7987, hrt := by decide, hc1 := Block54528.hc1678901, hpExp := Block54528.hpExp678901, ht := by decide },
  { original := ⟨54788, by norm_num⟩, p := 678907, hp := Block54528.hp678907, r := 239657, t := 432508, hrt := by decide, hc1 := Block54528.hc1678907, hpExp := Block54528.hpExp678907, ht := by decide },
  { original := ⟨54789, by norm_num⟩, p := 678907, hp := Block54528.hp678907, r := 405289, t := 167453, hrt := by decide, hc1 := Block54528.hc1678907, hpExp := Block54528.hpExp678907, ht := by decide },
  { original := ⟨54790, by norm_num⟩, p := 678907, hp := Block54528.hp678907, r := 579222, t := 78946, hrt := by decide, hc1 := Block54528.hc1678907, hpExp := Block54528.hpExp678907, ht := by decide },
  { original := ⟨54791, by norm_num⟩, p := 678943, hp := Block54528.hp678943, r := 98963, t := 173528, hrt := by decide, hc1 := Block54528.hc1678943, hpExp := Block54528.hpExp678943, ht := by decide },
  { original := ⟨54792, by norm_num⟩, p := 678949, hp := Block54528.hp678949, r := 61501, t := 251482, hrt := by decide, hc1 := Block54528.hc1678949, hpExp := Block54528.hpExp678949, ht := by decide },
  { original := ⟨54793, by norm_num⟩, p := 678949, hp := Block54528.hp678949, r := 167198, t := 576369, hrt := by decide, hc1 := Block54528.hc1678949, hpExp := Block54528.hpExp678949, ht := by decide },
  { original := ⟨54794, by norm_num⟩, p := 678949, hp := Block54528.hp678949, r := 603903, t := 530047, hrt := by decide, hc1 := Block54528.hc1678949, hpExp := Block54528.hpExp678949, ht := by decide },
  { original := ⟨54795, by norm_num⟩, p := 678959, hp := Block54528.hp678959, r := 76048, t := 119538, hrt := by decide, hc1 := Block54528.hc1678959, hpExp := Block54528.hpExp678959, ht := by decide },
  { original := ⟨54796, by norm_num⟩, p := 678971, hp := Block54528.hp678971, r := 429674, t := 263121, hrt := by decide, hc1 := Block54528.hc1678971, hpExp := Block54528.hpExp678971, ht := by decide },
  { original := ⟨54797, by norm_num⟩, p := 679051, hp := Block54528.hp679051, r := 58454, t := 645298, hrt := by decide, hc1 := Block54528.hc1679051, hpExp := Block54528.hpExp679051, ht := by decide },
  { original := ⟨54798, by norm_num⟩, p := 679087, hp := Block54528.hp679087, r := 254372, t := 593876, hrt := by decide, hc1 := Block54528.hc1679087, hpExp := Block54528.hpExp679087, ht := by decide },
  { original := ⟨54799, by norm_num⟩, p := 679123, hp := Block54528.hp679123, r := 363751, t := 414830, hrt := by decide, hc1 := Block54528.hc1679123, hpExp := Block54528.hpExp679123, ht := by decide },
  { original := ⟨54800, by norm_num⟩, p := 679153, hp := Block54528.hp679153, r := 184961, t := 587159, hrt := by decide, hc1 := Block54528.hc1679153, hpExp := Block54528.hpExp679153, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime54528 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert54528 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert54528_original : CertSeq 54528 cert54528 := by intro i; fin_cases i <;> rfl

theorem cert54528_rawRoot (i : Fin 256) : rawEval (cert54528 i).p (cert54528 i).r = 0 := by
  exact cert_rawRoot (cert54528 i)

@[simp] theorem prime54528_absNorm (i : Fin 256) :
    (prime54528 i).asIdeal.absNorm = (cert54528 i).p := by
  simp [prime54528]

@[simp] theorem prime54528_inertiaDeg (i : Fin 256) :
    (prime54528 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime54528]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert54528_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert54528_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime54528_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime54528_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
