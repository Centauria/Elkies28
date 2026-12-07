import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block33024
theorem hp390721 : Nat.Prime 390721 := by norm_num
theorem hc1390721 : (K28Cubic.c1 : ZMod 390721) ≠ 0 := by decide
theorem hpExp390721 : ¬ 390721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 390721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp390727 : Nat.Prime 390727 := by norm_num
theorem hc1390727 : (K28Cubic.c1 : ZMod 390727) ≠ 0 := by decide
theorem hpExp390727 : ¬ 390727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 390727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp390743 : Nat.Prime 390743 := by norm_num
theorem hc1390743 : (K28Cubic.c1 : ZMod 390743) ≠ 0 := by decide
theorem hpExp390743 : ¬ 390743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 390743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp390751 : Nat.Prime 390751 := by norm_num
theorem hc1390751 : (K28Cubic.c1 : ZMod 390751) ≠ 0 := by decide
theorem hpExp390751 : ¬ 390751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 390751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp390763 : Nat.Prime 390763 := by norm_num
theorem hc1390763 : (K28Cubic.c1 : ZMod 390763) ≠ 0 := by decide
theorem hpExp390763 : ¬ 390763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 390763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp390781 : Nat.Prime 390781 := by norm_num
theorem hc1390781 : (K28Cubic.c1 : ZMod 390781) ≠ 0 := by decide
theorem hpExp390781 : ¬ 390781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 390781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp390809 : Nat.Prime 390809 := by norm_num
theorem hc1390809 : (K28Cubic.c1 : ZMod 390809) ≠ 0 := by decide
theorem hpExp390809 : ¬ 390809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 390809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp390821 : Nat.Prime 390821 := by norm_num
theorem hc1390821 : (K28Cubic.c1 : ZMod 390821) ≠ 0 := by decide
theorem hpExp390821 : ¬ 390821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 390821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp390851 : Nat.Prime 390851 := by norm_num
theorem hc1390851 : (K28Cubic.c1 : ZMod 390851) ≠ 0 := by decide
theorem hpExp390851 : ¬ 390851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 390851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp390869 : Nat.Prime 390869 := by norm_num
theorem hc1390869 : (K28Cubic.c1 : ZMod 390869) ≠ 0 := by decide
theorem hpExp390869 : ¬ 390869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 390869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp390877 : Nat.Prime 390877 := by norm_num
theorem hc1390877 : (K28Cubic.c1 : ZMod 390877) ≠ 0 := by decide
theorem hpExp390877 : ¬ 390877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 390877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp390883 : Nat.Prime 390883 := by norm_num
theorem hc1390883 : (K28Cubic.c1 : ZMod 390883) ≠ 0 := by decide
theorem hpExp390883 : ¬ 390883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 390883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp390889 : Nat.Prime 390889 := by norm_num
theorem hc1390889 : (K28Cubic.c1 : ZMod 390889) ≠ 0 := by decide
theorem hpExp390889 : ¬ 390889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 390889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp390961 : Nat.Prime 390961 := by norm_num
theorem hc1390961 : (K28Cubic.c1 : ZMod 390961) ≠ 0 := by decide
theorem hpExp390961 : ¬ 390961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 390961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp391021 : Nat.Prime 391021 := by norm_num
theorem hc1391021 : (K28Cubic.c1 : ZMod 391021) ≠ 0 := by decide
theorem hpExp391021 : ¬ 391021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 391021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp391031 : Nat.Prime 391031 := by norm_num
theorem hc1391031 : (K28Cubic.c1 : ZMod 391031) ≠ 0 := by decide
theorem hpExp391031 : ¬ 391031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 391031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp391049 : Nat.Prime 391049 := by norm_num
theorem hc1391049 : (K28Cubic.c1 : ZMod 391049) ≠ 0 := by decide
theorem hpExp391049 : ¬ 391049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 391049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp391057 : Nat.Prime 391057 := by norm_num
theorem hc1391057 : (K28Cubic.c1 : ZMod 391057) ≠ 0 := by decide
theorem hpExp391057 : ¬ 391057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 391057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp391063 : Nat.Prime 391063 := by norm_num
theorem hc1391063 : (K28Cubic.c1 : ZMod 391063) ≠ 0 := by decide
theorem hpExp391063 : ¬ 391063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 391063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp391067 : Nat.Prime 391067 := by norm_num
theorem hc1391067 : (K28Cubic.c1 : ZMod 391067) ≠ 0 := by decide
theorem hpExp391067 : ¬ 391067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 391067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp391073 : Nat.Prime 391073 := by norm_num
theorem hc1391073 : (K28Cubic.c1 : ZMod 391073) ≠ 0 := by decide
theorem hpExp391073 : ¬ 391073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 391073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp391117 : Nat.Prime 391117 := by norm_num
theorem hc1391117 : (K28Cubic.c1 : ZMod 391117) ≠ 0 := by decide
theorem hpExp391117 : ¬ 391117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 391117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp391133 : Nat.Prime 391133 := by norm_num
theorem hc1391133 : (K28Cubic.c1 : ZMod 391133) ≠ 0 := by decide
theorem hpExp391133 : ¬ 391133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 391133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp391151 : Nat.Prime 391151 := by norm_num
theorem hc1391151 : (K28Cubic.c1 : ZMod 391151) ≠ 0 := by decide
theorem hpExp391151 : ¬ 391151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 391151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp391159 : Nat.Prime 391159 := by norm_num
theorem hc1391159 : (K28Cubic.c1 : ZMod 391159) ≠ 0 := by decide
theorem hpExp391159 : ¬ 391159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 391159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp391163 : Nat.Prime 391163 := by norm_num
theorem hc1391163 : (K28Cubic.c1 : ZMod 391163) ≠ 0 := by decide
theorem hpExp391163 : ¬ 391163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 391163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp391177 : Nat.Prime 391177 := by norm_num
theorem hc1391177 : (K28Cubic.c1 : ZMod 391177) ≠ 0 := by decide
theorem hpExp391177 : ¬ 391177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 391177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp391199 : Nat.Prime 391199 := by norm_num
theorem hc1391199 : (K28Cubic.c1 : ZMod 391199) ≠ 0 := by decide
theorem hpExp391199 : ¬ 391199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 391199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp391217 : Nat.Prime 391217 := by norm_num
theorem hc1391217 : (K28Cubic.c1 : ZMod 391217) ≠ 0 := by decide
theorem hpExp391217 : ¬ 391217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 391217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp391219 : Nat.Prime 391219 := by norm_num
theorem hc1391219 : (K28Cubic.c1 : ZMod 391219) ≠ 0 := by decide
theorem hpExp391219 : ¬ 391219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 391219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp391231 : Nat.Prime 391231 := by norm_num
theorem hc1391231 : (K28Cubic.c1 : ZMod 391231) ≠ 0 := by decide
theorem hpExp391231 : ¬ 391231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 391231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp391247 : Nat.Prime 391247 := by norm_num
theorem hc1391247 : (K28Cubic.c1 : ZMod 391247) ≠ 0 := by decide
theorem hpExp391247 : ¬ 391247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 391247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp391249 : Nat.Prime 391249 := by norm_num
theorem hc1391249 : (K28Cubic.c1 : ZMod 391249) ≠ 0 := by decide
theorem hpExp391249 : ¬ 391249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 391249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp391273 : Nat.Prime 391273 := by norm_num
theorem hc1391273 : (K28Cubic.c1 : ZMod 391273) ≠ 0 := by decide
theorem hpExp391273 : ¬ 391273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 391273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp391283 : Nat.Prime 391283 := by norm_num
theorem hc1391283 : (K28Cubic.c1 : ZMod 391283) ≠ 0 := by decide
theorem hpExp391283 : ¬ 391283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 391283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp391291 : Nat.Prime 391291 := by norm_num
theorem hc1391291 : (K28Cubic.c1 : ZMod 391291) ≠ 0 := by decide
theorem hpExp391291 : ¬ 391291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 391291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp391301 : Nat.Prime 391301 := by norm_num
theorem hc1391301 : (K28Cubic.c1 : ZMod 391301) ≠ 0 := by decide
theorem hpExp391301 : ¬ 391301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 391301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp391331 : Nat.Prime 391331 := by norm_num
theorem hc1391331 : (K28Cubic.c1 : ZMod 391331) ≠ 0 := by decide
theorem hpExp391331 : ¬ 391331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 391331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp391337 : Nat.Prime 391337 := by norm_num
theorem hc1391337 : (K28Cubic.c1 : ZMod 391337) ≠ 0 := by decide
theorem hpExp391337 : ¬ 391337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 391337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp391351 : Nat.Prime 391351 := by norm_num
theorem hc1391351 : (K28Cubic.c1 : ZMod 391351) ≠ 0 := by decide
theorem hpExp391351 : ¬ 391351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 391351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp391367 : Nat.Prime 391367 := by norm_num
theorem hc1391367 : (K28Cubic.c1 : ZMod 391367) ≠ 0 := by decide
theorem hpExp391367 : ¬ 391367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 391367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp391373 : Nat.Prime 391373 := by norm_num
theorem hc1391373 : (K28Cubic.c1 : ZMod 391373) ≠ 0 := by decide
theorem hpExp391373 : ¬ 391373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 391373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp391393 : Nat.Prime 391393 := by norm_num
theorem hc1391393 : (K28Cubic.c1 : ZMod 391393) ≠ 0 := by decide
theorem hpExp391393 : ¬ 391393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 391393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp391397 : Nat.Prime 391397 := by norm_num
theorem hc1391397 : (K28Cubic.c1 : ZMod 391397) ≠ 0 := by decide
theorem hpExp391397 : ¬ 391397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 391397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp391403 : Nat.Prime 391403 := by norm_num
theorem hc1391403 : (K28Cubic.c1 : ZMod 391403) ≠ 0 := by decide
theorem hpExp391403 : ¬ 391403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 391403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp391441 : Nat.Prime 391441 := by norm_num
theorem hc1391441 : (K28Cubic.c1 : ZMod 391441) ≠ 0 := by decide
theorem hpExp391441 : ¬ 391441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 391441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp391453 : Nat.Prime 391453 := by norm_num
theorem hc1391453 : (K28Cubic.c1 : ZMod 391453) ≠ 0 := by decide
theorem hpExp391453 : ¬ 391453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 391453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp391487 : Nat.Prime 391487 := by norm_num
theorem hc1391487 : (K28Cubic.c1 : ZMod 391487) ≠ 0 := by decide
theorem hpExp391487 : ¬ 391487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 391487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp391537 : Nat.Prime 391537 := by norm_num
theorem hc1391537 : (K28Cubic.c1 : ZMod 391537) ≠ 0 := by decide
theorem hpExp391537 : ¬ 391537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 391537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp391553 : Nat.Prime 391553 := by norm_num
theorem hc1391553 : (K28Cubic.c1 : ZMod 391553) ≠ 0 := by decide
theorem hpExp391553 : ¬ 391553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 391553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp391631 : Nat.Prime 391631 := by norm_num
theorem hc1391631 : (K28Cubic.c1 : ZMod 391631) ≠ 0 := by decide
theorem hpExp391631 : ¬ 391631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 391631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp391639 : Nat.Prime 391639 := by norm_num
theorem hc1391639 : (K28Cubic.c1 : ZMod 391639) ≠ 0 := by decide
theorem hpExp391639 : ¬ 391639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 391639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp391661 : Nat.Prime 391661 := by norm_num
theorem hc1391661 : (K28Cubic.c1 : ZMod 391661) ≠ 0 := by decide
theorem hpExp391661 : ¬ 391661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 391661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp391679 : Nat.Prime 391679 := by norm_num
theorem hc1391679 : (K28Cubic.c1 : ZMod 391679) ≠ 0 := by decide
theorem hpExp391679 : ¬ 391679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 391679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp391691 : Nat.Prime 391691 := by norm_num
theorem hc1391691 : (K28Cubic.c1 : ZMod 391691) ≠ 0 := by decide
theorem hpExp391691 : ¬ 391691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 391691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp391711 : Nat.Prime 391711 := by norm_num
theorem hc1391711 : (K28Cubic.c1 : ZMod 391711) ≠ 0 := by decide
theorem hpExp391711 : ¬ 391711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 391711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp391751 : Nat.Prime 391751 := by norm_num
theorem hc1391751 : (K28Cubic.c1 : ZMod 391751) ≠ 0 := by decide
theorem hpExp391751 : ¬ 391751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 391751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp391753 : Nat.Prime 391753 := by norm_num
theorem hc1391753 : (K28Cubic.c1 : ZMod 391753) ≠ 0 := by decide
theorem hpExp391753 : ¬ 391753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 391753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp391757 : Nat.Prime 391757 := by norm_num
theorem hc1391757 : (K28Cubic.c1 : ZMod 391757) ≠ 0 := by decide
theorem hpExp391757 : ¬ 391757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 391757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp391801 : Nat.Prime 391801 := by norm_num
theorem hc1391801 : (K28Cubic.c1 : ZMod 391801) ≠ 0 := by decide
theorem hpExp391801 : ¬ 391801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 391801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp391817 : Nat.Prime 391817 := by norm_num
theorem hc1391817 : (K28Cubic.c1 : ZMod 391817) ≠ 0 := by decide
theorem hpExp391817 : ¬ 391817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 391817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp391847 : Nat.Prime 391847 := by norm_num
theorem hc1391847 : (K28Cubic.c1 : ZMod 391847) ≠ 0 := by decide
theorem hpExp391847 : ¬ 391847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 391847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp391861 : Nat.Prime 391861 := by norm_num
theorem hc1391861 : (K28Cubic.c1 : ZMod 391861) ≠ 0 := by decide
theorem hpExp391861 : ¬ 391861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 391861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp391873 : Nat.Prime 391873 := by norm_num
theorem hc1391873 : (K28Cubic.c1 : ZMod 391873) ≠ 0 := by decide
theorem hpExp391873 : ¬ 391873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 391873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp391879 : Nat.Prime 391879 := by norm_num
theorem hc1391879 : (K28Cubic.c1 : ZMod 391879) ≠ 0 := by decide
theorem hpExp391879 : ¬ 391879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 391879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp391889 : Nat.Prime 391889 := by norm_num
theorem hc1391889 : (K28Cubic.c1 : ZMod 391889) ≠ 0 := by decide
theorem hpExp391889 : ¬ 391889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 391889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp391891 : Nat.Prime 391891 := by norm_num
theorem hc1391891 : (K28Cubic.c1 : ZMod 391891) ≠ 0 := by decide
theorem hpExp391891 : ¬ 391891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 391891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp391903 : Nat.Prime 391903 := by norm_num
theorem hc1391903 : (K28Cubic.c1 : ZMod 391903) ≠ 0 := by decide
theorem hpExp391903 : ¬ 391903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 391903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp391921 : Nat.Prime 391921 := by norm_num
theorem hc1391921 : (K28Cubic.c1 : ZMod 391921) ≠ 0 := by decide
theorem hpExp391921 : ¬ 391921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 391921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp391939 : Nat.Prime 391939 := by norm_num
theorem hc1391939 : (K28Cubic.c1 : ZMod 391939) ≠ 0 := by decide
theorem hpExp391939 : ¬ 391939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 391939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp391967 : Nat.Prime 391967 := by norm_num
theorem hc1391967 : (K28Cubic.c1 : ZMod 391967) ≠ 0 := by decide
theorem hpExp391967 : ¬ 391967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 391967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp392011 : Nat.Prime 392011 := by norm_num
theorem hc1392011 : (K28Cubic.c1 : ZMod 392011) ≠ 0 := by decide
theorem hpExp392011 : ¬ 392011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 392011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp392053 : Nat.Prime 392053 := by norm_num
theorem hc1392053 : (K28Cubic.c1 : ZMod 392053) ≠ 0 := by decide
theorem hpExp392053 : ¬ 392053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 392053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp392069 : Nat.Prime 392069 := by norm_num
theorem hc1392069 : (K28Cubic.c1 : ZMod 392069) ≠ 0 := by decide
theorem hpExp392069 : ¬ 392069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 392069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp392087 : Nat.Prime 392087 := by norm_num
theorem hc1392087 : (K28Cubic.c1 : ZMod 392087) ≠ 0 := by decide
theorem hpExp392087 : ¬ 392087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 392087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp392099 : Nat.Prime 392099 := by norm_num
theorem hc1392099 : (K28Cubic.c1 : ZMod 392099) ≠ 0 := by decide
theorem hpExp392099 : ¬ 392099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 392099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp392111 : Nat.Prime 392111 := by norm_num
theorem hc1392111 : (K28Cubic.c1 : ZMod 392111) ≠ 0 := by decide
theorem hpExp392111 : ¬ 392111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 392111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp392143 : Nat.Prime 392143 := by norm_num
theorem hc1392143 : (K28Cubic.c1 : ZMod 392143) ≠ 0 := by decide
theorem hpExp392143 : ¬ 392143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 392143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp392177 : Nat.Prime 392177 := by norm_num
theorem hc1392177 : (K28Cubic.c1 : ZMod 392177) ≠ 0 := by decide
theorem hpExp392177 : ¬ 392177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 392177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp392209 : Nat.Prime 392209 := by norm_num
theorem hc1392209 : (K28Cubic.c1 : ZMod 392209) ≠ 0 := by decide
theorem hpExp392209 : ¬ 392209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 392209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp392213 : Nat.Prime 392213 := by norm_num
theorem hc1392213 : (K28Cubic.c1 : ZMod 392213) ≠ 0 := by decide
theorem hpExp392213 : ¬ 392213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 392213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp392221 : Nat.Prime 392221 := by norm_num
theorem hc1392221 : (K28Cubic.c1 : ZMod 392221) ≠ 0 := by decide
theorem hpExp392221 : ¬ 392221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 392221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp392251 : Nat.Prime 392251 := by norm_num
theorem hc1392251 : (K28Cubic.c1 : ZMod 392251) ≠ 0 := by decide
theorem hpExp392251 : ¬ 392251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 392251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp392261 : Nat.Prime 392261 := by norm_num
theorem hc1392261 : (K28Cubic.c1 : ZMod 392261) ≠ 0 := by decide
theorem hpExp392261 : ¬ 392261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 392261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp392263 : Nat.Prime 392263 := by norm_num
theorem hc1392263 : (K28Cubic.c1 : ZMod 392263) ≠ 0 := by decide
theorem hpExp392263 : ¬ 392263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 392263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp392281 : Nat.Prime 392281 := by norm_num
theorem hc1392281 : (K28Cubic.c1 : ZMod 392281) ≠ 0 := by decide
theorem hpExp392281 : ¬ 392281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 392281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp392297 : Nat.Prime 392297 := by norm_num
theorem hc1392297 : (K28Cubic.c1 : ZMod 392297) ≠ 0 := by decide
theorem hpExp392297 : ¬ 392297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 392297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp392299 : Nat.Prime 392299 := by norm_num
theorem hc1392299 : (K28Cubic.c1 : ZMod 392299) ≠ 0 := by decide
theorem hpExp392299 : ¬ 392299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 392299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp392333 : Nat.Prime 392333 := by norm_num
theorem hc1392333 : (K28Cubic.c1 : ZMod 392333) ≠ 0 := by decide
theorem hpExp392333 : ¬ 392333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 392333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp392339 : Nat.Prime 392339 := by norm_num
theorem hc1392339 : (K28Cubic.c1 : ZMod 392339) ≠ 0 := by decide
theorem hpExp392339 : ¬ 392339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 392339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp392351 : Nat.Prime 392351 := by norm_num
theorem hc1392351 : (K28Cubic.c1 : ZMod 392351) ≠ 0 := by decide
theorem hpExp392351 : ¬ 392351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 392351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp392363 : Nat.Prime 392363 := by norm_num
theorem hc1392363 : (K28Cubic.c1 : ZMod 392363) ≠ 0 := by decide
theorem hpExp392363 : ¬ 392363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 392363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp392383 : Nat.Prime 392383 := by norm_num
theorem hc1392383 : (K28Cubic.c1 : ZMod 392383) ≠ 0 := by decide
theorem hpExp392383 : ¬ 392383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 392383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp392437 : Nat.Prime 392437 := by norm_num
theorem hc1392437 : (K28Cubic.c1 : ZMod 392437) ≠ 0 := by decide
theorem hpExp392437 : ¬ 392437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 392437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp392477 : Nat.Prime 392477 := by norm_num
theorem hc1392477 : (K28Cubic.c1 : ZMod 392477) ≠ 0 := by decide
theorem hpExp392477 : ¬ 392477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 392477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp392503 : Nat.Prime 392503 := by norm_num
theorem hc1392503 : (K28Cubic.c1 : ZMod 392503) ≠ 0 := by decide
theorem hpExp392503 : ¬ 392503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 392503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp392519 : Nat.Prime 392519 := by norm_num
theorem hc1392519 : (K28Cubic.c1 : ZMod 392519) ≠ 0 := by decide
theorem hpExp392519 : ¬ 392519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 392519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp392531 : Nat.Prime 392531 := by norm_num
theorem hc1392531 : (K28Cubic.c1 : ZMod 392531) ≠ 0 := by decide
theorem hpExp392531 : ¬ 392531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 392531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp392543 : Nat.Prime 392543 := by norm_num
theorem hc1392543 : (K28Cubic.c1 : ZMod 392543) ≠ 0 := by decide
theorem hpExp392543 : ¬ 392543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 392543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp392549 : Nat.Prime 392549 := by norm_num
theorem hc1392549 : (K28Cubic.c1 : ZMod 392549) ≠ 0 := by decide
theorem hpExp392549 : ¬ 392549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 392549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp392593 : Nat.Prime 392593 := by norm_num
theorem hc1392593 : (K28Cubic.c1 : ZMod 392593) ≠ 0 := by decide
theorem hpExp392593 : ¬ 392593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 392593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp392611 : Nat.Prime 392611 := by norm_num
theorem hc1392611 : (K28Cubic.c1 : ZMod 392611) ≠ 0 := by decide
theorem hpExp392611 : ¬ 392611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 392611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp392629 : Nat.Prime 392629 := by norm_num
theorem hc1392629 : (K28Cubic.c1 : ZMod 392629) ≠ 0 := by decide
theorem hpExp392629 : ¬ 392629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 392629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp392647 : Nat.Prime 392647 := by norm_num
theorem hc1392647 : (K28Cubic.c1 : ZMod 392647) ≠ 0 := by decide
theorem hpExp392647 : ¬ 392647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 392647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp392699 : Nat.Prime 392699 := by norm_num
theorem hc1392699 : (K28Cubic.c1 : ZMod 392699) ≠ 0 := by decide
theorem hpExp392699 : ¬ 392699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 392699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp392737 : Nat.Prime 392737 := by norm_num
theorem hc1392737 : (K28Cubic.c1 : ZMod 392737) ≠ 0 := by decide
theorem hpExp392737 : ¬ 392737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 392737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp392741 : Nat.Prime 392741 := by norm_num
theorem hc1392741 : (K28Cubic.c1 : ZMod 392741) ≠ 0 := by decide
theorem hpExp392741 : ¬ 392741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 392741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp392761 : Nat.Prime 392761 := by norm_num
theorem hc1392761 : (K28Cubic.c1 : ZMod 392761) ≠ 0 := by decide
theorem hpExp392761 : ¬ 392761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 392761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp392767 : Nat.Prime 392767 := by norm_num
theorem hc1392767 : (K28Cubic.c1 : ZMod 392767) ≠ 0 := by decide
theorem hpExp392767 : ¬ 392767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 392767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp392827 : Nat.Prime 392827 := by norm_num
theorem hc1392827 : (K28Cubic.c1 : ZMod 392827) ≠ 0 := by decide
theorem hpExp392827 : ¬ 392827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 392827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp392831 : Nat.Prime 392831 := by norm_num
theorem hc1392831 : (K28Cubic.c1 : ZMod 392831) ≠ 0 := by decide
theorem hpExp392831 : ¬ 392831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 392831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp392849 : Nat.Prime 392849 := by norm_num
theorem hc1392849 : (K28Cubic.c1 : ZMod 392849) ≠ 0 := by decide
theorem hpExp392849 : ¬ 392849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 392849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp392857 : Nat.Prime 392857 := by norm_num
theorem hc1392857 : (K28Cubic.c1 : ZMod 392857) ≠ 0 := by decide
theorem hpExp392857 : ¬ 392857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 392857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp392879 : Nat.Prime 392879 := by norm_num
theorem hc1392879 : (K28Cubic.c1 : ZMod 392879) ≠ 0 := by decide
theorem hpExp392879 : ¬ 392879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 392879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp392893 : Nat.Prime 392893 := by norm_num
theorem hc1392893 : (K28Cubic.c1 : ZMod 392893) ≠ 0 := by decide
theorem hpExp392893 : ¬ 392893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 392893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp392923 : Nat.Prime 392923 := by norm_num
theorem hc1392923 : (K28Cubic.c1 : ZMod 392923) ≠ 0 := by decide
theorem hpExp392923 : ¬ 392923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 392923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp392927 : Nat.Prime 392927 := by norm_num
theorem hc1392927 : (K28Cubic.c1 : ZMod 392927) ≠ 0 := by decide
theorem hpExp392927 : ¬ 392927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 392927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp392929 : Nat.Prime 392929 := by norm_num
theorem hc1392929 : (K28Cubic.c1 : ZMod 392929) ≠ 0 := by decide
theorem hpExp392929 : ¬ 392929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 392929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp392963 : Nat.Prime 392963 := by norm_num
theorem hc1392963 : (K28Cubic.c1 : ZMod 392963) ≠ 0 := by decide
theorem hpExp392963 : ¬ 392963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 392963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp392969 : Nat.Prime 392969 := by norm_num
theorem hc1392969 : (K28Cubic.c1 : ZMod 392969) ≠ 0 := by decide
theorem hpExp392969 : ¬ 392969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 392969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp393007 : Nat.Prime 393007 := by norm_num
theorem hc1393007 : (K28Cubic.c1 : ZMod 393007) ≠ 0 := by decide
theorem hpExp393007 : ¬ 393007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 393007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp393017 : Nat.Prime 393017 := by norm_num
theorem hc1393017 : (K28Cubic.c1 : ZMod 393017) ≠ 0 := by decide
theorem hpExp393017 : ¬ 393017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 393017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp393073 : Nat.Prime 393073 := by norm_num
theorem hc1393073 : (K28Cubic.c1 : ZMod 393073) ≠ 0 := by decide
theorem hpExp393073 : ¬ 393073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 393073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp393077 : Nat.Prime 393077 := by norm_num
theorem hc1393077 : (K28Cubic.c1 : ZMod 393077) ≠ 0 := by decide
theorem hpExp393077 : ¬ 393077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 393077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp393083 : Nat.Prime 393083 := by norm_num
theorem hc1393083 : (K28Cubic.c1 : ZMod 393083) ≠ 0 := by decide
theorem hpExp393083 : ¬ 393083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 393083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp393097 : Nat.Prime 393097 := by norm_num
theorem hc1393097 : (K28Cubic.c1 : ZMod 393097) ≠ 0 := by decide
theorem hpExp393097 : ¬ 393097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 393097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp393103 : Nat.Prime 393103 := by norm_num
theorem hc1393103 : (K28Cubic.c1 : ZMod 393103) ≠ 0 := by decide
theorem hpExp393103 : ¬ 393103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 393103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp393137 : Nat.Prime 393137 := by norm_num
theorem hc1393137 : (K28Cubic.c1 : ZMod 393137) ≠ 0 := by decide
theorem hpExp393137 : ¬ 393137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 393137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp393157 : Nat.Prime 393157 := by norm_num
theorem hc1393157 : (K28Cubic.c1 : ZMod 393157) ≠ 0 := by decide
theorem hpExp393157 : ¬ 393157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 393157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp393161 : Nat.Prime 393161 := by norm_num
theorem hc1393161 : (K28Cubic.c1 : ZMod 393161) ≠ 0 := by decide
theorem hpExp393161 : ¬ 393161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 393161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp393181 : Nat.Prime 393181 := by norm_num
theorem hc1393181 : (K28Cubic.c1 : ZMod 393181) ≠ 0 := by decide
theorem hpExp393181 : ¬ 393181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 393181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp393191 : Nat.Prime 393191 := by norm_num
theorem hc1393191 : (K28Cubic.c1 : ZMod 393191) ≠ 0 := by decide
theorem hpExp393191 : ¬ 393191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 393191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp393203 : Nat.Prime 393203 := by norm_num
theorem hc1393203 : (K28Cubic.c1 : ZMod 393203) ≠ 0 := by decide
theorem hpExp393203 : ¬ 393203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 393203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp393209 : Nat.Prime 393209 := by norm_num
theorem hc1393209 : (K28Cubic.c1 : ZMod 393209) ≠ 0 := by decide
theorem hpExp393209 : ¬ 393209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 393209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp393241 : Nat.Prime 393241 := by norm_num
theorem hc1393241 : (K28Cubic.c1 : ZMod 393241) ≠ 0 := by decide
theorem hpExp393241 : ¬ 393241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 393241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp393257 : Nat.Prime 393257 := by norm_num
theorem hc1393257 : (K28Cubic.c1 : ZMod 393257) ≠ 0 := by decide
theorem hpExp393257 : ¬ 393257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 393257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp393287 : Nat.Prime 393287 := by norm_num
theorem hc1393287 : (K28Cubic.c1 : ZMod 393287) ≠ 0 := by decide
theorem hpExp393287 : ¬ 393287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 393287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp393299 : Nat.Prime 393299 := by norm_num
theorem hc1393299 : (K28Cubic.c1 : ZMod 393299) ≠ 0 := by decide
theorem hpExp393299 : ¬ 393299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 393299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp393301 : Nat.Prime 393301 := by norm_num
theorem hc1393301 : (K28Cubic.c1 : ZMod 393301) ≠ 0 := by decide
theorem hpExp393301 : ¬ 393301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 393301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp393383 : Nat.Prime 393383 := by norm_num
theorem hc1393383 : (K28Cubic.c1 : ZMod 393383) ≠ 0 := by decide
theorem hpExp393383 : ¬ 393383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 393383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp393401 : Nat.Prime 393401 := by norm_num
theorem hc1393401 : (K28Cubic.c1 : ZMod 393401) ≠ 0 := by decide
theorem hpExp393401 : ¬ 393401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 393401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp393403 : Nat.Prime 393403 := by norm_num
theorem hc1393403 : (K28Cubic.c1 : ZMod 393403) ≠ 0 := by decide
theorem hpExp393403 : ¬ 393403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 393403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp393413 : Nat.Prime 393413 := by norm_num
theorem hc1393413 : (K28Cubic.c1 : ZMod 393413) ≠ 0 := by decide
theorem hpExp393413 : ¬ 393413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 393413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp393473 : Nat.Prime 393473 := by norm_num
theorem hc1393473 : (K28Cubic.c1 : ZMod 393473) ≠ 0 := by decide
theorem hpExp393473 : ¬ 393473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 393473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp393479 : Nat.Prime 393479 := by norm_num
theorem hc1393479 : (K28Cubic.c1 : ZMod 393479) ≠ 0 := by decide
theorem hpExp393479 : ¬ 393479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 393479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp393521 : Nat.Prime 393521 := by norm_num
theorem hc1393521 : (K28Cubic.c1 : ZMod 393521) ≠ 0 := by decide
theorem hpExp393521 : ¬ 393521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 393521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp393539 : Nat.Prime 393539 := by norm_num
theorem hc1393539 : (K28Cubic.c1 : ZMod 393539) ≠ 0 := by decide
theorem hpExp393539 : ¬ 393539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 393539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp393541 : Nat.Prime 393541 := by norm_num
theorem hc1393541 : (K28Cubic.c1 : ZMod 393541) ≠ 0 := by decide
theorem hpExp393541 : ¬ 393541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 393541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp393557 : Nat.Prime 393557 := by norm_num
theorem hc1393557 : (K28Cubic.c1 : ZMod 393557) ≠ 0 := by decide
theorem hpExp393557 : ¬ 393557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 393557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp393577 : Nat.Prime 393577 := by norm_num
theorem hc1393577 : (K28Cubic.c1 : ZMod 393577) ≠ 0 := by decide
theorem hpExp393577 : ¬ 393577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 393577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp393581 : Nat.Prime 393581 := by norm_num
theorem hc1393581 : (K28Cubic.c1 : ZMod 393581) ≠ 0 := by decide
theorem hpExp393581 : ¬ 393581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 393581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp393583 : Nat.Prime 393583 := by norm_num
theorem hc1393583 : (K28Cubic.c1 : ZMod 393583) ≠ 0 := by decide
theorem hpExp393583 : ¬ 393583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 393583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp393587 : Nat.Prime 393587 := by norm_num
theorem hc1393587 : (K28Cubic.c1 : ZMod 393587) ≠ 0 := by decide
theorem hpExp393587 : ¬ 393587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 393587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp393593 : Nat.Prime 393593 := by norm_num
theorem hc1393593 : (K28Cubic.c1 : ZMod 393593) ≠ 0 := by decide
theorem hpExp393593 : ¬ 393593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 393593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp393611 : Nat.Prime 393611 := by norm_num
theorem hc1393611 : (K28Cubic.c1 : ZMod 393611) ≠ 0 := by decide
theorem hpExp393611 : ¬ 393611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 393611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp393629 : Nat.Prime 393629 := by norm_num
theorem hc1393629 : (K28Cubic.c1 : ZMod 393629) ≠ 0 := by decide
theorem hpExp393629 : ¬ 393629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 393629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block33024

/-- Raw-root certificates 33024 through 33279; original columns are stored explicitly. -/
def cert33024 : Fin 256 → RootCert := ![
  { original := ⟨33041, by norm_num⟩, p := 390721, hp := Block33024.hp390721, r := 326109, t := 353637, hrt := by decide, hc1 := Block33024.hc1390721, hpExp := Block33024.hpExp390721, ht := by decide },
  { original := ⟨33042, by norm_num⟩, p := 390727, hp := Block33024.hp390727, r := 209820, t := 149581, hrt := by decide, hc1 := Block33024.hc1390727, hpExp := Block33024.hpExp390727, ht := by decide },
  { original := ⟨33043, by norm_num⟩, p := 390743, hp := Block33024.hp390743, r := 51198, t := 95717, hrt := by decide, hc1 := Block33024.hc1390743, hpExp := Block33024.hpExp390743, ht := by decide },
  { original := ⟨33044, by norm_num⟩, p := 390751, hp := Block33024.hp390751, r := 358690, t := 265180, hrt := by decide, hc1 := Block33024.hc1390751, hpExp := Block33024.hpExp390751, ht := by decide },
  { original := ⟨33045, by norm_num⟩, p := 390763, hp := Block33024.hp390763, r := 137320, t := 28173, hrt := by decide, hc1 := Block33024.hc1390763, hpExp := Block33024.hpExp390763, ht := by decide },
  { original := ⟨33046, by norm_num⟩, p := 390763, hp := Block33024.hp390763, r := 213354, t := 342004, hrt := by decide, hc1 := Block33024.hc1390763, hpExp := Block33024.hpExp390763, ht := by decide },
  { original := ⟨33047, by norm_num⟩, p := 390763, hp := Block33024.hp390763, r := 310943, t := 20586, hrt := by decide, hc1 := Block33024.hc1390763, hpExp := Block33024.hpExp390763, ht := by decide },
  { original := ⟨33048, by norm_num⟩, p := 390781, hp := Block33024.hp390781, r := 37441, t := 149511, hrt := by decide, hc1 := Block33024.hc1390781, hpExp := Block33024.hpExp390781, ht := by decide },
  { original := ⟨33049, by norm_num⟩, p := 390781, hp := Block33024.hp390781, r := 152799, t := 236807, hrt := by decide, hc1 := Block33024.hc1390781, hpExp := Block33024.hpExp390781, ht := by decide },
  { original := ⟨33050, by norm_num⟩, p := 390781, hp := Block33024.hp390781, r := 219429, t := 4463, hrt := by decide, hc1 := Block33024.hc1390781, hpExp := Block33024.hpExp390781, ht := by decide },
  { original := ⟨33051, by norm_num⟩, p := 390809, hp := Block33024.hp390809, r := 231008, t := 136942, hrt := by decide, hc1 := Block33024.hc1390809, hpExp := Block33024.hpExp390809, ht := by decide },
  { original := ⟨33052, by norm_num⟩, p := 390821, hp := Block33024.hp390821, r := 125706, t := 14930, hrt := by decide, hc1 := Block33024.hc1390821, hpExp := Block33024.hpExp390821, ht := by decide },
  { original := ⟨33053, by norm_num⟩, p := 390821, hp := Block33024.hp390821, r := 164463, t := 171853, hrt := by decide, hc1 := Block33024.hc1390821, hpExp := Block33024.hpExp390821, ht := by decide },
  { original := ⟨33054, by norm_num⟩, p := 390821, hp := Block33024.hp390821, r := 174143, t := 204038, hrt := by decide, hc1 := Block33024.hc1390821, hpExp := Block33024.hpExp390821, ht := by decide },
  { original := ⟨33055, by norm_num⟩, p := 390851, hp := Block33024.hp390851, r := 105627, t := 270079, hrt := by decide, hc1 := Block33024.hc1390851, hpExp := Block33024.hpExp390851, ht := by decide },
  { original := ⟨33056, by norm_num⟩, p := 390851, hp := Block33024.hp390851, r := 120212, t := 113757, hrt := by decide, hc1 := Block33024.hc1390851, hpExp := Block33024.hpExp390851, ht := by decide },
  { original := ⟨33057, by norm_num⟩, p := 390851, hp := Block33024.hp390851, r := 196989, t := 7015, hrt := by decide, hc1 := Block33024.hc1390851, hpExp := Block33024.hpExp390851, ht := by decide },
  { original := ⟨33058, by norm_num⟩, p := 390869, hp := Block33024.hp390869, r := 215896, t := 344565, hrt := by decide, hc1 := Block33024.hc1390869, hpExp := Block33024.hpExp390869, ht := by decide },
  { original := ⟨33059, by norm_num⟩, p := 390877, hp := Block33024.hp390877, r := 278679, t := 324922, hrt := by decide, hc1 := Block33024.hc1390877, hpExp := Block33024.hpExp390877, ht := by decide },
  { original := ⟨33060, by norm_num⟩, p := 390883, hp := Block33024.hp390883, r := 222952, t := 54549, hrt := by decide, hc1 := Block33024.hc1390883, hpExp := Block33024.hpExp390883, ht := by decide },
  { original := ⟨33061, by norm_num⟩, p := 390889, hp := Block33024.hp390889, r := 30456, t := 295113, hrt := by decide, hc1 := Block33024.hc1390889, hpExp := Block33024.hpExp390889, ht := by decide },
  { original := ⟨33062, by norm_num⟩, p := 390961, hp := Block33024.hp390961, r := 123553, t := 181775, hrt := by decide, hc1 := Block33024.hc1390961, hpExp := Block33024.hpExp390961, ht := by decide },
  { original := ⟨33063, by norm_num⟩, p := 391021, hp := Block33024.hp391021, r := 310241, t := 325391, hrt := by decide, hc1 := Block33024.hc1391021, hpExp := Block33024.hpExp391021, ht := by decide },
  { original := ⟨33064, by norm_num⟩, p := 391021, hp := Block33024.hp391021, r := 334829, t := 125314, hrt := by decide, hc1 := Block33024.hc1391021, hpExp := Block33024.hpExp391021, ht := by decide },
  { original := ⟨33065, by norm_num⟩, p := 391021, hp := Block33024.hp391021, r := 390184, t := 331337, hrt := by decide, hc1 := Block33024.hc1391021, hpExp := Block33024.hpExp391021, ht := by decide },
  { original := ⟨33066, by norm_num⟩, p := 391031, hp := Block33024.hp391031, r := 187921, t := 204172, hrt := by decide, hc1 := Block33024.hc1391031, hpExp := Block33024.hpExp391031, ht := by decide },
  { original := ⟨33067, by norm_num⟩, p := 391049, hp := Block33024.hp391049, r := 58768, t := 42742, hrt := by decide, hc1 := Block33024.hc1391049, hpExp := Block33024.hpExp391049, ht := by decide },
  { original := ⟨33068, by norm_num⟩, p := 391049, hp := Block33024.hp391049, r := 297519, t := 14057, hrt := by decide, hc1 := Block33024.hc1391049, hpExp := Block33024.hpExp391049, ht := by decide },
  { original := ⟨33069, by norm_num⟩, p := 391049, hp := Block33024.hp391049, r := 304559, t := 334250, hrt := by decide, hc1 := Block33024.hc1391049, hpExp := Block33024.hpExp391049, ht := by decide },
  { original := ⟨33070, by norm_num⟩, p := 391057, hp := Block33024.hp391057, r := 23079, t := 2298, hrt := by decide, hc1 := Block33024.hc1391057, hpExp := Block33024.hpExp391057, ht := by decide },
  { original := ⟨33071, by norm_num⟩, p := 391063, hp := Block33024.hp391063, r := 65853, t := 214988, hrt := by decide, hc1 := Block33024.hc1391063, hpExp := Block33024.hpExp391063, ht := by decide },
  { original := ⟨33072, by norm_num⟩, p := 391063, hp := Block33024.hp391063, r := 104997, t := 204848, hrt := by decide, hc1 := Block33024.hc1391063, hpExp := Block33024.hpExp391063, ht := by decide },
  { original := ⟨33073, by norm_num⟩, p := 391063, hp := Block33024.hp391063, r := 329323, t := 362290, hrt := by decide, hc1 := Block33024.hc1391063, hpExp := Block33024.hpExp391063, ht := by decide },
  { original := ⟨33074, by norm_num⟩, p := 391067, hp := Block33024.hp391067, r := 291794, t := 25441, hrt := by decide, hc1 := Block33024.hc1391067, hpExp := Block33024.hpExp391067, ht := by decide },
  { original := ⟨33075, by norm_num⟩, p := 391073, hp := Block33024.hp391073, r := 155528, t := 118201, hrt := by decide, hc1 := Block33024.hc1391073, hpExp := Block33024.hpExp391073, ht := by decide },
  { original := ⟨33076, by norm_num⟩, p := 391117, hp := Block33024.hp391117, r := 254190, t := 95031, hrt := by decide, hc1 := Block33024.hc1391117, hpExp := Block33024.hpExp391117, ht := by decide },
  { original := ⟨33077, by norm_num⟩, p := 391133, hp := Block33024.hp391133, r := 15529, t := 87587, hrt := by decide, hc1 := Block33024.hc1391133, hpExp := Block33024.hpExp391133, ht := by decide },
  { original := ⟨33078, by norm_num⟩, p := 391133, hp := Block33024.hp391133, r := 279586, t := 233292, hrt := by decide, hc1 := Block33024.hc1391133, hpExp := Block33024.hpExp391133, ht := by decide },
  { original := ⟨33079, by norm_num⟩, p := 391133, hp := Block33024.hp391133, r := 314319, t := 70254, hrt := by decide, hc1 := Block33024.hc1391133, hpExp := Block33024.hpExp391133, ht := by decide },
  { original := ⟨33080, by norm_num⟩, p := 391151, hp := Block33024.hp391151, r := 267042, t := 255413, hrt := by decide, hc1 := Block33024.hc1391151, hpExp := Block33024.hpExp391151, ht := by decide },
  { original := ⟨33081, by norm_num⟩, p := 391159, hp := Block33024.hp391159, r := 3525, t := 90266, hrt := by decide, hc1 := Block33024.hc1391159, hpExp := Block33024.hpExp391159, ht := by decide },
  { original := ⟨33082, by norm_num⟩, p := 391159, hp := Block33024.hp391159, r := 65017, t := 346085, hrt := by decide, hc1 := Block33024.hc1391159, hpExp := Block33024.hpExp391159, ht := by decide },
  { original := ⟨33083, by norm_num⟩, p := 391159, hp := Block33024.hp391159, r := 215407, t := 345967, hrt := by decide, hc1 := Block33024.hc1391159, hpExp := Block33024.hpExp391159, ht := by decide },
  { original := ⟨33084, by norm_num⟩, p := 391163, hp := Block33024.hp391163, r := 259400, t := 273114, hrt := by decide, hc1 := Block33024.hc1391163, hpExp := Block33024.hpExp391163, ht := by decide },
  { original := ⟨33085, by norm_num⟩, p := 391177, hp := Block33024.hp391177, r := 3351, t := 4265, hrt := by decide, hc1 := Block33024.hc1391177, hpExp := Block33024.hpExp391177, ht := by decide },
  { original := ⟨33086, by norm_num⟩, p := 391177, hp := Block33024.hp391177, r := 153665, t := 292407, hrt := by decide, hc1 := Block33024.hc1391177, hpExp := Block33024.hpExp391177, ht := by decide },
  { original := ⟨33087, by norm_num⟩, p := 391177, hp := Block33024.hp391177, r := 188335, t := 94505, hrt := by decide, hc1 := Block33024.hc1391177, hpExp := Block33024.hpExp391177, ht := by decide },
  { original := ⟨33088, by norm_num⟩, p := 391199, hp := Block33024.hp391199, r := 95070, t := 362185, hrt := by decide, hc1 := Block33024.hc1391199, hpExp := Block33024.hpExp391199, ht := by decide },
  { original := ⟨33089, by norm_num⟩, p := 391217, hp := Block33024.hp391217, r := 161427, t := 311895, hrt := by decide, hc1 := Block33024.hc1391217, hpExp := Block33024.hpExp391217, ht := by decide },
  { original := ⟨33090, by norm_num⟩, p := 391219, hp := Block33024.hp391219, r := 194741, t := 114583, hrt := by decide, hc1 := Block33024.hc1391219, hpExp := Block33024.hpExp391219, ht := by decide },
  { original := ⟨33091, by norm_num⟩, p := 391231, hp := Block33024.hp391231, r := 112382, t := 117791, hrt := by decide, hc1 := Block33024.hc1391231, hpExp := Block33024.hpExp391231, ht := by decide },
  { original := ⟨33092, by norm_num⟩, p := 391247, hp := Block33024.hp391247, r := 37456, t := 33550, hrt := by decide, hc1 := Block33024.hc1391247, hpExp := Block33024.hpExp391247, ht := by decide },
  { original := ⟨33093, by norm_num⟩, p := 391247, hp := Block33024.hp391247, r := 303504, t := 182692, hrt := by decide, hc1 := Block33024.hc1391247, hpExp := Block33024.hpExp391247, ht := by decide },
  { original := ⟨33094, by norm_num⟩, p := 391247, hp := Block33024.hp391247, r := 376765, t := 175005, hrt := by decide, hc1 := Block33024.hc1391247, hpExp := Block33024.hpExp391247, ht := by decide },
  { original := ⟨33095, by norm_num⟩, p := 391249, hp := Block33024.hp391249, r := 21607, t := 148276, hrt := by decide, hc1 := Block33024.hc1391249, hpExp := Block33024.hpExp391249, ht := by decide },
  { original := ⟨33096, by norm_num⟩, p := 391249, hp := Block33024.hp391249, r := 174086, t := 108744, hrt := by decide, hc1 := Block33024.hc1391249, hpExp := Block33024.hpExp391249, ht := by decide },
  { original := ⟨33097, by norm_num⟩, p := 391249, hp := Block33024.hp391249, r := 227994, t := 134229, hrt := by decide, hc1 := Block33024.hc1391249, hpExp := Block33024.hpExp391249, ht := by decide },
  { original := ⟨33098, by norm_num⟩, p := 391273, hp := Block33024.hp391273, r := 59941, t := 347597, hrt := by decide, hc1 := Block33024.hc1391273, hpExp := Block33024.hpExp391273, ht := by decide },
  { original := ⟨33099, by norm_num⟩, p := 391283, hp := Block33024.hp391283, r := 281734, t := 67727, hrt := by decide, hc1 := Block33024.hc1391283, hpExp := Block33024.hpExp391283, ht := by decide },
  { original := ⟨33100, by norm_num⟩, p := 391291, hp := Block33024.hp391291, r := 34918, t := 237328, hrt := by decide, hc1 := Block33024.hc1391291, hpExp := Block33024.hpExp391291, ht := by decide },
  { original := ⟨33101, by norm_num⟩, p := 391301, hp := Block33024.hp391301, r := 144406, t := 171380, hrt := by decide, hc1 := Block33024.hc1391301, hpExp := Block33024.hpExp391301, ht := by decide },
  { original := ⟨33102, by norm_num⟩, p := 391301, hp := Block33024.hp391301, r := 312815, t := 299537, hrt := by decide, hc1 := Block33024.hc1391301, hpExp := Block33024.hpExp391301, ht := by decide },
  { original := ⟨33103, by norm_num⟩, p := 391301, hp := Block33024.hp391301, r := 386214, t := 311685, hrt := by decide, hc1 := Block33024.hc1391301, hpExp := Block33024.hpExp391301, ht := by decide },
  { original := ⟨33104, by norm_num⟩, p := 391331, hp := Block33024.hp391331, r := 377230, t := 357125, hrt := by decide, hc1 := Block33024.hc1391331, hpExp := Block33024.hpExp391331, ht := by decide },
  { original := ⟨33105, by norm_num⟩, p := 391337, hp := Block33024.hp391337, r := 217945, t := 114719, hrt := by decide, hc1 := Block33024.hc1391337, hpExp := Block33024.hpExp391337, ht := by decide },
  { original := ⟨33106, by norm_num⟩, p := 391351, hp := Block33024.hp391351, r := 208953, t := 299656, hrt := by decide, hc1 := Block33024.hc1391351, hpExp := Block33024.hpExp391351, ht := by decide },
  { original := ⟨33107, by norm_num⟩, p := 391351, hp := Block33024.hp391351, r := 293548, t := 218613, hrt := by decide, hc1 := Block33024.hc1391351, hpExp := Block33024.hpExp391351, ht := by decide },
  { original := ⟨33108, by norm_num⟩, p := 391351, hp := Block33024.hp391351, r := 301040, t := 264433, hrt := by decide, hc1 := Block33024.hc1391351, hpExp := Block33024.hpExp391351, ht := by decide },
  { original := ⟨33109, by norm_num⟩, p := 391367, hp := Block33024.hp391367, r := 175301, t := 304153, hrt := by decide, hc1 := Block33024.hc1391367, hpExp := Block33024.hpExp391367, ht := by decide },
  { original := ⟨33110, by norm_num⟩, p := 391373, hp := Block33024.hp391373, r := 103269, t := 212522, hrt := by decide, hc1 := Block33024.hc1391373, hpExp := Block33024.hpExp391373, ht := by decide },
  { original := ⟨33111, by norm_num⟩, p := 391373, hp := Block33024.hp391373, r := 151563, t := 258140, hrt := by decide, hc1 := Block33024.hc1391373, hpExp := Block33024.hpExp391373, ht := by decide },
  { original := ⟨33112, by norm_num⟩, p := 391373, hp := Block33024.hp391373, r := 390691, t := 312084, hrt := by decide, hc1 := Block33024.hc1391373, hpExp := Block33024.hpExp391373, ht := by decide },
  { original := ⟨33113, by norm_num⟩, p := 391393, hp := Block33024.hp391393, r := 32772, t := 144492, hrt := by decide, hc1 := Block33024.hc1391393, hpExp := Block33024.hpExp391393, ht := by decide },
  { original := ⟨33114, by norm_num⟩, p := 391397, hp := Block33024.hp391397, r := 274523, t := 63737, hrt := by decide, hc1 := Block33024.hc1391397, hpExp := Block33024.hpExp391397, ht := by decide },
  { original := ⟨33115, by norm_num⟩, p := 391403, hp := Block33024.hp391403, r := 5032, t := 62853, hrt := by decide, hc1 := Block33024.hc1391403, hpExp := Block33024.hpExp391403, ht := by decide },
  { original := ⟨33116, by norm_num⟩, p := 391441, hp := Block33024.hp391441, r := 79129, t := 281388, hrt := by decide, hc1 := Block33024.hc1391441, hpExp := Block33024.hpExp391441, ht := by decide },
  { original := ⟨33117, by norm_num⟩, p := 391453, hp := Block33024.hp391453, r := 333161, t := 366555, hrt := by decide, hc1 := Block33024.hc1391453, hpExp := Block33024.hpExp391453, ht := by decide },
  { original := ⟨33118, by norm_num⟩, p := 391487, hp := Block33024.hp391487, r := 202866, t := 235473, hrt := by decide, hc1 := Block33024.hc1391487, hpExp := Block33024.hpExp391487, ht := by decide },
  { original := ⟨33119, by norm_num⟩, p := 391487, hp := Block33024.hp391487, r := 260446, t := 383792, hrt := by decide, hc1 := Block33024.hc1391487, hpExp := Block33024.hpExp391487, ht := by decide },
  { original := ⟨33120, by norm_num⟩, p := 391487, hp := Block33024.hp391487, r := 385722, t := 163709, hrt := by decide, hc1 := Block33024.hc1391487, hpExp := Block33024.hpExp391487, ht := by decide },
  { original := ⟨33121, by norm_num⟩, p := 391537, hp := Block33024.hp391537, r := 326360, t := 55423, hrt := by decide, hc1 := Block33024.hc1391537, hpExp := Block33024.hpExp391537, ht := by decide },
  { original := ⟨33122, by norm_num⟩, p := 391553, hp := Block33024.hp391553, r := 63015, t := 309956, hrt := by decide, hc1 := Block33024.hc1391553, hpExp := Block33024.hpExp391553, ht := by decide },
  { original := ⟨33123, by norm_num⟩, p := 391631, hp := Block33024.hp391631, r := 308699, t := 23460, hrt := by decide, hc1 := Block33024.hc1391631, hpExp := Block33024.hpExp391631, ht := by decide },
  { original := ⟨33124, by norm_num⟩, p := 391639, hp := Block33024.hp391639, r := 197309, t := 55642, hrt := by decide, hc1 := Block33024.hc1391639, hpExp := Block33024.hpExp391639, ht := by decide },
  { original := ⟨33125, by norm_num⟩, p := 391661, hp := Block33024.hp391661, r := 372568, t := 146671, hrt := by decide, hc1 := Block33024.hc1391661, hpExp := Block33024.hpExp391661, ht := by decide },
  { original := ⟨33126, by norm_num⟩, p := 391679, hp := Block33024.hp391679, r := 44385, t := 320784, hrt := by decide, hc1 := Block33024.hc1391679, hpExp := Block33024.hpExp391679, ht := by decide },
  { original := ⟨33127, by norm_num⟩, p := 391691, hp := Block33024.hp391691, r := 99411, t := 83773, hrt := by decide, hc1 := Block33024.hc1391691, hpExp := Block33024.hpExp391691, ht := by decide },
  { original := ⟨33128, by norm_num⟩, p := 391691, hp := Block33024.hp391691, r := 133440, t := 389616, hrt := by decide, hc1 := Block33024.hc1391691, hpExp := Block33024.hpExp391691, ht := by decide },
  { original := ⟨33129, by norm_num⟩, p := 391691, hp := Block33024.hp391691, r := 209090, t := 309993, hrt := by decide, hc1 := Block33024.hc1391691, hpExp := Block33024.hpExp391691, ht := by decide },
  { original := ⟨33130, by norm_num⟩, p := 391711, hp := Block33024.hp391711, r := 282848, t := 158836, hrt := by decide, hc1 := Block33024.hc1391711, hpExp := Block33024.hpExp391711, ht := by decide },
  { original := ⟨33131, by norm_num⟩, p := 391751, hp := Block33024.hp391751, r := 310066, t := 139472, hrt := by decide, hc1 := Block33024.hc1391751, hpExp := Block33024.hpExp391751, ht := by decide },
  { original := ⟨33132, by norm_num⟩, p := 391753, hp := Block33024.hp391753, r := 5673, t := 59035, hrt := by decide, hc1 := Block33024.hc1391753, hpExp := Block33024.hpExp391753, ht := by decide },
  { original := ⟨33133, by norm_num⟩, p := 391753, hp := Block33024.hp391753, r := 93357, t := 341945, hrt := by decide, hc1 := Block33024.hc1391753, hpExp := Block33024.hpExp391753, ht := by decide },
  { original := ⟨33134, by norm_num⟩, p := 391753, hp := Block33024.hp391753, r := 201068, t := 382526, hrt := by decide, hc1 := Block33024.hc1391753, hpExp := Block33024.hpExp391753, ht := by decide },
  { original := ⟨33135, by norm_num⟩, p := 391757, hp := Block33024.hp391757, r := 171521, t := 4352, hrt := by decide, hc1 := Block33024.hc1391757, hpExp := Block33024.hpExp391757, ht := by decide },
  { original := ⟨33136, by norm_num⟩, p := 391801, hp := Block33024.hp391801, r := 378665, t := 171824, hrt := by decide, hc1 := Block33024.hc1391801, hpExp := Block33024.hpExp391801, ht := by decide },
  { original := ⟨33137, by norm_num⟩, p := 391817, hp := Block33024.hp391817, r := 39064, t := 274775, hrt := by decide, hc1 := Block33024.hc1391817, hpExp := Block33024.hpExp391817, ht := by decide },
  { original := ⟨33138, by norm_num⟩, p := 391847, hp := Block33024.hp391847, r := 358778, t := 232963, hrt := by decide, hc1 := Block33024.hc1391847, hpExp := Block33024.hpExp391847, ht := by decide },
  { original := ⟨33139, by norm_num⟩, p := 391861, hp := Block33024.hp391861, r := 167195, t := 188138, hrt := by decide, hc1 := Block33024.hc1391861, hpExp := Block33024.hpExp391861, ht := by decide },
  { original := ⟨33140, by norm_num⟩, p := 391861, hp := Block33024.hp391861, r := 200008, t := 158610, hrt := by decide, hc1 := Block33024.hc1391861, hpExp := Block33024.hpExp391861, ht := by decide },
  { original := ⟨33141, by norm_num⟩, p := 391861, hp := Block33024.hp391861, r := 268576, t := 45113, hrt := by decide, hc1 := Block33024.hc1391861, hpExp := Block33024.hpExp391861, ht := by decide },
  { original := ⟨33142, by norm_num⟩, p := 391873, hp := Block33024.hp391873, r := 169486, t := 5711, hrt := by decide, hc1 := Block33024.hc1391873, hpExp := Block33024.hpExp391873, ht := by decide },
  { original := ⟨33143, by norm_num⟩, p := 391879, hp := Block33024.hp391879, r := 299176, t := 127904, hrt := by decide, hc1 := Block33024.hc1391879, hpExp := Block33024.hpExp391879, ht := by decide },
  { original := ⟨33144, by norm_num⟩, p := 391889, hp := Block33024.hp391889, r := 267659, t := 17134, hrt := by decide, hc1 := Block33024.hc1391889, hpExp := Block33024.hpExp391889, ht := by decide },
  { original := ⟨33145, by norm_num⟩, p := 391891, hp := Block33024.hp391891, r := 188745, t := 322788, hrt := by decide, hc1 := Block33024.hc1391891, hpExp := Block33024.hpExp391891, ht := by decide },
  { original := ⟨33146, by norm_num⟩, p := 391903, hp := Block33024.hp391903, r := 6156, t := 179392, hrt := by decide, hc1 := Block33024.hc1391903, hpExp := Block33024.hpExp391903, ht := by decide },
  { original := ⟨33147, by norm_num⟩, p := 391903, hp := Block33024.hp391903, r := 92135, t := 107521, hrt := by decide, hc1 := Block33024.hc1391903, hpExp := Block33024.hpExp391903, ht := by decide },
  { original := ⟨33148, by norm_num⟩, p := 391903, hp := Block33024.hp391903, r := 129445, t := 104990, hrt := by decide, hc1 := Block33024.hc1391903, hpExp := Block33024.hpExp391903, ht := by decide },
  { original := ⟨33149, by norm_num⟩, p := 391921, hp := Block33024.hp391921, r := 107489, t := 111341, hrt := by decide, hc1 := Block33024.hc1391921, hpExp := Block33024.hpExp391921, ht := by decide },
  { original := ⟨33150, by norm_num⟩, p := 391939, hp := Block33024.hp391939, r := 54871, t := 275626, hrt := by decide, hc1 := Block33024.hc1391939, hpExp := Block33024.hpExp391939, ht := by decide },
  { original := ⟨33151, by norm_num⟩, p := 391967, hp := Block33024.hp391967, r := 236368, t := 385265, hrt := by decide, hc1 := Block33024.hc1391967, hpExp := Block33024.hpExp391967, ht := by decide },
  { original := ⟨33152, by norm_num⟩, p := 392011, hp := Block33024.hp392011, r := 386889, t := 64146, hrt := by decide, hc1 := Block33024.hc1392011, hpExp := Block33024.hpExp392011, ht := by decide },
  { original := ⟨33153, by norm_num⟩, p := 392053, hp := Block33024.hp392053, r := 88839, t := 313474, hrt := by decide, hc1 := Block33024.hc1392053, hpExp := Block33024.hpExp392053, ht := by decide },
  { original := ⟨33154, by norm_num⟩, p := 392053, hp := Block33024.hp392053, r := 267611, t := 26976, hrt := by decide, hc1 := Block33024.hc1392053, hpExp := Block33024.hpExp392053, ht := by decide },
  { original := ⟨33155, by norm_num⟩, p := 392053, hp := Block33024.hp392053, r := 360008, t := 51603, hrt := by decide, hc1 := Block33024.hc1392053, hpExp := Block33024.hpExp392053, ht := by decide },
  { original := ⟨33156, by norm_num⟩, p := 392069, hp := Block33024.hp392069, r := 92584, t := 183034, hrt := by decide, hc1 := Block33024.hc1392069, hpExp := Block33024.hpExp392069, ht := by decide },
  { original := ⟨33157, by norm_num⟩, p := 392087, hp := Block33024.hp392087, r := 168304, t := 354233, hrt := by decide, hc1 := Block33024.hc1392087, hpExp := Block33024.hpExp392087, ht := by decide },
  { original := ⟨33158, by norm_num⟩, p := 392087, hp := Block33024.hp392087, r := 195312, t := 101180, hrt := by decide, hc1 := Block33024.hc1392087, hpExp := Block33024.hpExp392087, ht := by decide },
  { original := ⟨33159, by norm_num⟩, p := 392087, hp := Block33024.hp392087, r := 252713, t := 328761, hrt := by decide, hc1 := Block33024.hc1392087, hpExp := Block33024.hpExp392087, ht := by decide },
  { original := ⟨33160, by norm_num⟩, p := 392099, hp := Block33024.hp392099, r := 284583, t := 224009, hrt := by decide, hc1 := Block33024.hc1392099, hpExp := Block33024.hpExp392099, ht := by decide },
  { original := ⟨33161, by norm_num⟩, p := 392111, hp := Block33024.hp392111, r := 55306, t := 63568, hrt := by decide, hc1 := Block33024.hc1392111, hpExp := Block33024.hpExp392111, ht := by decide },
  { original := ⟨33162, by norm_num⟩, p := 392111, hp := Block33024.hp392111, r := 67844, t := 174873, hrt := by decide, hc1 := Block33024.hc1392111, hpExp := Block33024.hpExp392111, ht := by decide },
  { original := ⟨33163, by norm_num⟩, p := 392111, hp := Block33024.hp392111, r := 101209, t := 153670, hrt := by decide, hc1 := Block33024.hc1392111, hpExp := Block33024.hpExp392111, ht := by decide },
  { original := ⟨33164, by norm_num⟩, p := 392143, hp := Block33024.hp392143, r := 298782, t := 216417, hrt := by decide, hc1 := Block33024.hc1392143, hpExp := Block33024.hpExp392143, ht := by decide },
  { original := ⟨33165, by norm_num⟩, p := 392177, hp := Block33024.hp392177, r := 160360, t := 246078, hrt := by decide, hc1 := Block33024.hc1392177, hpExp := Block33024.hpExp392177, ht := by decide },
  { original := ⟨33166, by norm_num⟩, p := 392209, hp := Block33024.hp392209, r := 2101, t := 224484, hrt := by decide, hc1 := Block33024.hc1392209, hpExp := Block33024.hpExp392209, ht := by decide },
  { original := ⟨33167, by norm_num⟩, p := 392213, hp := Block33024.hp392213, r := 121438, t := 385150, hrt := by decide, hc1 := Block33024.hc1392213, hpExp := Block33024.hpExp392213, ht := by decide },
  { original := ⟨33168, by norm_num⟩, p := 392213, hp := Block33024.hp392213, r := 295120, t := 320004, hrt := by decide, hc1 := Block33024.hc1392213, hpExp := Block33024.hpExp392213, ht := by decide },
  { original := ⟨33169, by norm_num⟩, p := 392213, hp := Block33024.hp392213, r := 318614, t := 79272, hrt := by decide, hc1 := Block33024.hc1392213, hpExp := Block33024.hpExp392213, ht := by decide },
  { original := ⟨33170, by norm_num⟩, p := 392221, hp := Block33024.hp392221, r := 368425, t := 200468, hrt := by decide, hc1 := Block33024.hc1392221, hpExp := Block33024.hpExp392221, ht := by decide },
  { original := ⟨33171, by norm_num⟩, p := 392251, hp := Block33024.hp392251, r := 258207, t := 152476, hrt := by decide, hc1 := Block33024.hc1392251, hpExp := Block33024.hpExp392251, ht := by decide },
  { original := ⟨33172, by norm_num⟩, p := 392261, hp := Block33024.hp392261, r := 241333, t := 55380, hrt := by decide, hc1 := Block33024.hc1392261, hpExp := Block33024.hpExp392261, ht := by decide },
  { original := ⟨33173, by norm_num⟩, p := 392263, hp := Block33024.hp392263, r := 272584, t := 219635, hrt := by decide, hc1 := Block33024.hc1392263, hpExp := Block33024.hpExp392263, ht := by decide },
  { original := ⟨33174, by norm_num⟩, p := 392281, hp := Block33024.hp392281, r := 365885, t := 319746, hrt := by decide, hc1 := Block33024.hc1392281, hpExp := Block33024.hpExp392281, ht := by decide },
  { original := ⟨33175, by norm_num⟩, p := 392297, hp := Block33024.hp392297, r := 192324, t := 171888, hrt := by decide, hc1 := Block33024.hc1392297, hpExp := Block33024.hpExp392297, ht := by decide },
  { original := ⟨33176, by norm_num⟩, p := 392299, hp := Block33024.hp392299, r := 32338, t := 122852, hrt := by decide, hc1 := Block33024.hc1392299, hpExp := Block33024.hpExp392299, ht := by decide },
  { original := ⟨33177, by norm_num⟩, p := 392299, hp := Block33024.hp392299, r := 99971, t := 357924, hrt := by decide, hc1 := Block33024.hc1392299, hpExp := Block33024.hpExp392299, ht := by decide },
  { original := ⟨33178, by norm_num⟩, p := 392299, hp := Block33024.hp392299, r := 137331, t := 303822, hrt := by decide, hc1 := Block33024.hc1392299, hpExp := Block33024.hpExp392299, ht := by decide },
  { original := ⟨33179, by norm_num⟩, p := 392333, hp := Block33024.hp392333, r := 4067, t := 74960, hrt := by decide, hc1 := Block33024.hc1392333, hpExp := Block33024.hpExp392333, ht := by decide },
  { original := ⟨33180, by norm_num⟩, p := 392333, hp := Block33024.hp392333, r := 152842, t := 378203, hrt := by decide, hc1 := Block33024.hc1392333, hpExp := Block33024.hpExp392333, ht := by decide },
  { original := ⟨33181, by norm_num⟩, p := 392333, hp := Block33024.hp392333, r := 296929, t := 331503, hrt := by decide, hc1 := Block33024.hc1392333, hpExp := Block33024.hpExp392333, ht := by decide },
  { original := ⟨33182, by norm_num⟩, p := 392339, hp := Block33024.hp392339, r := 28229, t := 160982, hrt := by decide, hc1 := Block33024.hc1392339, hpExp := Block33024.hpExp392339, ht := by decide },
  { original := ⟨33183, by norm_num⟩, p := 392351, hp := Block33024.hp392351, r := 300614, t := 281152, hrt := by decide, hc1 := Block33024.hc1392351, hpExp := Block33024.hpExp392351, ht := by decide },
  { original := ⟨33184, by norm_num⟩, p := 392363, hp := Block33024.hp392363, r := 211178, t := 149435, hrt := by decide, hc1 := Block33024.hc1392363, hpExp := Block33024.hpExp392363, ht := by decide },
  { original := ⟨33185, by norm_num⟩, p := 392383, hp := Block33024.hp392383, r := 378429, t := 103443, hrt := by decide, hc1 := Block33024.hc1392383, hpExp := Block33024.hpExp392383, ht := by decide },
  { original := ⟨33186, by norm_num⟩, p := 392437, hp := Block33024.hp392437, r := 130544, t := 56363, hrt := by decide, hc1 := Block33024.hc1392437, hpExp := Block33024.hpExp392437, ht := by decide },
  { original := ⟨33187, by norm_num⟩, p := 392477, hp := Block33024.hp392477, r := 259328, t := 172277, hrt := by decide, hc1 := Block33024.hc1392477, hpExp := Block33024.hpExp392477, ht := by decide },
  { original := ⟨33188, by norm_num⟩, p := 392503, hp := Block33024.hp392503, r := 333887, t := 380954, hrt := by decide, hc1 := Block33024.hc1392503, hpExp := Block33024.hpExp392503, ht := by decide },
  { original := ⟨33189, by norm_num⟩, p := 392519, hp := Block33024.hp392519, r := 281824, t := 228702, hrt := by decide, hc1 := Block33024.hc1392519, hpExp := Block33024.hpExp392519, ht := by decide },
  { original := ⟨33190, by norm_num⟩, p := 392531, hp := Block33024.hp392531, r := 260643, t := 74710, hrt := by decide, hc1 := Block33024.hc1392531, hpExp := Block33024.hpExp392531, ht := by decide },
  { original := ⟨33191, by norm_num⟩, p := 392543, hp := Block33024.hp392543, r := 326118, t := 196859, hrt := by decide, hc1 := Block33024.hc1392543, hpExp := Block33024.hpExp392543, ht := by decide },
  { original := ⟨33192, by norm_num⟩, p := 392543, hp := Block33024.hp392543, r := 354806, t := 324505, hrt := by decide, hc1 := Block33024.hc1392543, hpExp := Block33024.hpExp392543, ht := by decide },
  { original := ⟨33193, by norm_num⟩, p := 392543, hp := Block33024.hp392543, r := 356952, t := 263722, hrt := by decide, hc1 := Block33024.hc1392543, hpExp := Block33024.hpExp392543, ht := by decide },
  { original := ⟨33194, by norm_num⟩, p := 392549, hp := Block33024.hp392549, r := 391999, t := 134341, hrt := by decide, hc1 := Block33024.hc1392549, hpExp := Block33024.hpExp392549, ht := by decide },
  { original := ⟨33195, by norm_num⟩, p := 392593, hp := Block33024.hp392593, r := 74792, t := 320743, hrt := by decide, hc1 := Block33024.hc1392593, hpExp := Block33024.hpExp392593, ht := by decide },
  { original := ⟨33196, by norm_num⟩, p := 392593, hp := Block33024.hp392593, r := 158451, t := 158376, hrt := by decide, hc1 := Block33024.hc1392593, hpExp := Block33024.hpExp392593, ht := by decide },
  { original := ⟨33197, by norm_num⟩, p := 392593, hp := Block33024.hp392593, r := 372066, t := 306067, hrt := by decide, hc1 := Block33024.hc1392593, hpExp := Block33024.hpExp392593, ht := by decide },
  { original := ⟨33198, by norm_num⟩, p := 392611, hp := Block33024.hp392611, r := 143412, t := 121624, hrt := by decide, hc1 := Block33024.hc1392611, hpExp := Block33024.hpExp392611, ht := by decide },
  { original := ⟨33199, by norm_num⟩, p := 392611, hp := Block33024.hp392611, r := 273801, t := 226218, hrt := by decide, hc1 := Block33024.hc1392611, hpExp := Block33024.hpExp392611, ht := by decide },
  { original := ⟨33200, by norm_num⟩, p := 392611, hp := Block33024.hp392611, r := 366248, t := 44769, hrt := by decide, hc1 := Block33024.hc1392611, hpExp := Block33024.hpExp392611, ht := by decide },
  { original := ⟨33201, by norm_num⟩, p := 392629, hp := Block33024.hp392629, r := 72354, t := 321782, hrt := by decide, hc1 := Block33024.hc1392629, hpExp := Block33024.hpExp392629, ht := by decide },
  { original := ⟨33202, by norm_num⟩, p := 392647, hp := Block33024.hp392647, r := 68806, t := 210475, hrt := by decide, hc1 := Block33024.hc1392647, hpExp := Block33024.hpExp392647, ht := by decide },
  { original := ⟨33203, by norm_num⟩, p := 392647, hp := Block33024.hp392647, r := 103715, t := 301692, hrt := by decide, hc1 := Block33024.hc1392647, hpExp := Block33024.hpExp392647, ht := by decide },
  { original := ⟨33204, by norm_num⟩, p := 392647, hp := Block33024.hp392647, r := 176459, t := 273127, hrt := by decide, hc1 := Block33024.hc1392647, hpExp := Block33024.hpExp392647, ht := by decide },
  { original := ⟨33205, by norm_num⟩, p := 392699, hp := Block33024.hp392699, r := 138239, t := 282121, hrt := by decide, hc1 := Block33024.hc1392699, hpExp := Block33024.hpExp392699, ht := by decide },
  { original := ⟨33206, by norm_num⟩, p := 392699, hp := Block33024.hp392699, r := 371991, t := 152675, hrt := by decide, hc1 := Block33024.hc1392699, hpExp := Block33024.hpExp392699, ht := by decide },
  { original := ⟨33207, by norm_num⟩, p := 392699, hp := Block33024.hp392699, r := 391531, t := 350602, hrt := by decide, hc1 := Block33024.hc1392699, hpExp := Block33024.hpExp392699, ht := by decide },
  { original := ⟨33208, by norm_num⟩, p := 392737, hp := Block33024.hp392737, r := 363844, t := 119810, hrt := by decide, hc1 := Block33024.hc1392737, hpExp := Block33024.hpExp392737, ht := by decide },
  { original := ⟨33209, by norm_num⟩, p := 392741, hp := Block33024.hp392741, r := 82374, t := 53058, hrt := by decide, hc1 := Block33024.hc1392741, hpExp := Block33024.hpExp392741, ht := by decide },
  { original := ⟨33210, by norm_num⟩, p := 392741, hp := Block33024.hp392741, r := 179592, t := 265141, hrt := by decide, hc1 := Block33024.hc1392741, hpExp := Block33024.hpExp392741, ht := by decide },
  { original := ⟨33211, by norm_num⟩, p := 392741, hp := Block33024.hp392741, r := 358226, t := 74542, hrt := by decide, hc1 := Block33024.hc1392741, hpExp := Block33024.hpExp392741, ht := by decide },
  { original := ⟨33212, by norm_num⟩, p := 392761, hp := Block33024.hp392761, r := 29606, t := 197622, hrt := by decide, hc1 := Block33024.hc1392761, hpExp := Block33024.hpExp392761, ht := by decide },
  { original := ⟨33213, by norm_num⟩, p := 392761, hp := Block33024.hp392761, r := 145927, t := 296702, hrt := by decide, hc1 := Block33024.hc1392761, hpExp := Block33024.hpExp392761, ht := by decide },
  { original := ⟨33214, by norm_num⟩, p := 392761, hp := Block33024.hp392761, r := 297965, t := 291198, hrt := by decide, hc1 := Block33024.hc1392761, hpExp := Block33024.hpExp392761, ht := by decide },
  { original := ⟨33215, by norm_num⟩, p := 392767, hp := Block33024.hp392767, r := 268433, t := 234107, hrt := by decide, hc1 := Block33024.hc1392767, hpExp := Block33024.hpExp392767, ht := by decide },
  { original := ⟨33216, by norm_num⟩, p := 392827, hp := Block33024.hp392827, r := 180853, t := 69855, hrt := by decide, hc1 := Block33024.hc1392827, hpExp := Block33024.hpExp392827, ht := by decide },
  { original := ⟨33217, by norm_num⟩, p := 392831, hp := Block33024.hp392831, r := 25640, t := 356603, hrt := by decide, hc1 := Block33024.hc1392831, hpExp := Block33024.hpExp392831, ht := by decide },
  { original := ⟨33218, by norm_num⟩, p := 392831, hp := Block33024.hp392831, r := 341520, t := 15267, hrt := by decide, hc1 := Block33024.hc1392831, hpExp := Block33024.hpExp392831, ht := by decide },
  { original := ⟨33219, by norm_num⟩, p := 392831, hp := Block33024.hp392831, r := 387662, t := 20961, hrt := by decide, hc1 := Block33024.hc1392831, hpExp := Block33024.hpExp392831, ht := by decide },
  { original := ⟨33220, by norm_num⟩, p := 392849, hp := Block33024.hp392849, r := 74755, t := 43761, hrt := by decide, hc1 := Block33024.hc1392849, hpExp := Block33024.hpExp392849, ht := by decide },
  { original := ⟨33221, by norm_num⟩, p := 392857, hp := Block33024.hp392857, r := 129826, t := 235041, hrt := by decide, hc1 := Block33024.hc1392857, hpExp := Block33024.hpExp392857, ht := by decide },
  { original := ⟨33222, by norm_num⟩, p := 392857, hp := Block33024.hp392857, r := 259597, t := 123350, hrt := by decide, hc1 := Block33024.hc1392857, hpExp := Block33024.hpExp392857, ht := by decide },
  { original := ⟨33223, by norm_num⟩, p := 392857, hp := Block33024.hp392857, r := 317045, t := 34466, hrt := by decide, hc1 := Block33024.hc1392857, hpExp := Block33024.hpExp392857, ht := by decide },
  { original := ⟨33224, by norm_num⟩, p := 392879, hp := Block33024.hp392879, r := 313439, t := 345894, hrt := by decide, hc1 := Block33024.hc1392879, hpExp := Block33024.hpExp392879, ht := by decide },
  { original := ⟨33225, by norm_num⟩, p := 392893, hp := Block33024.hp392893, r := 262889, t := 27168, hrt := by decide, hc1 := Block33024.hc1392893, hpExp := Block33024.hpExp392893, ht := by decide },
  { original := ⟨33226, by norm_num⟩, p := 392923, hp := Block33024.hp392923, r := 41154, t := 44832, hrt := by decide, hc1 := Block33024.hc1392923, hpExp := Block33024.hpExp392923, ht := by decide },
  { original := ⟨33227, by norm_num⟩, p := 392923, hp := Block33024.hp392923, r := 60428, t := 225043, hrt := by decide, hc1 := Block33024.hc1392923, hpExp := Block33024.hpExp392923, ht := by decide },
  { original := ⟨33228, by norm_num⟩, p := 392923, hp := Block33024.hp392923, r := 205458, t := 123048, hrt := by decide, hc1 := Block33024.hc1392923, hpExp := Block33024.hpExp392923, ht := by decide },
  { original := ⟨33229, by norm_num⟩, p := 392927, hp := Block33024.hp392927, r := 42204, t := 302312, hrt := by decide, hc1 := Block33024.hc1392927, hpExp := Block33024.hpExp392927, ht := by decide },
  { original := ⟨33230, by norm_num⟩, p := 392929, hp := Block33024.hp392929, r := 180784, t := 328944, hrt := by decide, hc1 := Block33024.hc1392929, hpExp := Block33024.hpExp392929, ht := by decide },
  { original := ⟨33231, by norm_num⟩, p := 392963, hp := Block33024.hp392963, r := 59645, t := 312562, hrt := by decide, hc1 := Block33024.hc1392963, hpExp := Block33024.hpExp392963, ht := by decide },
  { original := ⟨33232, by norm_num⟩, p := 392969, hp := Block33024.hp392969, r := 275538, t := 107172, hrt := by decide, hc1 := Block33024.hc1392969, hpExp := Block33024.hpExp392969, ht := by decide },
  { original := ⟨33233, by norm_num⟩, p := 393007, hp := Block33024.hp393007, r := 13330, t := 17915, hrt := by decide, hc1 := Block33024.hc1393007, hpExp := Block33024.hpExp393007, ht := by decide },
  { original := ⟨33234, by norm_num⟩, p := 393007, hp := Block33024.hp393007, r := 144666, t := 44257, hrt := by decide, hc1 := Block33024.hc1393007, hpExp := Block33024.hpExp393007, ht := by decide },
  { original := ⟨33235, by norm_num⟩, p := 393007, hp := Block33024.hp393007, r := 231785, t := 330835, hrt := by decide, hc1 := Block33024.hc1393007, hpExp := Block33024.hpExp393007, ht := by decide },
  { original := ⟨33236, by norm_num⟩, p := 393017, hp := Block33024.hp393017, r := 16143, t := 71804, hrt := by decide, hc1 := Block33024.hc1393017, hpExp := Block33024.hpExp393017, ht := by decide },
  { original := ⟨33237, by norm_num⟩, p := 393073, hp := Block33024.hp393073, r := 120416, t := 269044, hrt := by decide, hc1 := Block33024.hc1393073, hpExp := Block33024.hpExp393073, ht := by decide },
  { original := ⟨33238, by norm_num⟩, p := 393073, hp := Block33024.hp393073, r := 259557, t := 137701, hrt := by decide, hc1 := Block33024.hc1393073, hpExp := Block33024.hpExp393073, ht := by decide },
  { original := ⟨33239, by norm_num⟩, p := 393073, hp := Block33024.hp393073, r := 349693, t := 379401, hrt := by decide, hc1 := Block33024.hc1393073, hpExp := Block33024.hpExp393073, ht := by decide },
  { original := ⟨33240, by norm_num⟩, p := 393077, hp := Block33024.hp393077, r := 293219, t := 25055, hrt := by decide, hc1 := Block33024.hc1393077, hpExp := Block33024.hpExp393077, ht := by decide },
  { original := ⟨33241, by norm_num⟩, p := 393077, hp := Block33024.hp393077, r := 383780, t := 365869, hrt := by decide, hc1 := Block33024.hc1393077, hpExp := Block33024.hpExp393077, ht := by decide },
  { original := ⟨33242, by norm_num⟩, p := 393077, hp := Block33024.hp393077, r := 389154, t := 2153, hrt := by decide, hc1 := Block33024.hc1393077, hpExp := Block33024.hpExp393077, ht := by decide },
  { original := ⟨33243, by norm_num⟩, p := 393083, hp := Block33024.hp393083, r := 18947, t := 86316, hrt := by decide, hc1 := Block33024.hc1393083, hpExp := Block33024.hpExp393083, ht := by decide },
  { original := ⟨33244, by norm_num⟩, p := 393083, hp := Block33024.hp393083, r := 229087, t := 91796, hrt := by decide, hc1 := Block33024.hc1393083, hpExp := Block33024.hpExp393083, ht := by decide },
  { original := ⟨33245, by norm_num⟩, p := 393083, hp := Block33024.hp393083, r := 377474, t := 214971, hrt := by decide, hc1 := Block33024.hc1393083, hpExp := Block33024.hpExp393083, ht := by decide },
  { original := ⟨33246, by norm_num⟩, p := 393097, hp := Block33024.hp393097, r := 276923, t := 272843, hrt := by decide, hc1 := Block33024.hc1393097, hpExp := Block33024.hpExp393097, ht := by decide },
  { original := ⟨33247, by norm_num⟩, p := 393103, hp := Block33024.hp393103, r := 283645, t := 163222, hrt := by decide, hc1 := Block33024.hc1393103, hpExp := Block33024.hpExp393103, ht := by decide },
  { original := ⟨33248, by norm_num⟩, p := 393137, hp := Block33024.hp393137, r := 235136, t := 139074, hrt := by decide, hc1 := Block33024.hc1393137, hpExp := Block33024.hpExp393137, ht := by decide },
  { original := ⟨33249, by norm_num⟩, p := 393157, hp := Block33024.hp393157, r := 3979, t := 241397, hrt := by decide, hc1 := Block33024.hc1393157, hpExp := Block33024.hpExp393157, ht := by decide },
  { original := ⟨33250, by norm_num⟩, p := 393161, hp := Block33024.hp393161, r := 97718, t := 326608, hrt := by decide, hc1 := Block33024.hc1393161, hpExp := Block33024.hpExp393161, ht := by decide },
  { original := ⟨33251, by norm_num⟩, p := 393181, hp := Block33024.hp393181, r := 306357, t := 218092, hrt := by decide, hc1 := Block33024.hc1393181, hpExp := Block33024.hpExp393181, ht := by decide },
  { original := ⟨33252, by norm_num⟩, p := 393191, hp := Block33024.hp393191, r := 101294, t := 143949, hrt := by decide, hc1 := Block33024.hc1393191, hpExp := Block33024.hpExp393191, ht := by decide },
  { original := ⟨33253, by norm_num⟩, p := 393191, hp := Block33024.hp393191, r := 119342, t := 258382, hrt := by decide, hc1 := Block33024.hc1393191, hpExp := Block33024.hpExp393191, ht := by decide },
  { original := ⟨33254, by norm_num⟩, p := 393191, hp := Block33024.hp393191, r := 165767, t := 384051, hrt := by decide, hc1 := Block33024.hc1393191, hpExp := Block33024.hpExp393191, ht := by decide },
  { original := ⟨33255, by norm_num⟩, p := 393203, hp := Block33024.hp393203, r := 258743, t := 339423, hrt := by decide, hc1 := Block33024.hc1393203, hpExp := Block33024.hpExp393203, ht := by decide },
  { original := ⟨33256, by norm_num⟩, p := 393203, hp := Block33024.hp393203, r := 289782, t := 107611, hrt := by decide, hc1 := Block33024.hc1393203, hpExp := Block33024.hpExp393203, ht := by decide },
  { original := ⟨33257, by norm_num⟩, p := 393203, hp := Block33024.hp393203, r := 374698, t := 339372, hrt := by decide, hc1 := Block33024.hc1393203, hpExp := Block33024.hpExp393203, ht := by decide },
  { original := ⟨33258, by norm_num⟩, p := 393209, hp := Block33024.hp393209, r := 25047, t := 216453, hrt := by decide, hc1 := Block33024.hc1393209, hpExp := Block33024.hpExp393209, ht := by decide },
  { original := ⟨33259, by norm_num⟩, p := 393209, hp := Block33024.hp393209, r := 122865, t := 164777, hrt := by decide, hc1 := Block33024.hc1393209, hpExp := Block33024.hpExp393209, ht := by decide },
  { original := ⟨33260, by norm_num⟩, p := 393209, hp := Block33024.hp393209, r := 250267, t := 11979, hrt := by decide, hc1 := Block33024.hc1393209, hpExp := Block33024.hpExp393209, ht := by decide },
  { original := ⟨33261, by norm_num⟩, p := 393241, hp := Block33024.hp393241, r := 92123, t := 83603, hrt := by decide, hc1 := Block33024.hc1393241, hpExp := Block33024.hpExp393241, ht := by decide },
  { original := ⟨33262, by norm_num⟩, p := 393257, hp := Block33024.hp393257, r := 175797, t := 343846, hrt := by decide, hc1 := Block33024.hc1393257, hpExp := Block33024.hpExp393257, ht := by decide },
  { original := ⟨33263, by norm_num⟩, p := 393257, hp := Block33024.hp393257, r := 198526, t := 25532, hrt := by decide, hc1 := Block33024.hc1393257, hpExp := Block33024.hpExp393257, ht := by decide },
  { original := ⟨33264, by norm_num⟩, p := 393257, hp := Block33024.hp393257, r := 226282, t := 23879, hrt := by decide, hc1 := Block33024.hc1393257, hpExp := Block33024.hpExp393257, ht := by decide },
  { original := ⟨33265, by norm_num⟩, p := 393287, hp := Block33024.hp393287, r := 233915, t := 41238, hrt := by decide, hc1 := Block33024.hc1393287, hpExp := Block33024.hpExp393287, ht := by decide },
  { original := ⟨33266, by norm_num⟩, p := 393287, hp := Block33024.hp393287, r := 256625, t := 379815, hrt := by decide, hc1 := Block33024.hc1393287, hpExp := Block33024.hpExp393287, ht := by decide },
  { original := ⟨33267, by norm_num⟩, p := 393287, hp := Block33024.hp393287, r := 381745, t := 365521, hrt := by decide, hc1 := Block33024.hc1393287, hpExp := Block33024.hpExp393287, ht := by decide },
  { original := ⟨33268, by norm_num⟩, p := 393299, hp := Block33024.hp393299, r := 50550, t := 96077, hrt := by decide, hc1 := Block33024.hc1393299, hpExp := Block33024.hpExp393299, ht := by decide },
  { original := ⟨33269, by norm_num⟩, p := 393301, hp := Block33024.hp393301, r := 312532, t := 201985, hrt := by decide, hc1 := Block33024.hc1393301, hpExp := Block33024.hpExp393301, ht := by decide },
  { original := ⟨33270, by norm_num⟩, p := 393383, hp := Block33024.hp393383, r := 140169, t := 250579, hrt := by decide, hc1 := Block33024.hc1393383, hpExp := Block33024.hpExp393383, ht := by decide },
  { original := ⟨33271, by norm_num⟩, p := 393383, hp := Block33024.hp393383, r := 222904, t := 162700, hrt := by decide, hc1 := Block33024.hc1393383, hpExp := Block33024.hpExp393383, ht := by decide },
  { original := ⟨33272, by norm_num⟩, p := 393383, hp := Block33024.hp393383, r := 232094, t := 373487, hrt := by decide, hc1 := Block33024.hc1393383, hpExp := Block33024.hpExp393383, ht := by decide },
  { original := ⟨33273, by norm_num⟩, p := 393401, hp := Block33024.hp393401, r := 352441, t := 272263, hrt := by decide, hc1 := Block33024.hc1393401, hpExp := Block33024.hpExp393401, ht := by decide },
  { original := ⟨33274, by norm_num⟩, p := 393403, hp := Block33024.hp393403, r := 344383, t := 208234, hrt := by decide, hc1 := Block33024.hc1393403, hpExp := Block33024.hpExp393403, ht := by decide },
  { original := ⟨33275, by norm_num⟩, p := 393413, hp := Block33024.hp393413, r := 144936, t := 81414, hrt := by decide, hc1 := Block33024.hc1393413, hpExp := Block33024.hpExp393413, ht := by decide },
  { original := ⟨33276, by norm_num⟩, p := 393413, hp := Block33024.hp393413, r := 216908, t := 135123, hrt := by decide, hc1 := Block33024.hc1393413, hpExp := Block33024.hpExp393413, ht := by decide },
  { original := ⟨33277, by norm_num⟩, p := 393413, hp := Block33024.hp393413, r := 244079, t := 176876, hrt := by decide, hc1 := Block33024.hc1393413, hpExp := Block33024.hpExp393413, ht := by decide },
  { original := ⟨33278, by norm_num⟩, p := 393473, hp := Block33024.hp393473, r := 344894, t := 105118, hrt := by decide, hc1 := Block33024.hc1393473, hpExp := Block33024.hpExp393473, ht := by decide },
  { original := ⟨33279, by norm_num⟩, p := 393479, hp := Block33024.hp393479, r := 379906, t := 374745, hrt := by decide, hc1 := Block33024.hc1393479, hpExp := Block33024.hpExp393479, ht := by decide },
  { original := ⟨33280, by norm_num⟩, p := 393521, hp := Block33024.hp393521, r := 97683, t := 21344, hrt := by decide, hc1 := Block33024.hc1393521, hpExp := Block33024.hpExp393521, ht := by decide },
  { original := ⟨33281, by norm_num⟩, p := 393521, hp := Block33024.hp393521, r := 116774, t := 241703, hrt := by decide, hc1 := Block33024.hc1393521, hpExp := Block33024.hpExp393521, ht := by decide },
  { original := ⟨33282, by norm_num⟩, p := 393521, hp := Block33024.hp393521, r := 362422, t := 130474, hrt := by decide, hc1 := Block33024.hc1393521, hpExp := Block33024.hpExp393521, ht := by decide },
  { original := ⟨33283, by norm_num⟩, p := 393539, hp := Block33024.hp393539, r := 57560, t := 168130, hrt := by decide, hc1 := Block33024.hc1393539, hpExp := Block33024.hpExp393539, ht := by decide },
  { original := ⟨33284, by norm_num⟩, p := 393539, hp := Block33024.hp393539, r := 129759, t := 3033, hrt := by decide, hc1 := Block33024.hc1393539, hpExp := Block33024.hpExp393539, ht := by decide },
  { original := ⟨33285, by norm_num⟩, p := 393539, hp := Block33024.hp393539, r := 363234, t := 222376, hrt := by decide, hc1 := Block33024.hc1393539, hpExp := Block33024.hpExp393539, ht := by decide },
  { original := ⟨33286, by norm_num⟩, p := 393541, hp := Block33024.hp393541, r := 58570, t := 190094, hrt := by decide, hc1 := Block33024.hc1393541, hpExp := Block33024.hpExp393541, ht := by decide },
  { original := ⟨33287, by norm_num⟩, p := 393541, hp := Block33024.hp393541, r := 116125, t := 172153, hrt := by decide, hc1 := Block33024.hc1393541, hpExp := Block33024.hpExp393541, ht := by decide },
  { original := ⟨33288, by norm_num⟩, p := 393541, hp := Block33024.hp393541, r := 304560, t := 31294, hrt := by decide, hc1 := Block33024.hc1393541, hpExp := Block33024.hpExp393541, ht := by decide },
  { original := ⟨33289, by norm_num⟩, p := 393557, hp := Block33024.hp393557, r := 214721, t := 389227, hrt := by decide, hc1 := Block33024.hc1393557, hpExp := Block33024.hpExp393557, ht := by decide },
  { original := ⟨33290, by norm_num⟩, p := 393577, hp := Block33024.hp393577, r := 293986, t := 329968, hrt := by decide, hc1 := Block33024.hc1393577, hpExp := Block33024.hpExp393577, ht := by decide },
  { original := ⟨33291, by norm_num⟩, p := 393581, hp := Block33024.hp393581, r := 298953, t := 137034, hrt := by decide, hc1 := Block33024.hc1393581, hpExp := Block33024.hpExp393581, ht := by decide },
  { original := ⟨33292, by norm_num⟩, p := 393583, hp := Block33024.hp393583, r := 264506, t := 84814, hrt := by decide, hc1 := Block33024.hc1393583, hpExp := Block33024.hpExp393583, ht := by decide },
  { original := ⟨33293, by norm_num⟩, p := 393587, hp := Block33024.hp393587, r := 31206, t := 296205, hrt := by decide, hc1 := Block33024.hc1393587, hpExp := Block33024.hpExp393587, ht := by decide },
  { original := ⟨33294, by norm_num⟩, p := 393593, hp := Block33024.hp393593, r := 251423, t := 306481, hrt := by decide, hc1 := Block33024.hc1393593, hpExp := Block33024.hpExp393593, ht := by decide },
  { original := ⟨33295, by norm_num⟩, p := 393611, hp := Block33024.hp393611, r := 83492, t := 55045, hrt := by decide, hc1 := Block33024.hc1393611, hpExp := Block33024.hpExp393611, ht := by decide },
  { original := ⟨33296, by norm_num⟩, p := 393629, hp := Block33024.hp393629, r := 91783, t := 220176, hrt := by decide, hc1 := Block33024.hc1393629, hpExp := Block33024.hpExp393629, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime33024 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert33024 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert33024_original : CertSeq 33024 cert33024 := by intro i; fin_cases i <;> rfl

theorem cert33024_rawRoot (i : Fin 256) : rawEval (cert33024 i).p (cert33024 i).r = 0 := by
  exact cert_rawRoot (cert33024 i)

@[simp] theorem prime33024_absNorm (i : Fin 256) :
    (prime33024 i).asIdeal.absNorm = (cert33024 i).p := by
  simp [prime33024]

@[simp] theorem prime33024_inertiaDeg (i : Fin 256) :
    (prime33024 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime33024]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert33024_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert33024_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime33024_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime33024_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
