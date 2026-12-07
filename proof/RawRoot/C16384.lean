import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block16384
theorem hp179779 : Nat.Prime 179779 := by norm_num
theorem hc1179779 : (K28Cubic.c1 : ZMod 179779) ≠ 0 := by decide
theorem hpExp179779 : ¬ 179779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 179779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp179801 : Nat.Prime 179801 := by norm_num
theorem hc1179801 : (K28Cubic.c1 : ZMod 179801) ≠ 0 := by decide
theorem hpExp179801 : ¬ 179801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 179801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp179813 : Nat.Prime 179813 := by norm_num
theorem hc1179813 : (K28Cubic.c1 : ZMod 179813) ≠ 0 := by decide
theorem hpExp179813 : ¬ 179813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 179813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp179819 : Nat.Prime 179819 := by norm_num
theorem hc1179819 : (K28Cubic.c1 : ZMod 179819) ≠ 0 := by decide
theorem hpExp179819 : ¬ 179819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 179819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp179821 : Nat.Prime 179821 := by norm_num
theorem hc1179821 : (K28Cubic.c1 : ZMod 179821) ≠ 0 := by decide
theorem hpExp179821 : ¬ 179821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 179821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp179827 : Nat.Prime 179827 := by norm_num
theorem hc1179827 : (K28Cubic.c1 : ZMod 179827) ≠ 0 := by decide
theorem hpExp179827 : ¬ 179827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 179827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp179833 : Nat.Prime 179833 := by norm_num
theorem hc1179833 : (K28Cubic.c1 : ZMod 179833) ≠ 0 := by decide
theorem hpExp179833 : ¬ 179833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 179833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp179849 : Nat.Prime 179849 := by norm_num
theorem hc1179849 : (K28Cubic.c1 : ZMod 179849) ≠ 0 := by decide
theorem hpExp179849 : ¬ 179849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 179849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp179897 : Nat.Prime 179897 := by norm_num
theorem hc1179897 : (K28Cubic.c1 : ZMod 179897) ≠ 0 := by decide
theorem hpExp179897 : ¬ 179897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 179897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp179903 : Nat.Prime 179903 := by norm_num
theorem hc1179903 : (K28Cubic.c1 : ZMod 179903) ≠ 0 := by decide
theorem hpExp179903 : ¬ 179903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 179903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp179909 : Nat.Prime 179909 := by norm_num
theorem hc1179909 : (K28Cubic.c1 : ZMod 179909) ≠ 0 := by decide
theorem hpExp179909 : ¬ 179909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 179909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp179923 : Nat.Prime 179923 := by norm_num
theorem hc1179923 : (K28Cubic.c1 : ZMod 179923) ≠ 0 := by decide
theorem hpExp179923 : ¬ 179923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 179923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp179947 : Nat.Prime 179947 := by norm_num
theorem hc1179947 : (K28Cubic.c1 : ZMod 179947) ≠ 0 := by decide
theorem hpExp179947 : ¬ 179947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 179947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp179951 : Nat.Prime 179951 := by norm_num
theorem hc1179951 : (K28Cubic.c1 : ZMod 179951) ≠ 0 := by decide
theorem hpExp179951 : ¬ 179951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 179951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp179953 : Nat.Prime 179953 := by norm_num
theorem hc1179953 : (K28Cubic.c1 : ZMod 179953) ≠ 0 := by decide
theorem hpExp179953 : ¬ 179953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 179953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp179957 : Nat.Prime 179957 := by norm_num
theorem hc1179957 : (K28Cubic.c1 : ZMod 179957) ≠ 0 := by decide
theorem hpExp179957 : ¬ 179957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 179957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp179969 : Nat.Prime 179969 := by norm_num
theorem hc1179969 : (K28Cubic.c1 : ZMod 179969) ≠ 0 := by decide
theorem hpExp179969 : ¬ 179969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 179969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp180001 : Nat.Prime 180001 := by norm_num
theorem hc1180001 : (K28Cubic.c1 : ZMod 180001) ≠ 0 := by decide
theorem hpExp180001 : ¬ 180001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 180001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp180023 : Nat.Prime 180023 := by norm_num
theorem hc1180023 : (K28Cubic.c1 : ZMod 180023) ≠ 0 := by decide
theorem hpExp180023 : ¬ 180023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 180023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp180073 : Nat.Prime 180073 := by norm_num
theorem hc1180073 : (K28Cubic.c1 : ZMod 180073) ≠ 0 := by decide
theorem hpExp180073 : ¬ 180073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 180073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp180137 : Nat.Prime 180137 := by norm_num
theorem hc1180137 : (K28Cubic.c1 : ZMod 180137) ≠ 0 := by decide
theorem hpExp180137 : ¬ 180137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 180137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp180161 : Nat.Prime 180161 := by norm_num
theorem hc1180161 : (K28Cubic.c1 : ZMod 180161) ≠ 0 := by decide
theorem hpExp180161 : ¬ 180161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 180161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp180179 : Nat.Prime 180179 := by norm_num
theorem hc1180179 : (K28Cubic.c1 : ZMod 180179) ≠ 0 := by decide
theorem hpExp180179 : ¬ 180179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 180179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp180211 : Nat.Prime 180211 := by norm_num
theorem hc1180211 : (K28Cubic.c1 : ZMod 180211) ≠ 0 := by decide
theorem hpExp180211 : ¬ 180211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 180211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp180221 : Nat.Prime 180221 := by norm_num
theorem hc1180221 : (K28Cubic.c1 : ZMod 180221) ≠ 0 := by decide
theorem hpExp180221 : ¬ 180221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 180221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp180233 : Nat.Prime 180233 := by norm_num
theorem hc1180233 : (K28Cubic.c1 : ZMod 180233) ≠ 0 := by decide
theorem hpExp180233 : ¬ 180233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 180233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp180241 : Nat.Prime 180241 := by norm_num
theorem hc1180241 : (K28Cubic.c1 : ZMod 180241) ≠ 0 := by decide
theorem hpExp180241 : ¬ 180241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 180241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp180247 : Nat.Prime 180247 := by norm_num
theorem hc1180247 : (K28Cubic.c1 : ZMod 180247) ≠ 0 := by decide
theorem hpExp180247 : ¬ 180247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 180247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp180259 : Nat.Prime 180259 := by norm_num
theorem hc1180259 : (K28Cubic.c1 : ZMod 180259) ≠ 0 := by decide
theorem hpExp180259 : ¬ 180259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 180259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp180263 : Nat.Prime 180263 := by norm_num
theorem hc1180263 : (K28Cubic.c1 : ZMod 180263) ≠ 0 := by decide
theorem hpExp180263 : ¬ 180263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 180263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp180281 : Nat.Prime 180281 := by norm_num
theorem hc1180281 : (K28Cubic.c1 : ZMod 180281) ≠ 0 := by decide
theorem hpExp180281 : ¬ 180281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 180281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp180287 : Nat.Prime 180287 := by norm_num
theorem hc1180287 : (K28Cubic.c1 : ZMod 180287) ≠ 0 := by decide
theorem hpExp180287 : ¬ 180287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 180287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp180289 : Nat.Prime 180289 := by norm_num
theorem hc1180289 : (K28Cubic.c1 : ZMod 180289) ≠ 0 := by decide
theorem hpExp180289 : ¬ 180289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 180289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp180307 : Nat.Prime 180307 := by norm_num
theorem hc1180307 : (K28Cubic.c1 : ZMod 180307) ≠ 0 := by decide
theorem hpExp180307 : ¬ 180307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 180307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp180311 : Nat.Prime 180311 := by norm_num
theorem hc1180311 : (K28Cubic.c1 : ZMod 180311) ≠ 0 := by decide
theorem hpExp180311 : ¬ 180311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 180311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp180317 : Nat.Prime 180317 := by norm_num
theorem hc1180317 : (K28Cubic.c1 : ZMod 180317) ≠ 0 := by decide
theorem hpExp180317 : ¬ 180317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 180317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp180337 : Nat.Prime 180337 := by norm_num
theorem hc1180337 : (K28Cubic.c1 : ZMod 180337) ≠ 0 := by decide
theorem hpExp180337 : ¬ 180337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 180337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp180347 : Nat.Prime 180347 := by norm_num
theorem hc1180347 : (K28Cubic.c1 : ZMod 180347) ≠ 0 := by decide
theorem hpExp180347 : ¬ 180347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 180347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp180371 : Nat.Prime 180371 := by norm_num
theorem hc1180371 : (K28Cubic.c1 : ZMod 180371) ≠ 0 := by decide
theorem hpExp180371 : ¬ 180371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 180371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp180419 : Nat.Prime 180419 := by norm_num
theorem hc1180419 : (K28Cubic.c1 : ZMod 180419) ≠ 0 := by decide
theorem hpExp180419 : ¬ 180419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 180419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp180437 : Nat.Prime 180437 := by norm_num
theorem hc1180437 : (K28Cubic.c1 : ZMod 180437) ≠ 0 := by decide
theorem hpExp180437 : ¬ 180437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 180437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp180463 : Nat.Prime 180463 := by norm_num
theorem hc1180463 : (K28Cubic.c1 : ZMod 180463) ≠ 0 := by decide
theorem hpExp180463 : ¬ 180463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 180463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp180473 : Nat.Prime 180473 := by norm_num
theorem hc1180473 : (K28Cubic.c1 : ZMod 180473) ≠ 0 := by decide
theorem hpExp180473 : ¬ 180473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 180473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp180491 : Nat.Prime 180491 := by norm_num
theorem hc1180491 : (K28Cubic.c1 : ZMod 180491) ≠ 0 := by decide
theorem hpExp180491 : ¬ 180491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 180491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp180503 : Nat.Prime 180503 := by norm_num
theorem hc1180503 : (K28Cubic.c1 : ZMod 180503) ≠ 0 := by decide
theorem hpExp180503 : ¬ 180503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 180503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp180533 : Nat.Prime 180533 := by norm_num
theorem hc1180533 : (K28Cubic.c1 : ZMod 180533) ≠ 0 := by decide
theorem hpExp180533 : ¬ 180533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 180533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp180541 : Nat.Prime 180541 := by norm_num
theorem hc1180541 : (K28Cubic.c1 : ZMod 180541) ≠ 0 := by decide
theorem hpExp180541 : ¬ 180541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 180541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp180569 : Nat.Prime 180569 := by norm_num
theorem hc1180569 : (K28Cubic.c1 : ZMod 180569) ≠ 0 := by decide
theorem hpExp180569 : ¬ 180569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 180569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp180617 : Nat.Prime 180617 := by norm_num
theorem hc1180617 : (K28Cubic.c1 : ZMod 180617) ≠ 0 := by decide
theorem hpExp180617 : ¬ 180617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 180617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp180623 : Nat.Prime 180623 := by norm_num
theorem hc1180623 : (K28Cubic.c1 : ZMod 180623) ≠ 0 := by decide
theorem hpExp180623 : ¬ 180623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 180623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp180647 : Nat.Prime 180647 := by norm_num
theorem hc1180647 : (K28Cubic.c1 : ZMod 180647) ≠ 0 := by decide
theorem hpExp180647 : ¬ 180647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 180647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp180731 : Nat.Prime 180731 := by norm_num
theorem hc1180731 : (K28Cubic.c1 : ZMod 180731) ≠ 0 := by decide
theorem hpExp180731 : ¬ 180731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 180731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp180751 : Nat.Prime 180751 := by norm_num
theorem hc1180751 : (K28Cubic.c1 : ZMod 180751) ≠ 0 := by decide
theorem hpExp180751 : ¬ 180751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 180751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp180773 : Nat.Prime 180773 := by norm_num
theorem hc1180773 : (K28Cubic.c1 : ZMod 180773) ≠ 0 := by decide
theorem hpExp180773 : ¬ 180773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 180773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp180779 : Nat.Prime 180779 := by norm_num
theorem hc1180779 : (K28Cubic.c1 : ZMod 180779) ≠ 0 := by decide
theorem hpExp180779 : ¬ 180779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 180779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp180793 : Nat.Prime 180793 := by norm_num
theorem hc1180793 : (K28Cubic.c1 : ZMod 180793) ≠ 0 := by decide
theorem hpExp180793 : ¬ 180793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 180793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp180799 : Nat.Prime 180799 := by norm_num
theorem hc1180799 : (K28Cubic.c1 : ZMod 180799) ≠ 0 := by decide
theorem hpExp180799 : ¬ 180799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 180799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp180847 : Nat.Prime 180847 := by norm_num
theorem hc1180847 : (K28Cubic.c1 : ZMod 180847) ≠ 0 := by decide
theorem hpExp180847 : ¬ 180847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 180847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp180949 : Nat.Prime 180949 := by norm_num
theorem hc1180949 : (K28Cubic.c1 : ZMod 180949) ≠ 0 := by decide
theorem hpExp180949 : ¬ 180949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 180949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp180959 : Nat.Prime 180959 := by norm_num
theorem hc1180959 : (K28Cubic.c1 : ZMod 180959) ≠ 0 := by decide
theorem hpExp180959 : ¬ 180959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 180959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp181001 : Nat.Prime 181001 := by norm_num
theorem hc1181001 : (K28Cubic.c1 : ZMod 181001) ≠ 0 := by decide
theorem hpExp181001 : ¬ 181001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 181001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp181003 : Nat.Prime 181003 := by norm_num
theorem hc1181003 : (K28Cubic.c1 : ZMod 181003) ≠ 0 := by decide
theorem hpExp181003 : ¬ 181003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 181003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp181019 : Nat.Prime 181019 := by norm_num
theorem hc1181019 : (K28Cubic.c1 : ZMod 181019) ≠ 0 := by decide
theorem hpExp181019 : ¬ 181019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 181019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp181031 : Nat.Prime 181031 := by norm_num
theorem hc1181031 : (K28Cubic.c1 : ZMod 181031) ≠ 0 := by decide
theorem hpExp181031 : ¬ 181031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 181031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp181039 : Nat.Prime 181039 := by norm_num
theorem hc1181039 : (K28Cubic.c1 : ZMod 181039) ≠ 0 := by decide
theorem hpExp181039 : ¬ 181039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 181039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp181063 : Nat.Prime 181063 := by norm_num
theorem hc1181063 : (K28Cubic.c1 : ZMod 181063) ≠ 0 := by decide
theorem hpExp181063 : ¬ 181063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 181063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp181123 : Nat.Prime 181123 := by norm_num
theorem hc1181123 : (K28Cubic.c1 : ZMod 181123) ≠ 0 := by decide
theorem hpExp181123 : ¬ 181123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 181123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp181157 : Nat.Prime 181157 := by norm_num
theorem hc1181157 : (K28Cubic.c1 : ZMod 181157) ≠ 0 := by decide
theorem hpExp181157 : ¬ 181157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 181157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp181193 : Nat.Prime 181193 := by norm_num
theorem hc1181193 : (K28Cubic.c1 : ZMod 181193) ≠ 0 := by decide
theorem hpExp181193 : ¬ 181193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 181193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp181211 : Nat.Prime 181211 := by norm_num
theorem hc1181211 : (K28Cubic.c1 : ZMod 181211) ≠ 0 := by decide
theorem hpExp181211 : ¬ 181211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 181211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp181213 : Nat.Prime 181213 := by norm_num
theorem hc1181213 : (K28Cubic.c1 : ZMod 181213) ≠ 0 := by decide
theorem hpExp181213 : ¬ 181213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 181213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp181243 : Nat.Prime 181243 := by norm_num
theorem hc1181243 : (K28Cubic.c1 : ZMod 181243) ≠ 0 := by decide
theorem hpExp181243 : ¬ 181243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 181243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp181253 : Nat.Prime 181253 := by norm_num
theorem hc1181253 : (K28Cubic.c1 : ZMod 181253) ≠ 0 := by decide
theorem hpExp181253 : ¬ 181253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 181253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp181273 : Nat.Prime 181273 := by norm_num
theorem hc1181273 : (K28Cubic.c1 : ZMod 181273) ≠ 0 := by decide
theorem hpExp181273 : ¬ 181273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 181273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp181277 : Nat.Prime 181277 := by norm_num
theorem hc1181277 : (K28Cubic.c1 : ZMod 181277) ≠ 0 := by decide
theorem hpExp181277 : ¬ 181277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 181277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp181301 : Nat.Prime 181301 := by norm_num
theorem hc1181301 : (K28Cubic.c1 : ZMod 181301) ≠ 0 := by decide
theorem hpExp181301 : ¬ 181301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 181301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp181361 : Nat.Prime 181361 := by norm_num
theorem hc1181361 : (K28Cubic.c1 : ZMod 181361) ≠ 0 := by decide
theorem hpExp181361 : ¬ 181361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 181361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp181387 : Nat.Prime 181387 := by norm_num
theorem hc1181387 : (K28Cubic.c1 : ZMod 181387) ≠ 0 := by decide
theorem hpExp181387 : ¬ 181387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 181387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp181397 : Nat.Prime 181397 := by norm_num
theorem hc1181397 : (K28Cubic.c1 : ZMod 181397) ≠ 0 := by decide
theorem hpExp181397 : ¬ 181397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 181397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp181399 : Nat.Prime 181399 := by norm_num
theorem hc1181399 : (K28Cubic.c1 : ZMod 181399) ≠ 0 := by decide
theorem hpExp181399 : ¬ 181399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 181399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp181409 : Nat.Prime 181409 := by norm_num
theorem hc1181409 : (K28Cubic.c1 : ZMod 181409) ≠ 0 := by decide
theorem hpExp181409 : ¬ 181409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 181409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp181459 : Nat.Prime 181459 := by norm_num
theorem hc1181459 : (K28Cubic.c1 : ZMod 181459) ≠ 0 := by decide
theorem hpExp181459 : ¬ 181459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 181459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp181513 : Nat.Prime 181513 := by norm_num
theorem hc1181513 : (K28Cubic.c1 : ZMod 181513) ≠ 0 := by decide
theorem hpExp181513 : ¬ 181513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 181513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp181523 : Nat.Prime 181523 := by norm_num
theorem hc1181523 : (K28Cubic.c1 : ZMod 181523) ≠ 0 := by decide
theorem hpExp181523 : ¬ 181523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 181523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp181549 : Nat.Prime 181549 := by norm_num
theorem hc1181549 : (K28Cubic.c1 : ZMod 181549) ≠ 0 := by decide
theorem hpExp181549 : ¬ 181549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 181549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp181553 : Nat.Prime 181553 := by norm_num
theorem hc1181553 : (K28Cubic.c1 : ZMod 181553) ≠ 0 := by decide
theorem hpExp181553 : ¬ 181553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 181553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp181603 : Nat.Prime 181603 := by norm_num
theorem hc1181603 : (K28Cubic.c1 : ZMod 181603) ≠ 0 := by decide
theorem hpExp181603 : ¬ 181603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 181603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp181609 : Nat.Prime 181609 := by norm_num
theorem hc1181609 : (K28Cubic.c1 : ZMod 181609) ≠ 0 := by decide
theorem hpExp181609 : ¬ 181609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 181609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp181619 : Nat.Prime 181619 := by norm_num
theorem hc1181619 : (K28Cubic.c1 : ZMod 181619) ≠ 0 := by decide
theorem hpExp181619 : ¬ 181619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 181619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp181639 : Nat.Prime 181639 := by norm_num
theorem hc1181639 : (K28Cubic.c1 : ZMod 181639) ≠ 0 := by decide
theorem hpExp181639 : ¬ 181639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 181639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp181667 : Nat.Prime 181667 := by norm_num
theorem hc1181667 : (K28Cubic.c1 : ZMod 181667) ≠ 0 := by decide
theorem hpExp181667 : ¬ 181667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 181667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp181669 : Nat.Prime 181669 := by norm_num
theorem hc1181669 : (K28Cubic.c1 : ZMod 181669) ≠ 0 := by decide
theorem hpExp181669 : ¬ 181669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 181669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp181693 : Nat.Prime 181693 := by norm_num
theorem hc1181693 : (K28Cubic.c1 : ZMod 181693) ≠ 0 := by decide
theorem hpExp181693 : ¬ 181693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 181693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp181717 : Nat.Prime 181717 := by norm_num
theorem hc1181717 : (K28Cubic.c1 : ZMod 181717) ≠ 0 := by decide
theorem hpExp181717 : ¬ 181717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 181717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp181721 : Nat.Prime 181721 := by norm_num
theorem hc1181721 : (K28Cubic.c1 : ZMod 181721) ≠ 0 := by decide
theorem hpExp181721 : ¬ 181721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 181721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp181739 : Nat.Prime 181739 := by norm_num
theorem hc1181739 : (K28Cubic.c1 : ZMod 181739) ≠ 0 := by decide
theorem hpExp181739 : ¬ 181739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 181739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp181751 : Nat.Prime 181751 := by norm_num
theorem hc1181751 : (K28Cubic.c1 : ZMod 181751) ≠ 0 := by decide
theorem hpExp181751 : ¬ 181751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 181751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp181757 : Nat.Prime 181757 := by norm_num
theorem hc1181757 : (K28Cubic.c1 : ZMod 181757) ≠ 0 := by decide
theorem hpExp181757 : ¬ 181757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 181757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp181813 : Nat.Prime 181813 := by norm_num
theorem hc1181813 : (K28Cubic.c1 : ZMod 181813) ≠ 0 := by decide
theorem hpExp181813 : ¬ 181813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 181813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp181871 : Nat.Prime 181871 := by norm_num
theorem hc1181871 : (K28Cubic.c1 : ZMod 181871) ≠ 0 := by decide
theorem hpExp181871 : ¬ 181871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 181871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp181873 : Nat.Prime 181873 := by norm_num
theorem hc1181873 : (K28Cubic.c1 : ZMod 181873) ≠ 0 := by decide
theorem hpExp181873 : ¬ 181873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 181873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp181889 : Nat.Prime 181889 := by norm_num
theorem hc1181889 : (K28Cubic.c1 : ZMod 181889) ≠ 0 := by decide
theorem hpExp181889 : ¬ 181889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 181889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp181891 : Nat.Prime 181891 := by norm_num
theorem hc1181891 : (K28Cubic.c1 : ZMod 181891) ≠ 0 := by decide
theorem hpExp181891 : ¬ 181891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 181891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp181903 : Nat.Prime 181903 := by norm_num
theorem hc1181903 : (K28Cubic.c1 : ZMod 181903) ≠ 0 := by decide
theorem hpExp181903 : ¬ 181903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 181903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp181913 : Nat.Prime 181913 := by norm_num
theorem hc1181913 : (K28Cubic.c1 : ZMod 181913) ≠ 0 := by decide
theorem hpExp181913 : ¬ 181913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 181913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp181927 : Nat.Prime 181927 := by norm_num
theorem hc1181927 : (K28Cubic.c1 : ZMod 181927) ≠ 0 := by decide
theorem hpExp181927 : ¬ 181927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 181927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp181931 : Nat.Prime 181931 := by norm_num
theorem hc1181931 : (K28Cubic.c1 : ZMod 181931) ≠ 0 := by decide
theorem hpExp181931 : ¬ 181931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 181931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp181943 : Nat.Prime 181943 := by norm_num
theorem hc1181943 : (K28Cubic.c1 : ZMod 181943) ≠ 0 := by decide
theorem hpExp181943 : ¬ 181943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 181943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp181957 : Nat.Prime 181957 := by norm_num
theorem hc1181957 : (K28Cubic.c1 : ZMod 181957) ≠ 0 := by decide
theorem hpExp181957 : ¬ 181957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 181957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp181967 : Nat.Prime 181967 := by norm_num
theorem hc1181967 : (K28Cubic.c1 : ZMod 181967) ≠ 0 := by decide
theorem hpExp181967 : ¬ 181967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 181967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp181981 : Nat.Prime 181981 := by norm_num
theorem hc1181981 : (K28Cubic.c1 : ZMod 181981) ≠ 0 := by decide
theorem hpExp181981 : ¬ 181981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 181981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp181997 : Nat.Prime 181997 := by norm_num
theorem hc1181997 : (K28Cubic.c1 : ZMod 181997) ≠ 0 := by decide
theorem hpExp181997 : ¬ 181997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 181997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp182009 : Nat.Prime 182009 := by norm_num
theorem hc1182009 : (K28Cubic.c1 : ZMod 182009) ≠ 0 := by decide
theorem hpExp182009 : ¬ 182009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 182009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp182011 : Nat.Prime 182011 := by norm_num
theorem hc1182011 : (K28Cubic.c1 : ZMod 182011) ≠ 0 := by decide
theorem hpExp182011 : ¬ 182011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 182011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp182047 : Nat.Prime 182047 := by norm_num
theorem hc1182047 : (K28Cubic.c1 : ZMod 182047) ≠ 0 := by decide
theorem hpExp182047 : ¬ 182047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 182047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp182057 : Nat.Prime 182057 := by norm_num
theorem hc1182057 : (K28Cubic.c1 : ZMod 182057) ≠ 0 := by decide
theorem hpExp182057 : ¬ 182057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 182057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp182059 : Nat.Prime 182059 := by norm_num
theorem hc1182059 : (K28Cubic.c1 : ZMod 182059) ≠ 0 := by decide
theorem hpExp182059 : ¬ 182059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 182059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp182089 : Nat.Prime 182089 := by norm_num
theorem hc1182089 : (K28Cubic.c1 : ZMod 182089) ≠ 0 := by decide
theorem hpExp182089 : ¬ 182089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 182089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp182107 : Nat.Prime 182107 := by norm_num
theorem hc1182107 : (K28Cubic.c1 : ZMod 182107) ≠ 0 := by decide
theorem hpExp182107 : ¬ 182107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 182107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp182111 : Nat.Prime 182111 := by norm_num
theorem hc1182111 : (K28Cubic.c1 : ZMod 182111) ≠ 0 := by decide
theorem hpExp182111 : ¬ 182111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 182111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp182123 : Nat.Prime 182123 := by norm_num
theorem hc1182123 : (K28Cubic.c1 : ZMod 182123) ≠ 0 := by decide
theorem hpExp182123 : ¬ 182123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 182123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp182129 : Nat.Prime 182129 := by norm_num
theorem hc1182129 : (K28Cubic.c1 : ZMod 182129) ≠ 0 := by decide
theorem hpExp182129 : ¬ 182129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 182129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp182131 : Nat.Prime 182131 := by norm_num
theorem hc1182131 : (K28Cubic.c1 : ZMod 182131) ≠ 0 := by decide
theorem hpExp182131 : ¬ 182131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 182131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp182159 : Nat.Prime 182159 := by norm_num
theorem hc1182159 : (K28Cubic.c1 : ZMod 182159) ≠ 0 := by decide
theorem hpExp182159 : ¬ 182159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 182159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp182177 : Nat.Prime 182177 := by norm_num
theorem hc1182177 : (K28Cubic.c1 : ZMod 182177) ≠ 0 := by decide
theorem hpExp182177 : ¬ 182177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 182177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp182179 : Nat.Prime 182179 := by norm_num
theorem hc1182179 : (K28Cubic.c1 : ZMod 182179) ≠ 0 := by decide
theorem hpExp182179 : ¬ 182179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 182179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp182209 : Nat.Prime 182209 := by norm_num
theorem hc1182209 : (K28Cubic.c1 : ZMod 182209) ≠ 0 := by decide
theorem hpExp182209 : ¬ 182209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 182209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp182233 : Nat.Prime 182233 := by norm_num
theorem hc1182233 : (K28Cubic.c1 : ZMod 182233) ≠ 0 := by decide
theorem hpExp182233 : ¬ 182233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 182233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp182239 : Nat.Prime 182239 := by norm_num
theorem hc1182239 : (K28Cubic.c1 : ZMod 182239) ≠ 0 := by decide
theorem hpExp182239 : ¬ 182239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 182239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp182243 : Nat.Prime 182243 := by norm_num
theorem hc1182243 : (K28Cubic.c1 : ZMod 182243) ≠ 0 := by decide
theorem hpExp182243 : ¬ 182243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 182243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp182261 : Nat.Prime 182261 := by norm_num
theorem hc1182261 : (K28Cubic.c1 : ZMod 182261) ≠ 0 := by decide
theorem hpExp182261 : ¬ 182261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 182261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp182309 : Nat.Prime 182309 := by norm_num
theorem hc1182309 : (K28Cubic.c1 : ZMod 182309) ≠ 0 := by decide
theorem hpExp182309 : ¬ 182309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 182309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp182387 : Nat.Prime 182387 := by norm_num
theorem hc1182387 : (K28Cubic.c1 : ZMod 182387) ≠ 0 := by decide
theorem hpExp182387 : ¬ 182387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 182387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp182389 : Nat.Prime 182389 := by norm_num
theorem hc1182389 : (K28Cubic.c1 : ZMod 182389) ≠ 0 := by decide
theorem hpExp182389 : ¬ 182389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 182389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp182417 : Nat.Prime 182417 := by norm_num
theorem hc1182417 : (K28Cubic.c1 : ZMod 182417) ≠ 0 := by decide
theorem hpExp182417 : ¬ 182417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 182417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp182423 : Nat.Prime 182423 := by norm_num
theorem hc1182423 : (K28Cubic.c1 : ZMod 182423) ≠ 0 := by decide
theorem hpExp182423 : ¬ 182423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 182423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp182443 : Nat.Prime 182443 := by norm_num
theorem hc1182443 : (K28Cubic.c1 : ZMod 182443) ≠ 0 := by decide
theorem hpExp182443 : ¬ 182443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 182443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp182453 : Nat.Prime 182453 := by norm_num
theorem hc1182453 : (K28Cubic.c1 : ZMod 182453) ≠ 0 := by decide
theorem hpExp182453 : ¬ 182453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 182453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp182473 : Nat.Prime 182473 := by norm_num
theorem hc1182473 : (K28Cubic.c1 : ZMod 182473) ≠ 0 := by decide
theorem hpExp182473 : ¬ 182473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 182473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp182489 : Nat.Prime 182489 := by norm_num
theorem hc1182489 : (K28Cubic.c1 : ZMod 182489) ≠ 0 := by decide
theorem hpExp182489 : ¬ 182489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 182489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp182503 : Nat.Prime 182503 := by norm_num
theorem hc1182503 : (K28Cubic.c1 : ZMod 182503) ≠ 0 := by decide
theorem hpExp182503 : ¬ 182503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 182503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp182561 : Nat.Prime 182561 := by norm_num
theorem hc1182561 : (K28Cubic.c1 : ZMod 182561) ≠ 0 := by decide
theorem hpExp182561 : ¬ 182561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 182561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp182579 : Nat.Prime 182579 := by norm_num
theorem hc1182579 : (K28Cubic.c1 : ZMod 182579) ≠ 0 := by decide
theorem hpExp182579 : ¬ 182579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 182579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp182587 : Nat.Prime 182587 := by norm_num
theorem hc1182587 : (K28Cubic.c1 : ZMod 182587) ≠ 0 := by decide
theorem hpExp182587 : ¬ 182587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 182587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp182593 : Nat.Prime 182593 := by norm_num
theorem hc1182593 : (K28Cubic.c1 : ZMod 182593) ≠ 0 := by decide
theorem hpExp182593 : ¬ 182593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 182593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp182603 : Nat.Prime 182603 := by norm_num
theorem hc1182603 : (K28Cubic.c1 : ZMod 182603) ≠ 0 := by decide
theorem hpExp182603 : ¬ 182603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 182603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp182627 : Nat.Prime 182627 := by norm_num
theorem hc1182627 : (K28Cubic.c1 : ZMod 182627) ≠ 0 := by decide
theorem hpExp182627 : ¬ 182627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 182627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp182639 : Nat.Prime 182639 := by norm_num
theorem hc1182639 : (K28Cubic.c1 : ZMod 182639) ≠ 0 := by decide
theorem hpExp182639 : ¬ 182639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 182639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp182657 : Nat.Prime 182657 := by norm_num
theorem hc1182657 : (K28Cubic.c1 : ZMod 182657) ≠ 0 := by decide
theorem hpExp182657 : ¬ 182657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 182657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp182659 : Nat.Prime 182659 := by norm_num
theorem hc1182659 : (K28Cubic.c1 : ZMod 182659) ≠ 0 := by decide
theorem hpExp182659 : ¬ 182659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 182659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp182681 : Nat.Prime 182681 := by norm_num
theorem hc1182681 : (K28Cubic.c1 : ZMod 182681) ≠ 0 := by decide
theorem hpExp182681 : ¬ 182681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 182681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp182687 : Nat.Prime 182687 := by norm_num
theorem hc1182687 : (K28Cubic.c1 : ZMod 182687) ≠ 0 := by decide
theorem hpExp182687 : ¬ 182687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 182687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp182701 : Nat.Prime 182701 := by norm_num
theorem hc1182701 : (K28Cubic.c1 : ZMod 182701) ≠ 0 := by decide
theorem hpExp182701 : ¬ 182701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 182701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp182711 : Nat.Prime 182711 := by norm_num
theorem hc1182711 : (K28Cubic.c1 : ZMod 182711) ≠ 0 := by decide
theorem hpExp182711 : ¬ 182711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 182711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp182713 : Nat.Prime 182713 := by norm_num
theorem hc1182713 : (K28Cubic.c1 : ZMod 182713) ≠ 0 := by decide
theorem hpExp182713 : ¬ 182713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 182713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp182747 : Nat.Prime 182747 := by norm_num
theorem hc1182747 : (K28Cubic.c1 : ZMod 182747) ≠ 0 := by decide
theorem hpExp182747 : ¬ 182747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 182747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp182773 : Nat.Prime 182773 := by norm_num
theorem hc1182773 : (K28Cubic.c1 : ZMod 182773) ≠ 0 := by decide
theorem hpExp182773 : ¬ 182773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 182773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp182779 : Nat.Prime 182779 := by norm_num
theorem hc1182779 : (K28Cubic.c1 : ZMod 182779) ≠ 0 := by decide
theorem hpExp182779 : ¬ 182779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 182779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp182803 : Nat.Prime 182803 := by norm_num
theorem hc1182803 : (K28Cubic.c1 : ZMod 182803) ≠ 0 := by decide
theorem hpExp182803 : ¬ 182803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 182803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp182839 : Nat.Prime 182839 := by norm_num
theorem hc1182839 : (K28Cubic.c1 : ZMod 182839) ≠ 0 := by decide
theorem hpExp182839 : ¬ 182839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 182839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp182887 : Nat.Prime 182887 := by norm_num
theorem hc1182887 : (K28Cubic.c1 : ZMod 182887) ≠ 0 := by decide
theorem hpExp182887 : ¬ 182887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 182887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp182893 : Nat.Prime 182893 := by norm_num
theorem hc1182893 : (K28Cubic.c1 : ZMod 182893) ≠ 0 := by decide
theorem hpExp182893 : ¬ 182893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 182893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp182899 : Nat.Prime 182899 := by norm_num
theorem hc1182899 : (K28Cubic.c1 : ZMod 182899) ≠ 0 := by decide
theorem hpExp182899 : ¬ 182899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 182899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp182921 : Nat.Prime 182921 := by norm_num
theorem hc1182921 : (K28Cubic.c1 : ZMod 182921) ≠ 0 := by decide
theorem hpExp182921 : ¬ 182921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 182921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp182927 : Nat.Prime 182927 := by norm_num
theorem hc1182927 : (K28Cubic.c1 : ZMod 182927) ≠ 0 := by decide
theorem hpExp182927 : ¬ 182927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 182927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp182929 : Nat.Prime 182929 := by norm_num
theorem hc1182929 : (K28Cubic.c1 : ZMod 182929) ≠ 0 := by decide
theorem hpExp182929 : ¬ 182929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 182929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp182953 : Nat.Prime 182953 := by norm_num
theorem hc1182953 : (K28Cubic.c1 : ZMod 182953) ≠ 0 := by decide
theorem hpExp182953 : ¬ 182953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 182953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp182957 : Nat.Prime 182957 := by norm_num
theorem hc1182957 : (K28Cubic.c1 : ZMod 182957) ≠ 0 := by decide
theorem hpExp182957 : ¬ 182957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 182957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp182981 : Nat.Prime 182981 := by norm_num
theorem hc1182981 : (K28Cubic.c1 : ZMod 182981) ≠ 0 := by decide
theorem hpExp182981 : ¬ 182981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 182981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp182999 : Nat.Prime 182999 := by norm_num
theorem hc1182999 : (K28Cubic.c1 : ZMod 182999) ≠ 0 := by decide
theorem hpExp182999 : ¬ 182999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 182999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp183023 : Nat.Prime 183023 := by norm_num
theorem hc1183023 : (K28Cubic.c1 : ZMod 183023) ≠ 0 := by decide
theorem hpExp183023 : ¬ 183023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 183023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp183037 : Nat.Prime 183037 := by norm_num
theorem hc1183037 : (K28Cubic.c1 : ZMod 183037) ≠ 0 := by decide
theorem hpExp183037 : ¬ 183037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 183037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp183047 : Nat.Prime 183047 := by norm_num
theorem hc1183047 : (K28Cubic.c1 : ZMod 183047) ≠ 0 := by decide
theorem hpExp183047 : ¬ 183047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 183047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp183067 : Nat.Prime 183067 := by norm_num
theorem hc1183067 : (K28Cubic.c1 : ZMod 183067) ≠ 0 := by decide
theorem hpExp183067 : ¬ 183067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 183067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp183089 : Nat.Prime 183089 := by norm_num
theorem hc1183089 : (K28Cubic.c1 : ZMod 183089) ≠ 0 := by decide
theorem hpExp183089 : ¬ 183089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 183089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block16384

/-- Raw-root certificates 16384 through 16639; original columns are stored explicitly. -/
def cert16384 : Fin 256 → RootCert := ![
  { original := ⟨16401, by norm_num⟩, p := 179779, hp := Block16384.hp179779, r := 93864, t := 117950, hrt := by decide, hc1 := Block16384.hc1179779, hpExp := Block16384.hpExp179779, ht := by decide },
  { original := ⟨16402, by norm_num⟩, p := 179779, hp := Block16384.hp179779, r := 94439, t := 25383, hrt := by decide, hc1 := Block16384.hc1179779, hpExp := Block16384.hpExp179779, ht := by decide },
  { original := ⟨16403, by norm_num⟩, p := 179801, hp := Block16384.hp179801, r := 79139, t := 105841, hrt := by decide, hc1 := Block16384.hc1179801, hpExp := Block16384.hpExp179801, ht := by decide },
  { original := ⟨16404, by norm_num⟩, p := 179813, hp := Block16384.hp179813, r := 150961, t := 62069, hrt := by decide, hc1 := Block16384.hc1179813, hpExp := Block16384.hpExp179813, ht := by decide },
  { original := ⟨16405, by norm_num⟩, p := 179819, hp := Block16384.hp179819, r := 137531, t := 20692, hrt := by decide, hc1 := Block16384.hc1179819, hpExp := Block16384.hpExp179819, ht := by decide },
  { original := ⟨16406, by norm_num⟩, p := 179821, hp := Block16384.hp179821, r := 6079, t := 142653, hrt := by decide, hc1 := Block16384.hc1179821, hpExp := Block16384.hpExp179821, ht := by decide },
  { original := ⟨16407, by norm_num⟩, p := 179827, hp := Block16384.hp179827, r := 2803, t := 76256, hrt := by decide, hc1 := Block16384.hc1179827, hpExp := Block16384.hpExp179827, ht := by decide },
  { original := ⟨16408, by norm_num⟩, p := 179833, hp := Block16384.hp179833, r := 18782, t := 125803, hrt := by decide, hc1 := Block16384.hc1179833, hpExp := Block16384.hpExp179833, ht := by decide },
  { original := ⟨16409, by norm_num⟩, p := 179849, hp := Block16384.hp179849, r := 9648, t := 84684, hrt := by decide, hc1 := Block16384.hc1179849, hpExp := Block16384.hpExp179849, ht := by decide },
  { original := ⟨16410, by norm_num⟩, p := 179849, hp := Block16384.hp179849, r := 124268, t := 78404, hrt := by decide, hc1 := Block16384.hc1179849, hpExp := Block16384.hpExp179849, ht := by decide },
  { original := ⟨16411, by norm_num⟩, p := 179849, hp := Block16384.hp179849, r := 165102, t := 16761, hrt := by decide, hc1 := Block16384.hc1179849, hpExp := Block16384.hpExp179849, ht := by decide },
  { original := ⟨16412, by norm_num⟩, p := 179897, hp := Block16384.hp179897, r := 156945, t := 176257, hrt := by decide, hc1 := Block16384.hc1179897, hpExp := Block16384.hpExp179897, ht := by decide },
  { original := ⟨16413, by norm_num⟩, p := 179903, hp := Block16384.hp179903, r := 48619, t := 3287, hrt := by decide, hc1 := Block16384.hc1179903, hpExp := Block16384.hpExp179903, ht := by decide },
  { original := ⟨16414, by norm_num⟩, p := 179909, hp := Block16384.hp179909, r := 166480, t := 95388, hrt := by decide, hc1 := Block16384.hc1179909, hpExp := Block16384.hpExp179909, ht := by decide },
  { original := ⟨16415, by norm_num⟩, p := 179923, hp := Block16384.hp179923, r := 41636, t := 19094, hrt := by decide, hc1 := Block16384.hc1179923, hpExp := Block16384.hpExp179923, ht := by decide },
  { original := ⟨16416, by norm_num⟩, p := 179947, hp := Block16384.hp179947, r := 155130, t := 155958, hrt := by decide, hc1 := Block16384.hc1179947, hpExp := Block16384.hpExp179947, ht := by decide },
  { original := ⟨16417, by norm_num⟩, p := 179951, hp := Block16384.hp179951, r := 97710, t := 101302, hrt := by decide, hc1 := Block16384.hc1179951, hpExp := Block16384.hpExp179951, ht := by decide },
  { original := ⟨16418, by norm_num⟩, p := 179953, hp := Block16384.hp179953, r := 32321, t := 110981, hrt := by decide, hc1 := Block16384.hc1179953, hpExp := Block16384.hpExp179953, ht := by decide },
  { original := ⟨16419, by norm_num⟩, p := 179953, hp := Block16384.hp179953, r := 75825, t := 25208, hrt := by decide, hc1 := Block16384.hc1179953, hpExp := Block16384.hpExp179953, ht := by decide },
  { original := ⟨16420, by norm_num⟩, p := 179953, hp := Block16384.hp179953, r := 154658, t := 43764, hrt := by decide, hc1 := Block16384.hc1179953, hpExp := Block16384.hpExp179953, ht := by decide },
  { original := ⟨16421, by norm_num⟩, p := 179957, hp := Block16384.hp179957, r := 78600, t := 25703, hrt := by decide, hc1 := Block16384.hc1179957, hpExp := Block16384.hpExp179957, ht := by decide },
  { original := ⟨16422, by norm_num⟩, p := 179969, hp := Block16384.hp179969, r := 67469, t := 105943, hrt := by decide, hc1 := Block16384.hc1179969, hpExp := Block16384.hpExp179969, ht := by decide },
  { original := ⟨16423, by norm_num⟩, p := 179969, hp := Block16384.hp179969, r := 72926, t := 8925, hrt := by decide, hc1 := Block16384.hc1179969, hpExp := Block16384.hpExp179969, ht := by decide },
  { original := ⟨16424, by norm_num⟩, p := 179969, hp := Block16384.hp179969, r := 89830, t := 65101, hrt := by decide, hc1 := Block16384.hc1179969, hpExp := Block16384.hpExp179969, ht := by decide },
  { original := ⟨16425, by norm_num⟩, p := 180001, hp := Block16384.hp180001, r := 26918, t := 34690, hrt := by decide, hc1 := Block16384.hc1180001, hpExp := Block16384.hpExp180001, ht := by decide },
  { original := ⟨16426, by norm_num⟩, p := 180001, hp := Block16384.hp180001, r := 146424, t := 164459, hrt := by decide, hc1 := Block16384.hc1180001, hpExp := Block16384.hpExp180001, ht := by decide },
  { original := ⟨16427, by norm_num⟩, p := 180001, hp := Block16384.hp180001, r := 157024, t := 160853, hrt := by decide, hc1 := Block16384.hc1180001, hpExp := Block16384.hpExp180001, ht := by decide },
  { original := ⟨16428, by norm_num⟩, p := 180023, hp := Block16384.hp180023, r := 155313, t := 70795, hrt := by decide, hc1 := Block16384.hc1180023, hpExp := Block16384.hpExp180023, ht := by decide },
  { original := ⟨16429, by norm_num⟩, p := 180073, hp := Block16384.hp180073, r := 78016, t := 179303, hrt := by decide, hc1 := Block16384.hc1180073, hpExp := Block16384.hpExp180073, ht := by decide },
  { original := ⟨16430, by norm_num⟩, p := 180073, hp := Block16384.hp180073, r := 110534, t := 65513, hrt := by decide, hc1 := Block16384.hc1180073, hpExp := Block16384.hpExp180073, ht := by decide },
  { original := ⟨16431, by norm_num⟩, p := 180073, hp := Block16384.hp180073, r := 174160, t := 115330, hrt := by decide, hc1 := Block16384.hc1180073, hpExp := Block16384.hpExp180073, ht := by decide },
  { original := ⟨16432, by norm_num⟩, p := 180137, hp := Block16384.hp180137, r := 67349, t := 70668, hrt := by decide, hc1 := Block16384.hc1180137, hpExp := Block16384.hpExp180137, ht := by decide },
  { original := ⟨16433, by norm_num⟩, p := 180161, hp := Block16384.hp180161, r := 45779, t := 104322, hrt := by decide, hc1 := Block16384.hc1180161, hpExp := Block16384.hpExp180161, ht := by decide },
  { original := ⟨16434, by norm_num⟩, p := 180161, hp := Block16384.hp180161, r := 104675, t := 29304, hrt := by decide, hc1 := Block16384.hc1180161, hpExp := Block16384.hpExp180161, ht := by decide },
  { original := ⟨16435, by norm_num⟩, p := 180161, hp := Block16384.hp180161, r := 162589, t := 46535, hrt := by decide, hc1 := Block16384.hc1180161, hpExp := Block16384.hpExp180161, ht := by decide },
  { original := ⟨16436, by norm_num⟩, p := 180179, hp := Block16384.hp180179, r := 421, t := 103790, hrt := by decide, hc1 := Block16384.hc1180179, hpExp := Block16384.hpExp180179, ht := by decide },
  { original := ⟨16437, by norm_num⟩, p := 180179, hp := Block16384.hp180179, r := 173057, t := 165455, hrt := by decide, hc1 := Block16384.hc1180179, hpExp := Block16384.hpExp180179, ht := by decide },
  { original := ⟨16438, by norm_num⟩, p := 180179, hp := Block16384.hp180179, r := 176003, t := 91113, hrt := by decide, hc1 := Block16384.hc1180179, hpExp := Block16384.hpExp180179, ht := by decide },
  { original := ⟨16439, by norm_num⟩, p := 180211, hp := Block16384.hp180211, r := 133570, t := 81051, hrt := by decide, hc1 := Block16384.hc1180211, hpExp := Block16384.hpExp180211, ht := by decide },
  { original := ⟨16440, by norm_num⟩, p := 180221, hp := Block16384.hp180221, r := 65327, t := 151674, hrt := by decide, hc1 := Block16384.hc1180221, hpExp := Block16384.hpExp180221, ht := by decide },
  { original := ⟨16441, by norm_num⟩, p := 180233, hp := Block16384.hp180233, r := 103163, t := 91876, hrt := by decide, hc1 := Block16384.hc1180233, hpExp := Block16384.hpExp180233, ht := by decide },
  { original := ⟨16442, by norm_num⟩, p := 180241, hp := Block16384.hp180241, r := 54570, t := 111675, hrt := by decide, hc1 := Block16384.hc1180241, hpExp := Block16384.hpExp180241, ht := by decide },
  { original := ⟨16443, by norm_num⟩, p := 180247, hp := Block16384.hp180247, r := 62102, t := 147064, hrt := by decide, hc1 := Block16384.hc1180247, hpExp := Block16384.hpExp180247, ht := by decide },
  { original := ⟨16444, by norm_num⟩, p := 180259, hp := Block16384.hp180259, r := 143774, t := 18067, hrt := by decide, hc1 := Block16384.hc1180259, hpExp := Block16384.hpExp180259, ht := by decide },
  { original := ⟨16445, by norm_num⟩, p := 180263, hp := Block16384.hp180263, r := 169301, t := 9704, hrt := by decide, hc1 := Block16384.hc1180263, hpExp := Block16384.hpExp180263, ht := by decide },
  { original := ⟨16446, by norm_num⟩, p := 180281, hp := Block16384.hp180281, r := 80127, t := 142448, hrt := by decide, hc1 := Block16384.hc1180281, hpExp := Block16384.hpExp180281, ht := by decide },
  { original := ⟨16447, by norm_num⟩, p := 180287, hp := Block16384.hp180287, r := 51303, t := 29737, hrt := by decide, hc1 := Block16384.hc1180287, hpExp := Block16384.hpExp180287, ht := by decide },
  { original := ⟨16448, by norm_num⟩, p := 180289, hp := Block16384.hp180289, r := 65477, t := 164866, hrt := by decide, hc1 := Block16384.hc1180289, hpExp := Block16384.hpExp180289, ht := by decide },
  { original := ⟨16449, by norm_num⟩, p := 180307, hp := Block16384.hp180307, r := 103153, t := 129671, hrt := by decide, hc1 := Block16384.hc1180307, hpExp := Block16384.hpExp180307, ht := by decide },
  { original := ⟨16450, by norm_num⟩, p := 180311, hp := Block16384.hp180311, r := 24880, t := 84350, hrt := by decide, hc1 := Block16384.hc1180311, hpExp := Block16384.hpExp180311, ht := by decide },
  { original := ⟨16451, by norm_num⟩, p := 180317, hp := Block16384.hp180317, r := 31003, t := 121702, hrt := by decide, hc1 := Block16384.hc1180317, hpExp := Block16384.hpExp180317, ht := by decide },
  { original := ⟨16452, by norm_num⟩, p := 180317, hp := Block16384.hp180317, r := 50202, t := 111269, hrt := by decide, hc1 := Block16384.hc1180317, hpExp := Block16384.hpExp180317, ht := by decide },
  { original := ⟨16453, by norm_num⟩, p := 180317, hp := Block16384.hp180317, r := 99001, t := 127663, hrt := by decide, hc1 := Block16384.hc1180317, hpExp := Block16384.hpExp180317, ht := by decide },
  { original := ⟨16454, by norm_num⟩, p := 180337, hp := Block16384.hp180337, r := 175696, t := 129084, hrt := by decide, hc1 := Block16384.hc1180337, hpExp := Block16384.hpExp180337, ht := by decide },
  { original := ⟨16455, by norm_num⟩, p := 180347, hp := Block16384.hp180347, r := 152132, t := 111438, hrt := by decide, hc1 := Block16384.hc1180347, hpExp := Block16384.hpExp180347, ht := by decide },
  { original := ⟨16456, by norm_num⟩, p := 180371, hp := Block16384.hp180371, r := 57610, t := 2336, hrt := by decide, hc1 := Block16384.hc1180371, hpExp := Block16384.hpExp180371, ht := by decide },
  { original := ⟨16457, by norm_num⟩, p := 180419, hp := Block16384.hp180419, r := 179681, t := 159779, hrt := by decide, hc1 := Block16384.hc1180419, hpExp := Block16384.hpExp180419, ht := by decide },
  { original := ⟨16458, by norm_num⟩, p := 180437, hp := Block16384.hp180437, r := 115510, t := 145471, hrt := by decide, hc1 := Block16384.hc1180437, hpExp := Block16384.hpExp180437, ht := by decide },
  { original := ⟨16459, by norm_num⟩, p := 180463, hp := Block16384.hp180463, r := 124613, t := 88054, hrt := by decide, hc1 := Block16384.hc1180463, hpExp := Block16384.hpExp180463, ht := by decide },
  { original := ⟨16460, by norm_num⟩, p := 180473, hp := Block16384.hp180473, r := 139402, t := 8470, hrt := by decide, hc1 := Block16384.hc1180473, hpExp := Block16384.hpExp180473, ht := by decide },
  { original := ⟨16461, by norm_num⟩, p := 180491, hp := Block16384.hp180491, r := 170478, t := 157169, hrt := by decide, hc1 := Block16384.hc1180491, hpExp := Block16384.hpExp180491, ht := by decide },
  { original := ⟨16462, by norm_num⟩, p := 180503, hp := Block16384.hp180503, r := 171574, t := 73222, hrt := by decide, hc1 := Block16384.hc1180503, hpExp := Block16384.hpExp180503, ht := by decide },
  { original := ⟨16463, by norm_num⟩, p := 180533, hp := Block16384.hp180533, r := 3903, t := 151726, hrt := by decide, hc1 := Block16384.hc1180533, hpExp := Block16384.hpExp180533, ht := by decide },
  { original := ⟨16464, by norm_num⟩, p := 180533, hp := Block16384.hp180533, r := 41592, t := 116723, hrt := by decide, hc1 := Block16384.hc1180533, hpExp := Block16384.hpExp180533, ht := by decide },
  { original := ⟨16465, by norm_num⟩, p := 180533, hp := Block16384.hp180533, r := 134886, t := 92617, hrt := by decide, hc1 := Block16384.hc1180533, hpExp := Block16384.hpExp180533, ht := by decide },
  { original := ⟨16466, by norm_num⟩, p := 180541, hp := Block16384.hp180541, r := 22532, t := 162839, hrt := by decide, hc1 := Block16384.hc1180541, hpExp := Block16384.hpExp180541, ht := by decide },
  { original := ⟨16467, by norm_num⟩, p := 180569, hp := Block16384.hp180569, r := 1224, t := 123382, hrt := by decide, hc1 := Block16384.hc1180569, hpExp := Block16384.hpExp180569, ht := by decide },
  { original := ⟨16468, by norm_num⟩, p := 180569, hp := Block16384.hp180569, r := 148172, t := 111118, hrt := by decide, hc1 := Block16384.hc1180569, hpExp := Block16384.hpExp180569, ht := by decide },
  { original := ⟨16469, by norm_num⟩, p := 180569, hp := Block16384.hp180569, r := 158563, t := 126638, hrt := by decide, hc1 := Block16384.hc1180569, hpExp := Block16384.hpExp180569, ht := by decide },
  { original := ⟨16470, by norm_num⟩, p := 180617, hp := Block16384.hp180617, r := 25756, t := 65757, hrt := by decide, hc1 := Block16384.hc1180617, hpExp := Block16384.hpExp180617, ht := by decide },
  { original := ⟨16471, by norm_num⟩, p := 180617, hp := Block16384.hp180617, r := 62184, t := 15275, hrt := by decide, hc1 := Block16384.hc1180617, hpExp := Block16384.hpExp180617, ht := by decide },
  { original := ⟨16472, by norm_num⟩, p := 180617, hp := Block16384.hp180617, r := 143744, t := 99585, hrt := by decide, hc1 := Block16384.hc1180617, hpExp := Block16384.hpExp180617, ht := by decide },
  { original := ⟨16473, by norm_num⟩, p := 180623, hp := Block16384.hp180623, r := 23443, t := 151655, hrt := by decide, hc1 := Block16384.hc1180623, hpExp := Block16384.hpExp180623, ht := by decide },
  { original := ⟨16474, by norm_num⟩, p := 180623, hp := Block16384.hp180623, r := 64946, t := 41610, hrt := by decide, hc1 := Block16384.hc1180623, hpExp := Block16384.hpExp180623, ht := by decide },
  { original := ⟨16475, by norm_num⟩, p := 180623, hp := Block16384.hp180623, r := 167693, t := 167981, hrt := by decide, hc1 := Block16384.hc1180623, hpExp := Block16384.hpExp180623, ht := by decide },
  { original := ⟨16476, by norm_num⟩, p := 180647, hp := Block16384.hp180647, r := 118422, t := 99990, hrt := by decide, hc1 := Block16384.hc1180647, hpExp := Block16384.hpExp180647, ht := by decide },
  { original := ⟨16477, by norm_num⟩, p := 180731, hp := Block16384.hp180731, r := 64285, t := 121975, hrt := by decide, hc1 := Block16384.hc1180731, hpExp := Block16384.hpExp180731, ht := by decide },
  { original := ⟨16478, by norm_num⟩, p := 180751, hp := Block16384.hp180751, r := 137175, t := 10329, hrt := by decide, hc1 := Block16384.hc1180751, hpExp := Block16384.hpExp180751, ht := by decide },
  { original := ⟨16479, by norm_num⟩, p := 180773, hp := Block16384.hp180773, r := 117270, t := 50596, hrt := by decide, hc1 := Block16384.hc1180773, hpExp := Block16384.hpExp180773, ht := by decide },
  { original := ⟨16480, by norm_num⟩, p := 180779, hp := Block16384.hp180779, r := 2833, t := 127492, hrt := by decide, hc1 := Block16384.hc1180779, hpExp := Block16384.hpExp180779, ht := by decide },
  { original := ⟨16481, by norm_num⟩, p := 180779, hp := Block16384.hp180779, r := 25187, t := 95957, hrt := by decide, hc1 := Block16384.hc1180779, hpExp := Block16384.hpExp180779, ht := by decide },
  { original := ⟨16482, by norm_num⟩, p := 180779, hp := Block16384.hp180779, r := 146603, t := 138109, hrt := by decide, hc1 := Block16384.hc1180779, hpExp := Block16384.hpExp180779, ht := by decide },
  { original := ⟨16483, by norm_num⟩, p := 180793, hp := Block16384.hp180793, r := 26153, t := 34158, hrt := by decide, hc1 := Block16384.hc1180793, hpExp := Block16384.hpExp180793, ht := by decide },
  { original := ⟨16484, by norm_num⟩, p := 180793, hp := Block16384.hp180793, r := 53155, t := 137546, hrt := by decide, hc1 := Block16384.hc1180793, hpExp := Block16384.hpExp180793, ht := by decide },
  { original := ⟨16485, by norm_num⟩, p := 180793, hp := Block16384.hp180793, r := 126209, t := 9089, hrt := by decide, hc1 := Block16384.hc1180793, hpExp := Block16384.hpExp180793, ht := by decide },
  { original := ⟨16486, by norm_num⟩, p := 180799, hp := Block16384.hp180799, r := 80066, t := 106132, hrt := by decide, hc1 := Block16384.hc1180799, hpExp := Block16384.hpExp180799, ht := by decide },
  { original := ⟨16487, by norm_num⟩, p := 180847, hp := Block16384.hp180847, r := 48898, t := 10542, hrt := by decide, hc1 := Block16384.hc1180847, hpExp := Block16384.hpExp180847, ht := by decide },
  { original := ⟨16488, by norm_num⟩, p := 180949, hp := Block16384.hp180949, r := 50533, t := 19112, hrt := by decide, hc1 := Block16384.hc1180949, hpExp := Block16384.hpExp180949, ht := by decide },
  { original := ⟨16489, by norm_num⟩, p := 180959, hp := Block16384.hp180959, r := 104674, t := 82546, hrt := by decide, hc1 := Block16384.hc1180959, hpExp := Block16384.hpExp180959, ht := by decide },
  { original := ⟨16490, by norm_num⟩, p := 181001, hp := Block16384.hp181001, r := 55812, t := 114636, hrt := by decide, hc1 := Block16384.hc1181001, hpExp := Block16384.hpExp181001, ht := by decide },
  { original := ⟨16491, by norm_num⟩, p := 181003, hp := Block16384.hp181003, r := 178864, t := 88707, hrt := by decide, hc1 := Block16384.hc1181003, hpExp := Block16384.hpExp181003, ht := by decide },
  { original := ⟨16492, by norm_num⟩, p := 181019, hp := Block16384.hp181019, r := 89969, t := 13496, hrt := by decide, hc1 := Block16384.hc1181019, hpExp := Block16384.hpExp181019, ht := by decide },
  { original := ⟨16493, by norm_num⟩, p := 181031, hp := Block16384.hp181031, r := 70647, t := 171395, hrt := by decide, hc1 := Block16384.hc1181031, hpExp := Block16384.hpExp181031, ht := by decide },
  { original := ⟨16494, by norm_num⟩, p := 181039, hp := Block16384.hp181039, r := 53752, t := 136263, hrt := by decide, hc1 := Block16384.hc1181039, hpExp := Block16384.hpExp181039, ht := by decide },
  { original := ⟨16495, by norm_num⟩, p := 181063, hp := Block16384.hp181063, r := 4647, t := 132554, hrt := by decide, hc1 := Block16384.hc1181063, hpExp := Block16384.hpExp181063, ht := by decide },
  { original := ⟨16496, by norm_num⟩, p := 181123, hp := Block16384.hp181123, r := 113140, t := 150800, hrt := by decide, hc1 := Block16384.hc1181123, hpExp := Block16384.hpExp181123, ht := by decide },
  { original := ⟨16497, by norm_num⟩, p := 181157, hp := Block16384.hp181157, r := 87252, t := 42795, hrt := by decide, hc1 := Block16384.hc1181157, hpExp := Block16384.hpExp181157, ht := by decide },
  { original := ⟨16498, by norm_num⟩, p := 181193, hp := Block16384.hp181193, r := 119045, t := 56259, hrt := by decide, hc1 := Block16384.hc1181193, hpExp := Block16384.hpExp181193, ht := by decide },
  { original := ⟨16499, by norm_num⟩, p := 181193, hp := Block16384.hp181193, r := 125378, t := 126368, hrt := by decide, hc1 := Block16384.hc1181193, hpExp := Block16384.hpExp181193, ht := by decide },
  { original := ⟨16500, by norm_num⟩, p := 181193, hp := Block16384.hp181193, r := 161682, t := 179759, hrt := by decide, hc1 := Block16384.hc1181193, hpExp := Block16384.hpExp181193, ht := by decide },
  { original := ⟨16501, by norm_num⟩, p := 181211, hp := Block16384.hp181211, r := 14803, t := 158231, hrt := by decide, hc1 := Block16384.hc1181211, hpExp := Block16384.hpExp181211, ht := by decide },
  { original := ⟨16502, by norm_num⟩, p := 181211, hp := Block16384.hp181211, r := 96195, t := 75832, hrt := by decide, hc1 := Block16384.hc1181211, hpExp := Block16384.hpExp181211, ht := by decide },
  { original := ⟨16503, by norm_num⟩, p := 181211, hp := Block16384.hp181211, r := 130395, t := 128359, hrt := by decide, hc1 := Block16384.hc1181211, hpExp := Block16384.hpExp181211, ht := by decide },
  { original := ⟨16504, by norm_num⟩, p := 181213, hp := Block16384.hp181213, r := 32198, t := 12761, hrt := by decide, hc1 := Block16384.hc1181213, hpExp := Block16384.hpExp181213, ht := by decide },
  { original := ⟨16505, by norm_num⟩, p := 181243, hp := Block16384.hp181243, r := 28091, t := 122011, hrt := by decide, hc1 := Block16384.hc1181243, hpExp := Block16384.hpExp181243, ht := by decide },
  { original := ⟨16506, by norm_num⟩, p := 181243, hp := Block16384.hp181243, r := 97398, t := 173491, hrt := by decide, hc1 := Block16384.hc1181243, hpExp := Block16384.hpExp181243, ht := by decide },
  { original := ⟨16507, by norm_num⟩, p := 181243, hp := Block16384.hp181243, r := 146810, t := 66984, hrt := by decide, hc1 := Block16384.hc1181243, hpExp := Block16384.hpExp181243, ht := by decide },
  { original := ⟨16508, by norm_num⟩, p := 181253, hp := Block16384.hp181253, r := 20125, t := 153559, hrt := by decide, hc1 := Block16384.hc1181253, hpExp := Block16384.hpExp181253, ht := by decide },
  { original := ⟨16509, by norm_num⟩, p := 181273, hp := Block16384.hp181273, r := 122927, t := 84842, hrt := by decide, hc1 := Block16384.hc1181273, hpExp := Block16384.hpExp181273, ht := by decide },
  { original := ⟨16510, by norm_num⟩, p := 181277, hp := Block16384.hp181277, r := 7146, t := 119628, hrt := by decide, hc1 := Block16384.hc1181277, hpExp := Block16384.hpExp181277, ht := by decide },
  { original := ⟨16511, by norm_num⟩, p := 181301, hp := Block16384.hp181301, r := 36923, t := 39597, hrt := by decide, hc1 := Block16384.hc1181301, hpExp := Block16384.hpExp181301, ht := by decide },
  { original := ⟨16512, by norm_num⟩, p := 181301, hp := Block16384.hp181301, r := 118773, t := 37001, hrt := by decide, hc1 := Block16384.hc1181301, hpExp := Block16384.hpExp181301, ht := by decide },
  { original := ⟨16513, by norm_num⟩, p := 181301, hp := Block16384.hp181301, r := 120401, t := 104703, hrt := by decide, hc1 := Block16384.hc1181301, hpExp := Block16384.hpExp181301, ht := by decide },
  { original := ⟨16514, by norm_num⟩, p := 181361, hp := Block16384.hp181361, r := 35317, t := 177201, hrt := by decide, hc1 := Block16384.hc1181361, hpExp := Block16384.hpExp181361, ht := by decide },
  { original := ⟨16515, by norm_num⟩, p := 181361, hp := Block16384.hp181361, r := 106330, t := 15748, hrt := by decide, hc1 := Block16384.hc1181361, hpExp := Block16384.hpExp181361, ht := by decide },
  { original := ⟨16516, by norm_num⟩, p := 181361, hp := Block16384.hp181361, r := 126230, t := 169773, hrt := by decide, hc1 := Block16384.hc1181361, hpExp := Block16384.hpExp181361, ht := by decide },
  { original := ⟨16517, by norm_num⟩, p := 181387, hp := Block16384.hp181387, r := 170290, t := 66369, hrt := by decide, hc1 := Block16384.hc1181387, hpExp := Block16384.hpExp181387, ht := by decide },
  { original := ⟨16518, by norm_num⟩, p := 181397, hp := Block16384.hp181397, r := 65725, t := 31755, hrt := by decide, hc1 := Block16384.hc1181397, hpExp := Block16384.hpExp181397, ht := by decide },
  { original := ⟨16519, by norm_num⟩, p := 181399, hp := Block16384.hp181399, r := 60298, t := 95405, hrt := by decide, hc1 := Block16384.hc1181399, hpExp := Block16384.hpExp181399, ht := by decide },
  { original := ⟨16520, by norm_num⟩, p := 181409, hp := Block16384.hp181409, r := 46547, t := 24749, hrt := by decide, hc1 := Block16384.hc1181409, hpExp := Block16384.hpExp181409, ht := by decide },
  { original := ⟨16521, by norm_num⟩, p := 181459, hp := Block16384.hp181459, r := 47757, t := 57134, hrt := by decide, hc1 := Block16384.hc1181459, hpExp := Block16384.hpExp181459, ht := by decide },
  { original := ⟨16522, by norm_num⟩, p := 181459, hp := Block16384.hp181459, r := 129236, t := 53130, hrt := by decide, hc1 := Block16384.hc1181459, hpExp := Block16384.hpExp181459, ht := by decide },
  { original := ⟨16523, by norm_num⟩, p := 181459, hp := Block16384.hp181459, r := 153048, t := 71195, hrt := by decide, hc1 := Block16384.hc1181459, hpExp := Block16384.hpExp181459, ht := by decide },
  { original := ⟨16524, by norm_num⟩, p := 181513, hp := Block16384.hp181513, r := 77530, t := 3567, hrt := by decide, hc1 := Block16384.hc1181513, hpExp := Block16384.hpExp181513, ht := by decide },
  { original := ⟨16525, by norm_num⟩, p := 181523, hp := Block16384.hp181523, r := 91953, t := 81260, hrt := by decide, hc1 := Block16384.hc1181523, hpExp := Block16384.hpExp181523, ht := by decide },
  { original := ⟨16526, by norm_num⟩, p := 181523, hp := Block16384.hp181523, r := 99582, t := 33161, hrt := by decide, hc1 := Block16384.hc1181523, hpExp := Block16384.hpExp181523, ht := by decide },
  { original := ⟨16527, by norm_num⟩, p := 181523, hp := Block16384.hp181523, r := 170621, t := 67102, hrt := by decide, hc1 := Block16384.hc1181523, hpExp := Block16384.hpExp181523, ht := by decide },
  { original := ⟨16528, by norm_num⟩, p := 181549, hp := Block16384.hp181549, r := 21062, t := 39137, hrt := by decide, hc1 := Block16384.hc1181549, hpExp := Block16384.hpExp181549, ht := by decide },
  { original := ⟨16529, by norm_num⟩, p := 181553, hp := Block16384.hp181553, r := 53127, t := 163549, hrt := by decide, hc1 := Block16384.hc1181553, hpExp := Block16384.hpExp181553, ht := by decide },
  { original := ⟨16530, by norm_num⟩, p := 181603, hp := Block16384.hp181603, r := 96022, t := 151052, hrt := by decide, hc1 := Block16384.hc1181603, hpExp := Block16384.hpExp181603, ht := by decide },
  { original := ⟨16531, by norm_num⟩, p := 181609, hp := Block16384.hp181609, r := 7289, t := 138252, hrt := by decide, hc1 := Block16384.hc1181609, hpExp := Block16384.hpExp181609, ht := by decide },
  { original := ⟨16532, by norm_num⟩, p := 181609, hp := Block16384.hp181609, r := 139594, t := 173300, hrt := by decide, hc1 := Block16384.hc1181609, hpExp := Block16384.hpExp181609, ht := by decide },
  { original := ⟨16533, by norm_num⟩, p := 181609, hp := Block16384.hp181609, r := 151438, t := 51666, hrt := by decide, hc1 := Block16384.hc1181609, hpExp := Block16384.hpExp181609, ht := by decide },
  { original := ⟨16534, by norm_num⟩, p := 181619, hp := Block16384.hp181619, r := 160984, t := 117662, hrt := by decide, hc1 := Block16384.hc1181619, hpExp := Block16384.hpExp181619, ht := by decide },
  { original := ⟨16535, by norm_num⟩, p := 181639, hp := Block16384.hp181639, r := 176587, t := 52006, hrt := by decide, hc1 := Block16384.hc1181639, hpExp := Block16384.hpExp181639, ht := by decide },
  { original := ⟨16536, by norm_num⟩, p := 181667, hp := Block16384.hp181667, r := 48512, t := 34457, hrt := by decide, hc1 := Block16384.hc1181667, hpExp := Block16384.hpExp181667, ht := by decide },
  { original := ⟨16537, by norm_num⟩, p := 181669, hp := Block16384.hp181669, r := 75543, t := 93696, hrt := by decide, hc1 := Block16384.hc1181669, hpExp := Block16384.hpExp181669, ht := by decide },
  { original := ⟨16538, by norm_num⟩, p := 181669, hp := Block16384.hp181669, r := 79108, t := 45381, hrt := by decide, hc1 := Block16384.hc1181669, hpExp := Block16384.hpExp181669, ht := by decide },
  { original := ⟨16539, by norm_num⟩, p := 181669, hp := Block16384.hp181669, r := 127067, t := 42592, hrt := by decide, hc1 := Block16384.hc1181669, hpExp := Block16384.hpExp181669, ht := by decide },
  { original := ⟨16540, by norm_num⟩, p := 181693, hp := Block16384.hp181693, r := 105690, t := 87031, hrt := by decide, hc1 := Block16384.hc1181693, hpExp := Block16384.hpExp181693, ht := by decide },
  { original := ⟨16541, by norm_num⟩, p := 181717, hp := Block16384.hp181717, r := 57288, t := 129273, hrt := by decide, hc1 := Block16384.hc1181717, hpExp := Block16384.hpExp181717, ht := by decide },
  { original := ⟨16542, by norm_num⟩, p := 181721, hp := Block16384.hp181721, r := 108519, t := 21618, hrt := by decide, hc1 := Block16384.hc1181721, hpExp := Block16384.hpExp181721, ht := by decide },
  { original := ⟨16543, by norm_num⟩, p := 181721, hp := Block16384.hp181721, r := 137511, t := 158813, hrt := by decide, hc1 := Block16384.hc1181721, hpExp := Block16384.hpExp181721, ht := by decide },
  { original := ⟨16544, by norm_num⟩, p := 181721, hp := Block16384.hp181721, r := 170485, t := 1290, hrt := by decide, hc1 := Block16384.hc1181721, hpExp := Block16384.hpExp181721, ht := by decide },
  { original := ⟨16545, by norm_num⟩, p := 181739, hp := Block16384.hp181739, r := 117249, t := 83793, hrt := by decide, hc1 := Block16384.hc1181739, hpExp := Block16384.hpExp181739, ht := by decide },
  { original := ⟨16546, by norm_num⟩, p := 181751, hp := Block16384.hp181751, r := 13359, t := 83307, hrt := by decide, hc1 := Block16384.hc1181751, hpExp := Block16384.hpExp181751, ht := by decide },
  { original := ⟨16547, by norm_num⟩, p := 181751, hp := Block16384.hp181751, r := 54991, t := 42127, hrt := by decide, hc1 := Block16384.hc1181751, hpExp := Block16384.hpExp181751, ht := by decide },
  { original := ⟨16548, by norm_num⟩, p := 181751, hp := Block16384.hp181751, r := 175171, t := 56317, hrt := by decide, hc1 := Block16384.hc1181751, hpExp := Block16384.hpExp181751, ht := by decide },
  { original := ⟨16549, by norm_num⟩, p := 181757, hp := Block16384.hp181757, r := 77360, t := 116676, hrt := by decide, hc1 := Block16384.hc1181757, hpExp := Block16384.hpExp181757, ht := by decide },
  { original := ⟨16550, by norm_num⟩, p := 181757, hp := Block16384.hp181757, r := 113179, t := 66892, hrt := by decide, hc1 := Block16384.hc1181757, hpExp := Block16384.hpExp181757, ht := by decide },
  { original := ⟨16551, by norm_num⟩, p := 181757, hp := Block16384.hp181757, r := 152413, t := 179946, hrt := by decide, hc1 := Block16384.hc1181757, hpExp := Block16384.hpExp181757, ht := by decide },
  { original := ⟨16552, by norm_num⟩, p := 181813, hp := Block16384.hp181813, r := 103682, t := 63565, hrt := by decide, hc1 := Block16384.hc1181813, hpExp := Block16384.hpExp181813, ht := by decide },
  { original := ⟨16553, by norm_num⟩, p := 181813, hp := Block16384.hp181813, r := 123840, t := 44696, hrt := by decide, hc1 := Block16384.hc1181813, hpExp := Block16384.hpExp181813, ht := by decide },
  { original := ⟨16554, by norm_num⟩, p := 181813, hp := Block16384.hp181813, r := 145459, t := 73552, hrt := by decide, hc1 := Block16384.hc1181813, hpExp := Block16384.hpExp181813, ht := by decide },
  { original := ⟨16555, by norm_num⟩, p := 181871, hp := Block16384.hp181871, r := 123795, t := 127358, hrt := by decide, hc1 := Block16384.hc1181871, hpExp := Block16384.hpExp181871, ht := by decide },
  { original := ⟨16556, by norm_num⟩, p := 181873, hp := Block16384.hp181873, r := 59235, t := 44102, hrt := by decide, hc1 := Block16384.hc1181873, hpExp := Block16384.hpExp181873, ht := by decide },
  { original := ⟨16557, by norm_num⟩, p := 181889, hp := Block16384.hp181889, r := 152169, t := 65062, hrt := by decide, hc1 := Block16384.hc1181889, hpExp := Block16384.hpExp181889, ht := by decide },
  { original := ⟨16558, by norm_num⟩, p := 181891, hp := Block16384.hp181891, r := 58934, t := 110845, hrt := by decide, hc1 := Block16384.hc1181891, hpExp := Block16384.hpExp181891, ht := by decide },
  { original := ⟨16559, by norm_num⟩, p := 181903, hp := Block16384.hp181903, r := 89080, t := 18721, hrt := by decide, hc1 := Block16384.hc1181903, hpExp := Block16384.hpExp181903, ht := by decide },
  { original := ⟨16560, by norm_num⟩, p := 181913, hp := Block16384.hp181913, r := 152925, t := 92095, hrt := by decide, hc1 := Block16384.hc1181913, hpExp := Block16384.hpExp181913, ht := by decide },
  { original := ⟨16561, by norm_num⟩, p := 181927, hp := Block16384.hp181927, r := 144238, t := 172492, hrt := by decide, hc1 := Block16384.hc1181927, hpExp := Block16384.hpExp181927, ht := by decide },
  { original := ⟨16562, by norm_num⟩, p := 181931, hp := Block16384.hp181931, r := 93157, t := 177221, hrt := by decide, hc1 := Block16384.hc1181931, hpExp := Block16384.hpExp181931, ht := by decide },
  { original := ⟨16563, by norm_num⟩, p := 181943, hp := Block16384.hp181943, r := 40878, t := 177713, hrt := by decide, hc1 := Block16384.hc1181943, hpExp := Block16384.hpExp181943, ht := by decide },
  { original := ⟨16564, by norm_num⟩, p := 181957, hp := Block16384.hp181957, r := 98775, t := 48518, hrt := by decide, hc1 := Block16384.hc1181957, hpExp := Block16384.hpExp181957, ht := by decide },
  { original := ⟨16565, by norm_num⟩, p := 181967, hp := Block16384.hp181967, r := 73983, t := 8827, hrt := by decide, hc1 := Block16384.hc1181967, hpExp := Block16384.hpExp181967, ht := by decide },
  { original := ⟨16566, by norm_num⟩, p := 181981, hp := Block16384.hp181981, r := 2022, t := 147101, hrt := by decide, hc1 := Block16384.hc1181981, hpExp := Block16384.hpExp181981, ht := by decide },
  { original := ⟨16567, by norm_num⟩, p := 181997, hp := Block16384.hp181997, r := 133193, t := 104567, hrt := by decide, hc1 := Block16384.hc1181997, hpExp := Block16384.hpExp181997, ht := by decide },
  { original := ⟨16568, by norm_num⟩, p := 182009, hp := Block16384.hp182009, r := 158320, t := 6692, hrt := by decide, hc1 := Block16384.hc1182009, hpExp := Block16384.hpExp182009, ht := by decide },
  { original := ⟨16569, by norm_num⟩, p := 182011, hp := Block16384.hp182011, r := 108864, t := 100196, hrt := by decide, hc1 := Block16384.hc1182011, hpExp := Block16384.hpExp182011, ht := by decide },
  { original := ⟨16570, by norm_num⟩, p := 182047, hp := Block16384.hp182047, r := 152347, t := 82411, hrt := by decide, hc1 := Block16384.hc1182047, hpExp := Block16384.hpExp182047, ht := by decide },
  { original := ⟨16571, by norm_num⟩, p := 182057, hp := Block16384.hp182057, r := 14394, t := 23627, hrt := by decide, hc1 := Block16384.hc1182057, hpExp := Block16384.hpExp182057, ht := by decide },
  { original := ⟨16572, by norm_num⟩, p := 182057, hp := Block16384.hp182057, r := 115009, t := 181671, hrt := by decide, hc1 := Block16384.hc1182057, hpExp := Block16384.hpExp182057, ht := by decide },
  { original := ⟨16573, by norm_num⟩, p := 182057, hp := Block16384.hp182057, r := 169710, t := 158816, hrt := by decide, hc1 := Block16384.hc1182057, hpExp := Block16384.hpExp182057, ht := by decide },
  { original := ⟨16574, by norm_num⟩, p := 182059, hp := Block16384.hp182059, r := 86906, t := 164446, hrt := by decide, hc1 := Block16384.hc1182059, hpExp := Block16384.hpExp182059, ht := by decide },
  { original := ⟨16575, by norm_num⟩, p := 182059, hp := Block16384.hp182059, r := 104241, t := 112873, hrt := by decide, hc1 := Block16384.hc1182059, hpExp := Block16384.hpExp182059, ht := by decide },
  { original := ⟨16576, by norm_num⟩, p := 182059, hp := Block16384.hp182059, r := 174574, t := 86799, hrt := by decide, hc1 := Block16384.hc1182059, hpExp := Block16384.hpExp182059, ht := by decide },
  { original := ⟨16577, by norm_num⟩, p := 182089, hp := Block16384.hp182089, r := 172879, t := 3608, hrt := by decide, hc1 := Block16384.hc1182089, hpExp := Block16384.hpExp182089, ht := by decide },
  { original := ⟨16578, by norm_num⟩, p := 182107, hp := Block16384.hp182107, r := 173213, t := 180439, hrt := by decide, hc1 := Block16384.hc1182107, hpExp := Block16384.hpExp182107, ht := by decide },
  { original := ⟨16579, by norm_num⟩, p := 182111, hp := Block16384.hp182111, r := 30517, t := 53776, hrt := by decide, hc1 := Block16384.hc1182111, hpExp := Block16384.hpExp182111, ht := by decide },
  { original := ⟨16580, by norm_num⟩, p := 182123, hp := Block16384.hp182123, r := 113116, t := 54302, hrt := by decide, hc1 := Block16384.hc1182123, hpExp := Block16384.hpExp182123, ht := by decide },
  { original := ⟨16581, by norm_num⟩, p := 182129, hp := Block16384.hp182129, r := 2828, t := 100905, hrt := by decide, hc1 := Block16384.hc1182129, hpExp := Block16384.hpExp182129, ht := by decide },
  { original := ⟨16582, by norm_num⟩, p := 182131, hp := Block16384.hp182131, r := 42667, t := 75860, hrt := by decide, hc1 := Block16384.hc1182131, hpExp := Block16384.hpExp182131, ht := by decide },
  { original := ⟨16583, by norm_num⟩, p := 182159, hp := Block16384.hp182159, r := 91183, t := 128240, hrt := by decide, hc1 := Block16384.hc1182159, hpExp := Block16384.hpExp182159, ht := by decide },
  { original := ⟨16584, by norm_num⟩, p := 182177, hp := Block16384.hp182177, r := 44145, t := 27776, hrt := by decide, hc1 := Block16384.hc1182177, hpExp := Block16384.hpExp182177, ht := by decide },
  { original := ⟨16585, by norm_num⟩, p := 182177, hp := Block16384.hp182177, r := 106826, t := 71830, hrt := by decide, hc1 := Block16384.hc1182177, hpExp := Block16384.hpExp182177, ht := by decide },
  { original := ⟨16586, by norm_num⟩, p := 182177, hp := Block16384.hp182177, r := 174383, t := 82571, hrt := by decide, hc1 := Block16384.hc1182177, hpExp := Block16384.hpExp182177, ht := by decide },
  { original := ⟨16587, by norm_num⟩, p := 182179, hp := Block16384.hp182179, r := 134358, t := 127804, hrt := by decide, hc1 := Block16384.hc1182179, hpExp := Block16384.hpExp182179, ht := by decide },
  { original := ⟨16588, by norm_num⟩, p := 182209, hp := Block16384.hp182209, r := 118472, t := 134530, hrt := by decide, hc1 := Block16384.hc1182209, hpExp := Block16384.hpExp182209, ht := by decide },
  { original := ⟨16589, by norm_num⟩, p := 182233, hp := Block16384.hp182233, r := 109921, t := 171923, hrt := by decide, hc1 := Block16384.hc1182233, hpExp := Block16384.hpExp182233, ht := by decide },
  { original := ⟨16590, by norm_num⟩, p := 182239, hp := Block16384.hp182239, r := 36657, t := 85433, hrt := by decide, hc1 := Block16384.hc1182239, hpExp := Block16384.hpExp182239, ht := by decide },
  { original := ⟨16591, by norm_num⟩, p := 182243, hp := Block16384.hp182243, r := 57443, t := 118531, hrt := by decide, hc1 := Block16384.hc1182243, hpExp := Block16384.hpExp182243, ht := by decide },
  { original := ⟨16592, by norm_num⟩, p := 182261, hp := Block16384.hp182261, r := 45182, t := 161554, hrt := by decide, hc1 := Block16384.hc1182261, hpExp := Block16384.hpExp182261, ht := by decide },
  { original := ⟨16593, by norm_num⟩, p := 182309, hp := Block16384.hp182309, r := 43997, t := 103418, hrt := by decide, hc1 := Block16384.hc1182309, hpExp := Block16384.hpExp182309, ht := by decide },
  { original := ⟨16594, by norm_num⟩, p := 182387, hp := Block16384.hp182387, r := 173926, t := 175926, hrt := by decide, hc1 := Block16384.hc1182387, hpExp := Block16384.hpExp182387, ht := by decide },
  { original := ⟨16595, by norm_num⟩, p := 182389, hp := Block16384.hp182389, r := 105532, t := 84418, hrt := by decide, hc1 := Block16384.hc1182389, hpExp := Block16384.hpExp182389, ht := by decide },
  { original := ⟨16596, by norm_num⟩, p := 182417, hp := Block16384.hp182417, r := 19046, t := 170790, hrt := by decide, hc1 := Block16384.hc1182417, hpExp := Block16384.hpExp182417, ht := by decide },
  { original := ⟨16597, by norm_num⟩, p := 182417, hp := Block16384.hp182417, r := 43558, t := 75621, hrt := by decide, hc1 := Block16384.hc1182417, hpExp := Block16384.hpExp182417, ht := by decide },
  { original := ⟨16598, by norm_num⟩, p := 182417, hp := Block16384.hp182417, r := 131487, t := 118423, hrt := by decide, hc1 := Block16384.hc1182417, hpExp := Block16384.hpExp182417, ht := by decide },
  { original := ⟨16599, by norm_num⟩, p := 182423, hp := Block16384.hp182423, r := 25212, t := 64264, hrt := by decide, hc1 := Block16384.hc1182423, hpExp := Block16384.hpExp182423, ht := by decide },
  { original := ⟨16600, by norm_num⟩, p := 182443, hp := Block16384.hp182443, r := 48770, t := 91141, hrt := by decide, hc1 := Block16384.hc1182443, hpExp := Block16384.hpExp182443, ht := by decide },
  { original := ⟨16601, by norm_num⟩, p := 182443, hp := Block16384.hp182443, r := 121844, t := 155216, hrt := by decide, hc1 := Block16384.hc1182443, hpExp := Block16384.hpExp182443, ht := by decide },
  { original := ⟨16602, by norm_num⟩, p := 182443, hp := Block16384.hp182443, r := 143688, t := 118529, hrt := by decide, hc1 := Block16384.hc1182443, hpExp := Block16384.hpExp182443, ht := by decide },
  { original := ⟨16603, by norm_num⟩, p := 182453, hp := Block16384.hp182453, r := 39176, t := 84510, hrt := by decide, hc1 := Block16384.hc1182453, hpExp := Block16384.hpExp182453, ht := by decide },
  { original := ⟨16604, by norm_num⟩, p := 182453, hp := Block16384.hp182453, r := 104985, t := 181967, hrt := by decide, hc1 := Block16384.hc1182453, hpExp := Block16384.hpExp182453, ht := by decide },
  { original := ⟨16605, by norm_num⟩, p := 182453, hp := Block16384.hp182453, r := 119705, t := 98429, hrt := by decide, hc1 := Block16384.hc1182453, hpExp := Block16384.hpExp182453, ht := by decide },
  { original := ⟨16606, by norm_num⟩, p := 182473, hp := Block16384.hp182473, r := 74552, t := 6343, hrt := by decide, hc1 := Block16384.hc1182473, hpExp := Block16384.hpExp182473, ht := by decide },
  { original := ⟨16607, by norm_num⟩, p := 182489, hp := Block16384.hp182489, r := 46380, t := 12833, hrt := by decide, hc1 := Block16384.hc1182489, hpExp := Block16384.hpExp182489, ht := by decide },
  { original := ⟨16608, by norm_num⟩, p := 182489, hp := Block16384.hp182489, r := 113726, t := 45782, hrt := by decide, hc1 := Block16384.hc1182489, hpExp := Block16384.hpExp182489, ht := by decide },
  { original := ⟨16609, by norm_num⟩, p := 182489, hp := Block16384.hp182489, r := 175681, t := 123874, hrt := by decide, hc1 := Block16384.hc1182489, hpExp := Block16384.hpExp182489, ht := by decide },
  { original := ⟨16610, by norm_num⟩, p := 182503, hp := Block16384.hp182503, r := 39170, t := 150928, hrt := by decide, hc1 := Block16384.hc1182503, hpExp := Block16384.hpExp182503, ht := by decide },
  { original := ⟨16611, by norm_num⟩, p := 182561, hp := Block16384.hp182561, r := 31906, t := 89869, hrt := by decide, hc1 := Block16384.hc1182561, hpExp := Block16384.hpExp182561, ht := by decide },
  { original := ⟨16612, by norm_num⟩, p := 182579, hp := Block16384.hp182579, r := 19993, t := 23506, hrt := by decide, hc1 := Block16384.hc1182579, hpExp := Block16384.hpExp182579, ht := by decide },
  { original := ⟨16613, by norm_num⟩, p := 182587, hp := Block16384.hp182587, r := 35302, t := 11376, hrt := by decide, hc1 := Block16384.hc1182587, hpExp := Block16384.hpExp182587, ht := by decide },
  { original := ⟨16614, by norm_num⟩, p := 182593, hp := Block16384.hp182593, r := 166026, t := 116525, hrt := by decide, hc1 := Block16384.hc1182593, hpExp := Block16384.hpExp182593, ht := by decide },
  { original := ⟨16615, by norm_num⟩, p := 182603, hp := Block16384.hp182603, r := 167889, t := 122207, hrt := by decide, hc1 := Block16384.hc1182603, hpExp := Block16384.hpExp182603, ht := by decide },
  { original := ⟨16616, by norm_num⟩, p := 182627, hp := Block16384.hp182627, r := 93121, t := 100515, hrt := by decide, hc1 := Block16384.hc1182627, hpExp := Block16384.hpExp182627, ht := by decide },
  { original := ⟨16617, by norm_num⟩, p := 182627, hp := Block16384.hp182627, r := 96113, t := 159546, hrt := by decide, hc1 := Block16384.hc1182627, hpExp := Block16384.hpExp182627, ht := by decide },
  { original := ⟨16618, by norm_num⟩, p := 182627, hp := Block16384.hp182627, r := 107116, t := 105193, hrt := by decide, hc1 := Block16384.hc1182627, hpExp := Block16384.hpExp182627, ht := by decide },
  { original := ⟨16619, by norm_num⟩, p := 182639, hp := Block16384.hp182639, r := 149344, t := 134566, hrt := by decide, hc1 := Block16384.hc1182639, hpExp := Block16384.hpExp182639, ht := by decide },
  { original := ⟨16620, by norm_num⟩, p := 182657, hp := Block16384.hp182657, r := 6663, t := 46421, hrt := by decide, hc1 := Block16384.hc1182657, hpExp := Block16384.hpExp182657, ht := by decide },
  { original := ⟨16621, by norm_num⟩, p := 182657, hp := Block16384.hp182657, r := 42342, t := 61153, hrt := by decide, hc1 := Block16384.hc1182657, hpExp := Block16384.hpExp182657, ht := by decide },
  { original := ⟨16622, by norm_num⟩, p := 182657, hp := Block16384.hp182657, r := 80319, t := 75083, hrt := by decide, hc1 := Block16384.hc1182657, hpExp := Block16384.hpExp182657, ht := by decide },
  { original := ⟨16623, by norm_num⟩, p := 182659, hp := Block16384.hp182659, r := 108234, t := 106551, hrt := by decide, hc1 := Block16384.hc1182659, hpExp := Block16384.hpExp182659, ht := by decide },
  { original := ⟨16624, by norm_num⟩, p := 182681, hp := Block16384.hp182681, r := 56338, t := 10313, hrt := by decide, hc1 := Block16384.hc1182681, hpExp := Block16384.hpExp182681, ht := by decide },
  { original := ⟨16625, by norm_num⟩, p := 182687, hp := Block16384.hp182687, r := 5795, t := 58482, hrt := by decide, hc1 := Block16384.hc1182687, hpExp := Block16384.hpExp182687, ht := by decide },
  { original := ⟨16626, by norm_num⟩, p := 182701, hp := Block16384.hp182701, r := 172940, t := 1400, hrt := by decide, hc1 := Block16384.hc1182701, hpExp := Block16384.hpExp182701, ht := by decide },
  { original := ⟨16627, by norm_num⟩, p := 182711, hp := Block16384.hp182711, r := 17183, t := 120243, hrt := by decide, hc1 := Block16384.hc1182711, hpExp := Block16384.hpExp182711, ht := by decide },
  { original := ⟨16628, by norm_num⟩, p := 182713, hp := Block16384.hp182713, r := 147580, t := 36475, hrt := by decide, hc1 := Block16384.hc1182713, hpExp := Block16384.hpExp182713, ht := by decide },
  { original := ⟨16629, by norm_num⟩, p := 182747, hp := Block16384.hp182747, r := 45060, t := 118505, hrt := by decide, hc1 := Block16384.hc1182747, hpExp := Block16384.hpExp182747, ht := by decide },
  { original := ⟨16630, by norm_num⟩, p := 182773, hp := Block16384.hp182773, r := 162271, t := 96850, hrt := by decide, hc1 := Block16384.hc1182773, hpExp := Block16384.hpExp182773, ht := by decide },
  { original := ⟨16631, by norm_num⟩, p := 182779, hp := Block16384.hp182779, r := 169773, t := 126284, hrt := by decide, hc1 := Block16384.hc1182779, hpExp := Block16384.hpExp182779, ht := by decide },
  { original := ⟨16632, by norm_num⟩, p := 182803, hp := Block16384.hp182803, r := 35137, t := 171798, hrt := by decide, hc1 := Block16384.hc1182803, hpExp := Block16384.hpExp182803, ht := by decide },
  { original := ⟨16633, by norm_num⟩, p := 182803, hp := Block16384.hp182803, r := 58353, t := 103125, hrt := by decide, hc1 := Block16384.hc1182803, hpExp := Block16384.hpExp182803, ht := by decide },
  { original := ⟨16634, by norm_num⟩, p := 182803, hp := Block16384.hp182803, r := 95679, t := 90683, hrt := by decide, hc1 := Block16384.hc1182803, hpExp := Block16384.hpExp182803, ht := by decide },
  { original := ⟨16635, by norm_num⟩, p := 182839, hp := Block16384.hp182839, r := 157688, t := 172509, hrt := by decide, hc1 := Block16384.hc1182839, hpExp := Block16384.hpExp182839, ht := by decide },
  { original := ⟨16636, by norm_num⟩, p := 182887, hp := Block16384.hp182887, r := 58984, t := 6878, hrt := by decide, hc1 := Block16384.hc1182887, hpExp := Block16384.hpExp182887, ht := by decide },
  { original := ⟨16637, by norm_num⟩, p := 182893, hp := Block16384.hp182893, r := 135364, t := 99417, hrt := by decide, hc1 := Block16384.hc1182893, hpExp := Block16384.hpExp182893, ht := by decide },
  { original := ⟨16638, by norm_num⟩, p := 182899, hp := Block16384.hp182899, r := 38524, t := 11396, hrt := by decide, hc1 := Block16384.hc1182899, hpExp := Block16384.hpExp182899, ht := by decide },
  { original := ⟨16639, by norm_num⟩, p := 182899, hp := Block16384.hp182899, r := 63029, t := 65829, hrt := by decide, hc1 := Block16384.hc1182899, hpExp := Block16384.hpExp182899, ht := by decide },
  { original := ⟨16640, by norm_num⟩, p := 182899, hp := Block16384.hp182899, r := 120041, t := 105674, hrt := by decide, hc1 := Block16384.hc1182899, hpExp := Block16384.hpExp182899, ht := by decide },
  { original := ⟨16641, by norm_num⟩, p := 182921, hp := Block16384.hp182921, r := 117418, t := 70253, hrt := by decide, hc1 := Block16384.hc1182921, hpExp := Block16384.hpExp182921, ht := by decide },
  { original := ⟨16642, by norm_num⟩, p := 182921, hp := Block16384.hp182921, r := 135803, t := 81753, hrt := by decide, hc1 := Block16384.hc1182921, hpExp := Block16384.hpExp182921, ht := by decide },
  { original := ⟨16643, by norm_num⟩, p := 182921, hp := Block16384.hp182921, r := 174302, t := 30915, hrt := by decide, hc1 := Block16384.hc1182921, hpExp := Block16384.hpExp182921, ht := by decide },
  { original := ⟨16644, by norm_num⟩, p := 182927, hp := Block16384.hp182927, r := 102252, t := 142445, hrt := by decide, hc1 := Block16384.hc1182927, hpExp := Block16384.hpExp182927, ht := by decide },
  { original := ⟨16645, by norm_num⟩, p := 182927, hp := Block16384.hp182927, r := 133182, t := 166186, hrt := by decide, hc1 := Block16384.hc1182927, hpExp := Block16384.hpExp182927, ht := by decide },
  { original := ⟨16646, by norm_num⟩, p := 182927, hp := Block16384.hp182927, r := 141019, t := 57223, hrt := by decide, hc1 := Block16384.hc1182927, hpExp := Block16384.hpExp182927, ht := by decide },
  { original := ⟨16647, by norm_num⟩, p := 182929, hp := Block16384.hp182929, r := 152312, t := 128652, hrt := by decide, hc1 := Block16384.hc1182929, hpExp := Block16384.hpExp182929, ht := by decide },
  { original := ⟨16648, by norm_num⟩, p := 182953, hp := Block16384.hp182953, r := 81368, t := 13049, hrt := by decide, hc1 := Block16384.hc1182953, hpExp := Block16384.hpExp182953, ht := by decide },
  { original := ⟨16649, by norm_num⟩, p := 182957, hp := Block16384.hp182957, r := 104979, t := 148541, hrt := by decide, hc1 := Block16384.hc1182957, hpExp := Block16384.hpExp182957, ht := by decide },
  { original := ⟨16650, by norm_num⟩, p := 182981, hp := Block16384.hp182981, r := 103115, t := 22504, hrt := by decide, hc1 := Block16384.hc1182981, hpExp := Block16384.hpExp182981, ht := by decide },
  { original := ⟨16651, by norm_num⟩, p := 182999, hp := Block16384.hp182999, r := 94253, t := 50012, hrt := by decide, hc1 := Block16384.hc1182999, hpExp := Block16384.hpExp182999, ht := by decide },
  { original := ⟨16652, by norm_num⟩, p := 183023, hp := Block16384.hp183023, r := 152841, t := 127906, hrt := by decide, hc1 := Block16384.hc1183023, hpExp := Block16384.hpExp183023, ht := by decide },
  { original := ⟨16653, by norm_num⟩, p := 183037, hp := Block16384.hp183037, r := 57251, t := 91761, hrt := by decide, hc1 := Block16384.hc1183037, hpExp := Block16384.hpExp183037, ht := by decide },
  { original := ⟨16654, by norm_num⟩, p := 183047, hp := Block16384.hp183047, r := 63002, t := 93923, hrt := by decide, hc1 := Block16384.hc1183047, hpExp := Block16384.hpExp183047, ht := by decide },
  { original := ⟨16655, by norm_num⟩, p := 183067, hp := Block16384.hp183067, r := 80077, t := 113727, hrt := by decide, hc1 := Block16384.hc1183067, hpExp := Block16384.hpExp183067, ht := by decide },
  { original := ⟨16656, by norm_num⟩, p := 183089, hp := Block16384.hp183089, r := 94321, t := 70596, hrt := by decide, hc1 := Block16384.hc1183089, hpExp := Block16384.hpExp183089, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime16384 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert16384 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert16384_original : CertSeq 16384 cert16384 := by intro i; fin_cases i <;> rfl

theorem cert16384_rawRoot (i : Fin 256) : rawEval (cert16384 i).p (cert16384 i).r = 0 := by
  exact cert_rawRoot (cert16384 i)

@[simp] theorem prime16384_absNorm (i : Fin 256) :
    (prime16384 i).asIdeal.absNorm = (cert16384 i).p := by
  simp [prime16384]

@[simp] theorem prime16384_inertiaDeg (i : Fin 256) :
    (prime16384 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime16384]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert16384_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert16384_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime16384_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime16384_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
