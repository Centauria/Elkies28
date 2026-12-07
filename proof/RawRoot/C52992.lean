import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block52992
theorem hp654167 : Nat.Prime 654167 := by norm_num
theorem hc1654167 : (K28Cubic.c1 : ZMod 654167) ≠ 0 := by decide
theorem hpExp654167 : ¬ 654167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 654167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp654169 : Nat.Prime 654169 := by norm_num
theorem hc1654169 : (K28Cubic.c1 : ZMod 654169) ≠ 0 := by decide
theorem hpExp654169 : ¬ 654169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 654169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp654187 : Nat.Prime 654187 := by norm_num
theorem hc1654187 : (K28Cubic.c1 : ZMod 654187) ≠ 0 := by decide
theorem hpExp654187 : ¬ 654187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 654187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp654191 : Nat.Prime 654191 := by norm_num
theorem hc1654191 : (K28Cubic.c1 : ZMod 654191) ≠ 0 := by decide
theorem hpExp654191 : ¬ 654191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 654191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp654209 : Nat.Prime 654209 := by norm_num
theorem hc1654209 : (K28Cubic.c1 : ZMod 654209) ≠ 0 := by decide
theorem hpExp654209 : ¬ 654209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 654209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp654223 : Nat.Prime 654223 := by norm_num
theorem hc1654223 : (K28Cubic.c1 : ZMod 654223) ≠ 0 := by decide
theorem hpExp654223 : ¬ 654223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 654223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp654229 : Nat.Prime 654229 := by norm_num
theorem hc1654229 : (K28Cubic.c1 : ZMod 654229) ≠ 0 := by decide
theorem hpExp654229 : ¬ 654229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 654229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp654233 : Nat.Prime 654233 := by norm_num
theorem hc1654233 : (K28Cubic.c1 : ZMod 654233) ≠ 0 := by decide
theorem hpExp654233 : ¬ 654233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 654233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp654257 : Nat.Prime 654257 := by norm_num
theorem hc1654257 : (K28Cubic.c1 : ZMod 654257) ≠ 0 := by decide
theorem hpExp654257 : ¬ 654257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 654257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp654293 : Nat.Prime 654293 := by norm_num
theorem hc1654293 : (K28Cubic.c1 : ZMod 654293) ≠ 0 := by decide
theorem hpExp654293 : ¬ 654293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 654293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp654301 : Nat.Prime 654301 := by norm_num
theorem hc1654301 : (K28Cubic.c1 : ZMod 654301) ≠ 0 := by decide
theorem hpExp654301 : ¬ 654301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 654301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp654307 : Nat.Prime 654307 := by norm_num
theorem hc1654307 : (K28Cubic.c1 : ZMod 654307) ≠ 0 := by decide
theorem hpExp654307 : ¬ 654307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 654307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp654323 : Nat.Prime 654323 := by norm_num
theorem hc1654323 : (K28Cubic.c1 : ZMod 654323) ≠ 0 := by decide
theorem hpExp654323 : ¬ 654323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 654323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp654343 : Nat.Prime 654343 := by norm_num
theorem hc1654343 : (K28Cubic.c1 : ZMod 654343) ≠ 0 := by decide
theorem hpExp654343 : ¬ 654343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 654343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp654371 : Nat.Prime 654371 := by norm_num
theorem hc1654371 : (K28Cubic.c1 : ZMod 654371) ≠ 0 := by decide
theorem hpExp654371 : ¬ 654371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 654371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp654397 : Nat.Prime 654397 := by norm_num
theorem hc1654397 : (K28Cubic.c1 : ZMod 654397) ≠ 0 := by decide
theorem hpExp654397 : ¬ 654397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 654397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp654421 : Nat.Prime 654421 := by norm_num
theorem hc1654421 : (K28Cubic.c1 : ZMod 654421) ≠ 0 := by decide
theorem hpExp654421 : ¬ 654421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 654421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp654491 : Nat.Prime 654491 := by norm_num
theorem hc1654491 : (K28Cubic.c1 : ZMod 654491) ≠ 0 := by decide
theorem hpExp654491 : ¬ 654491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 654491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp654509 : Nat.Prime 654509 := by norm_num
theorem hc1654509 : (K28Cubic.c1 : ZMod 654509) ≠ 0 := by decide
theorem hpExp654509 : ¬ 654509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 654509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp654539 : Nat.Prime 654539 := by norm_num
theorem hc1654539 : (K28Cubic.c1 : ZMod 654539) ≠ 0 := by decide
theorem hpExp654539 : ¬ 654539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 654539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp654553 : Nat.Prime 654553 := by norm_num
theorem hc1654553 : (K28Cubic.c1 : ZMod 654553) ≠ 0 := by decide
theorem hpExp654553 : ¬ 654553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 654553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp654571 : Nat.Prime 654571 := by norm_num
theorem hc1654571 : (K28Cubic.c1 : ZMod 654571) ≠ 0 := by decide
theorem hpExp654571 : ¬ 654571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 654571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp654587 : Nat.Prime 654587 := by norm_num
theorem hc1654587 : (K28Cubic.c1 : ZMod 654587) ≠ 0 := by decide
theorem hpExp654587 : ¬ 654587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 654587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp654593 : Nat.Prime 654593 := by norm_num
theorem hc1654593 : (K28Cubic.c1 : ZMod 654593) ≠ 0 := by decide
theorem hpExp654593 : ¬ 654593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 654593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp654601 : Nat.Prime 654601 := by norm_num
theorem hc1654601 : (K28Cubic.c1 : ZMod 654601) ≠ 0 := by decide
theorem hpExp654601 : ¬ 654601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 654601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp654611 : Nat.Prime 654611 := by norm_num
theorem hc1654611 : (K28Cubic.c1 : ZMod 654611) ≠ 0 := by decide
theorem hpExp654611 : ¬ 654611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 654611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp654613 : Nat.Prime 654613 := by norm_num
theorem hc1654613 : (K28Cubic.c1 : ZMod 654613) ≠ 0 := by decide
theorem hpExp654613 : ¬ 654613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 654613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp654623 : Nat.Prime 654623 := by norm_num
theorem hc1654623 : (K28Cubic.c1 : ZMod 654623) ≠ 0 := by decide
theorem hpExp654623 : ¬ 654623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 654623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp654629 : Nat.Prime 654629 := by norm_num
theorem hc1654629 : (K28Cubic.c1 : ZMod 654629) ≠ 0 := by decide
theorem hpExp654629 : ¬ 654629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 654629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp654679 : Nat.Prime 654679 := by norm_num
theorem hc1654679 : (K28Cubic.c1 : ZMod 654679) ≠ 0 := by decide
theorem hpExp654679 : ¬ 654679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 654679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp654697 : Nat.Prime 654697 := by norm_num
theorem hc1654697 : (K28Cubic.c1 : ZMod 654697) ≠ 0 := by decide
theorem hpExp654697 : ¬ 654697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 654697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp654727 : Nat.Prime 654727 := by norm_num
theorem hc1654727 : (K28Cubic.c1 : ZMod 654727) ≠ 0 := by decide
theorem hpExp654727 : ¬ 654727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 654727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp654767 : Nat.Prime 654767 := by norm_num
theorem hc1654767 : (K28Cubic.c1 : ZMod 654767) ≠ 0 := by decide
theorem hpExp654767 : ¬ 654767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 654767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp654779 : Nat.Prime 654779 := by norm_num
theorem hc1654779 : (K28Cubic.c1 : ZMod 654779) ≠ 0 := by decide
theorem hpExp654779 : ¬ 654779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 654779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp654781 : Nat.Prime 654781 := by norm_num
theorem hc1654781 : (K28Cubic.c1 : ZMod 654781) ≠ 0 := by decide
theorem hpExp654781 : ¬ 654781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 654781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp654799 : Nat.Prime 654799 := by norm_num
theorem hc1654799 : (K28Cubic.c1 : ZMod 654799) ≠ 0 := by decide
theorem hpExp654799 : ¬ 654799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 654799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp654803 : Nat.Prime 654803 := by norm_num
theorem hc1654803 : (K28Cubic.c1 : ZMod 654803) ≠ 0 := by decide
theorem hpExp654803 : ¬ 654803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 654803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp654821 : Nat.Prime 654821 := by norm_num
theorem hc1654821 : (K28Cubic.c1 : ZMod 654821) ≠ 0 := by decide
theorem hpExp654821 : ¬ 654821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 654821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp654827 : Nat.Prime 654827 := by norm_num
theorem hc1654827 : (K28Cubic.c1 : ZMod 654827) ≠ 0 := by decide
theorem hpExp654827 : ¬ 654827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 654827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp654839 : Nat.Prime 654839 := by norm_num
theorem hc1654839 : (K28Cubic.c1 : ZMod 654839) ≠ 0 := by decide
theorem hpExp654839 : ¬ 654839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 654839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp654853 : Nat.Prime 654853 := by norm_num
theorem hc1654853 : (K28Cubic.c1 : ZMod 654853) ≠ 0 := by decide
theorem hpExp654853 : ¬ 654853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 654853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp654877 : Nat.Prime 654877 := by norm_num
theorem hc1654877 : (K28Cubic.c1 : ZMod 654877) ≠ 0 := by decide
theorem hpExp654877 : ¬ 654877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 654877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp654923 : Nat.Prime 654923 := by norm_num
theorem hc1654923 : (K28Cubic.c1 : ZMod 654923) ≠ 0 := by decide
theorem hpExp654923 : ¬ 654923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 654923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp654931 : Nat.Prime 654931 := by norm_num
theorem hc1654931 : (K28Cubic.c1 : ZMod 654931) ≠ 0 := by decide
theorem hpExp654931 : ¬ 654931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 654931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp654991 : Nat.Prime 654991 := by norm_num
theorem hc1654991 : (K28Cubic.c1 : ZMod 654991) ≠ 0 := by decide
theorem hpExp654991 : ¬ 654991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 654991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp655001 : Nat.Prime 655001 := by norm_num
theorem hc1655001 : (K28Cubic.c1 : ZMod 655001) ≠ 0 := by decide
theorem hpExp655001 : ¬ 655001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 655001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp655003 : Nat.Prime 655003 := by norm_num
theorem hc1655003 : (K28Cubic.c1 : ZMod 655003) ≠ 0 := by decide
theorem hpExp655003 : ¬ 655003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 655003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp655043 : Nat.Prime 655043 := by norm_num
theorem hc1655043 : (K28Cubic.c1 : ZMod 655043) ≠ 0 := by decide
theorem hpExp655043 : ¬ 655043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 655043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp655087 : Nat.Prime 655087 := by norm_num
theorem hc1655087 : (K28Cubic.c1 : ZMod 655087) ≠ 0 := by decide
theorem hpExp655087 : ¬ 655087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 655087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp655181 : Nat.Prime 655181 := by norm_num
theorem hc1655181 : (K28Cubic.c1 : ZMod 655181) ≠ 0 := by decide
theorem hpExp655181 : ¬ 655181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 655181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp655219 : Nat.Prime 655219 := by norm_num
theorem hc1655219 : (K28Cubic.c1 : ZMod 655219) ≠ 0 := by decide
theorem hpExp655219 : ¬ 655219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 655219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp655223 : Nat.Prime 655223 := by norm_num
theorem hc1655223 : (K28Cubic.c1 : ZMod 655223) ≠ 0 := by decide
theorem hpExp655223 : ¬ 655223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 655223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp655229 : Nat.Prime 655229 := by norm_num
theorem hc1655229 : (K28Cubic.c1 : ZMod 655229) ≠ 0 := by decide
theorem hpExp655229 : ¬ 655229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 655229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp655241 : Nat.Prime 655241 := by norm_num
theorem hc1655241 : (K28Cubic.c1 : ZMod 655241) ≠ 0 := by decide
theorem hpExp655241 : ¬ 655241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 655241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp655243 : Nat.Prime 655243 := by norm_num
theorem hc1655243 : (K28Cubic.c1 : ZMod 655243) ≠ 0 := by decide
theorem hpExp655243 : ¬ 655243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 655243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp655261 : Nat.Prime 655261 := by norm_num
theorem hc1655261 : (K28Cubic.c1 : ZMod 655261) ≠ 0 := by decide
theorem hpExp655261 : ¬ 655261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 655261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp655267 : Nat.Prime 655267 := by norm_num
theorem hc1655267 : (K28Cubic.c1 : ZMod 655267) ≠ 0 := by decide
theorem hpExp655267 : ¬ 655267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 655267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp655283 : Nat.Prime 655283 := by norm_num
theorem hc1655283 : (K28Cubic.c1 : ZMod 655283) ≠ 0 := by decide
theorem hpExp655283 : ¬ 655283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 655283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp655289 : Nat.Prime 655289 := by norm_num
theorem hc1655289 : (K28Cubic.c1 : ZMod 655289) ≠ 0 := by decide
theorem hpExp655289 : ¬ 655289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 655289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp655301 : Nat.Prime 655301 := by norm_num
theorem hc1655301 : (K28Cubic.c1 : ZMod 655301) ≠ 0 := by decide
theorem hpExp655301 : ¬ 655301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 655301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp655331 : Nat.Prime 655331 := by norm_num
theorem hc1655331 : (K28Cubic.c1 : ZMod 655331) ≠ 0 := by decide
theorem hpExp655331 : ¬ 655331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 655331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp655337 : Nat.Prime 655337 := by norm_num
theorem hc1655337 : (K28Cubic.c1 : ZMod 655337) ≠ 0 := by decide
theorem hpExp655337 : ¬ 655337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 655337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp655387 : Nat.Prime 655387 := by norm_num
theorem hc1655387 : (K28Cubic.c1 : ZMod 655387) ≠ 0 := by decide
theorem hpExp655387 : ¬ 655387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 655387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp655399 : Nat.Prime 655399 := by norm_num
theorem hc1655399 : (K28Cubic.c1 : ZMod 655399) ≠ 0 := by decide
theorem hpExp655399 : ¬ 655399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 655399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp655439 : Nat.Prime 655439 := by norm_num
theorem hc1655439 : (K28Cubic.c1 : ZMod 655439) ≠ 0 := by decide
theorem hpExp655439 : ¬ 655439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 655439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp655453 : Nat.Prime 655453 := by norm_num
theorem hc1655453 : (K28Cubic.c1 : ZMod 655453) ≠ 0 := by decide
theorem hpExp655453 : ¬ 655453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 655453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp655471 : Nat.Prime 655471 := by norm_num
theorem hc1655471 : (K28Cubic.c1 : ZMod 655471) ≠ 0 := by decide
theorem hpExp655471 : ¬ 655471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 655471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp655507 : Nat.Prime 655507 := by norm_num
theorem hc1655507 : (K28Cubic.c1 : ZMod 655507) ≠ 0 := by decide
theorem hpExp655507 : ¬ 655507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 655507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp655511 : Nat.Prime 655511 := by norm_num
theorem hc1655511 : (K28Cubic.c1 : ZMod 655511) ≠ 0 := by decide
theorem hpExp655511 : ¬ 655511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 655511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp655517 : Nat.Prime 655517 := by norm_num
theorem hc1655517 : (K28Cubic.c1 : ZMod 655517) ≠ 0 := by decide
theorem hpExp655517 : ¬ 655517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 655517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp655531 : Nat.Prime 655531 := by norm_num
theorem hc1655531 : (K28Cubic.c1 : ZMod 655531) ≠ 0 := by decide
theorem hpExp655531 : ¬ 655531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 655531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp655547 : Nat.Prime 655547 := by norm_num
theorem hc1655547 : (K28Cubic.c1 : ZMod 655547) ≠ 0 := by decide
theorem hpExp655547 : ¬ 655547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 655547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp655559 : Nat.Prime 655559 := by norm_num
theorem hc1655559 : (K28Cubic.c1 : ZMod 655559) ≠ 0 := by decide
theorem hpExp655559 : ¬ 655559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 655559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp655579 : Nat.Prime 655579 := by norm_num
theorem hc1655579 : (K28Cubic.c1 : ZMod 655579) ≠ 0 := by decide
theorem hpExp655579 : ¬ 655579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 655579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp655597 : Nat.Prime 655597 := by norm_num
theorem hc1655597 : (K28Cubic.c1 : ZMod 655597) ≠ 0 := by decide
theorem hpExp655597 : ¬ 655597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 655597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp655601 : Nat.Prime 655601 := by norm_num
theorem hc1655601 : (K28Cubic.c1 : ZMod 655601) ≠ 0 := by decide
theorem hpExp655601 : ¬ 655601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 655601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp655637 : Nat.Prime 655637 := by norm_num
theorem hc1655637 : (K28Cubic.c1 : ZMod 655637) ≠ 0 := by decide
theorem hpExp655637 : ¬ 655637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 655637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp655649 : Nat.Prime 655649 := by norm_num
theorem hc1655649 : (K28Cubic.c1 : ZMod 655649) ≠ 0 := by decide
theorem hpExp655649 : ¬ 655649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 655649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp655723 : Nat.Prime 655723 := by norm_num
theorem hc1655723 : (K28Cubic.c1 : ZMod 655723) ≠ 0 := by decide
theorem hpExp655723 : ¬ 655723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 655723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp655727 : Nat.Prime 655727 := by norm_num
theorem hc1655727 : (K28Cubic.c1 : ZMod 655727) ≠ 0 := by decide
theorem hpExp655727 : ¬ 655727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 655727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp655757 : Nat.Prime 655757 := by norm_num
theorem hc1655757 : (K28Cubic.c1 : ZMod 655757) ≠ 0 := by decide
theorem hpExp655757 : ¬ 655757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 655757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp655807 : Nat.Prime 655807 := by norm_num
theorem hc1655807 : (K28Cubic.c1 : ZMod 655807) ≠ 0 := by decide
theorem hpExp655807 : ¬ 655807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 655807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp655859 : Nat.Prime 655859 := by norm_num
theorem hc1655859 : (K28Cubic.c1 : ZMod 655859) ≠ 0 := by decide
theorem hpExp655859 : ¬ 655859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 655859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp655901 : Nat.Prime 655901 := by norm_num
theorem hc1655901 : (K28Cubic.c1 : ZMod 655901) ≠ 0 := by decide
theorem hpExp655901 : ¬ 655901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 655901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp655909 : Nat.Prime 655909 := by norm_num
theorem hc1655909 : (K28Cubic.c1 : ZMod 655909) ≠ 0 := by decide
theorem hpExp655909 : ¬ 655909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 655909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp655913 : Nat.Prime 655913 := by norm_num
theorem hc1655913 : (K28Cubic.c1 : ZMod 655913) ≠ 0 := by decide
theorem hpExp655913 : ¬ 655913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 655913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp655927 : Nat.Prime 655927 := by norm_num
theorem hc1655927 : (K28Cubic.c1 : ZMod 655927) ≠ 0 := by decide
theorem hpExp655927 : ¬ 655927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 655927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp655961 : Nat.Prime 655961 := by norm_num
theorem hc1655961 : (K28Cubic.c1 : ZMod 655961) ≠ 0 := by decide
theorem hpExp655961 : ¬ 655961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 655961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp655987 : Nat.Prime 655987 := by norm_num
theorem hc1655987 : (K28Cubic.c1 : ZMod 655987) ≠ 0 := by decide
theorem hpExp655987 : ¬ 655987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 655987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp656023 : Nat.Prime 656023 := by norm_num
theorem hc1656023 : (K28Cubic.c1 : ZMod 656023) ≠ 0 := by decide
theorem hpExp656023 : ¬ 656023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 656023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp656039 : Nat.Prime 656039 := by norm_num
theorem hc1656039 : (K28Cubic.c1 : ZMod 656039) ≠ 0 := by decide
theorem hpExp656039 : ¬ 656039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 656039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp656077 : Nat.Prime 656077 := by norm_num
theorem hc1656077 : (K28Cubic.c1 : ZMod 656077) ≠ 0 := by decide
theorem hpExp656077 : ¬ 656077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 656077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp656113 : Nat.Prime 656113 := by norm_num
theorem hc1656113 : (K28Cubic.c1 : ZMod 656113) ≠ 0 := by decide
theorem hpExp656113 : ¬ 656113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 656113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp656119 : Nat.Prime 656119 := by norm_num
theorem hc1656119 : (K28Cubic.c1 : ZMod 656119) ≠ 0 := by decide
theorem hpExp656119 : ¬ 656119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 656119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp656147 : Nat.Prime 656147 := by norm_num
theorem hc1656147 : (K28Cubic.c1 : ZMod 656147) ≠ 0 := by decide
theorem hpExp656147 : ¬ 656147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 656147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp656171 : Nat.Prime 656171 := by norm_num
theorem hc1656171 : (K28Cubic.c1 : ZMod 656171) ≠ 0 := by decide
theorem hpExp656171 : ¬ 656171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 656171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp656237 : Nat.Prime 656237 := by norm_num
theorem hc1656237 : (K28Cubic.c1 : ZMod 656237) ≠ 0 := by decide
theorem hpExp656237 : ¬ 656237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 656237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp656267 : Nat.Prime 656267 := by norm_num
theorem hc1656267 : (K28Cubic.c1 : ZMod 656267) ≠ 0 := by decide
theorem hpExp656267 : ¬ 656267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 656267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp656273 : Nat.Prime 656273 := by norm_num
theorem hc1656273 : (K28Cubic.c1 : ZMod 656273) ≠ 0 := by decide
theorem hpExp656273 : ¬ 656273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 656273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp656291 : Nat.Prime 656291 := by norm_num
theorem hc1656291 : (K28Cubic.c1 : ZMod 656291) ≠ 0 := by decide
theorem hpExp656291 : ¬ 656291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 656291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp656297 : Nat.Prime 656297 := by norm_num
theorem hc1656297 : (K28Cubic.c1 : ZMod 656297) ≠ 0 := by decide
theorem hpExp656297 : ¬ 656297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 656297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp656303 : Nat.Prime 656303 := by norm_num
theorem hc1656303 : (K28Cubic.c1 : ZMod 656303) ≠ 0 := by decide
theorem hpExp656303 : ¬ 656303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 656303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp656311 : Nat.Prime 656311 := by norm_num
theorem hc1656311 : (K28Cubic.c1 : ZMod 656311) ≠ 0 := by decide
theorem hpExp656311 : ¬ 656311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 656311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp656323 : Nat.Prime 656323 := by norm_num
theorem hc1656323 : (K28Cubic.c1 : ZMod 656323) ≠ 0 := by decide
theorem hpExp656323 : ¬ 656323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 656323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp656329 : Nat.Prime 656329 := by norm_num
theorem hc1656329 : (K28Cubic.c1 : ZMod 656329) ≠ 0 := by decide
theorem hpExp656329 : ¬ 656329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 656329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp656333 : Nat.Prime 656333 := by norm_num
theorem hc1656333 : (K28Cubic.c1 : ZMod 656333) ≠ 0 := by decide
theorem hpExp656333 : ¬ 656333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 656333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp656347 : Nat.Prime 656347 := by norm_num
theorem hc1656347 : (K28Cubic.c1 : ZMod 656347) ≠ 0 := by decide
theorem hpExp656347 : ¬ 656347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 656347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp656371 : Nat.Prime 656371 := by norm_num
theorem hc1656371 : (K28Cubic.c1 : ZMod 656371) ≠ 0 := by decide
theorem hpExp656371 : ¬ 656371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 656371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp656377 : Nat.Prime 656377 := by norm_num
theorem hc1656377 : (K28Cubic.c1 : ZMod 656377) ≠ 0 := by decide
theorem hpExp656377 : ¬ 656377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 656377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp656389 : Nat.Prime 656389 := by norm_num
theorem hc1656389 : (K28Cubic.c1 : ZMod 656389) ≠ 0 := by decide
theorem hpExp656389 : ¬ 656389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 656389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp656429 : Nat.Prime 656429 := by norm_num
theorem hc1656429 : (K28Cubic.c1 : ZMod 656429) ≠ 0 := by decide
theorem hpExp656429 : ¬ 656429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 656429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp656459 : Nat.Prime 656459 := by norm_num
theorem hc1656459 : (K28Cubic.c1 : ZMod 656459) ≠ 0 := by decide
theorem hpExp656459 : ¬ 656459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 656459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp656471 : Nat.Prime 656471 := by norm_num
theorem hc1656471 : (K28Cubic.c1 : ZMod 656471) ≠ 0 := by decide
theorem hpExp656471 : ¬ 656471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 656471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp656519 : Nat.Prime 656519 := by norm_num
theorem hc1656519 : (K28Cubic.c1 : ZMod 656519) ≠ 0 := by decide
theorem hpExp656519 : ¬ 656519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 656519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp656527 : Nat.Prime 656527 := by norm_num
theorem hc1656527 : (K28Cubic.c1 : ZMod 656527) ≠ 0 := by decide
theorem hpExp656527 : ¬ 656527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 656527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp656561 : Nat.Prime 656561 := by norm_num
theorem hc1656561 : (K28Cubic.c1 : ZMod 656561) ≠ 0 := by decide
theorem hpExp656561 : ¬ 656561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 656561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp656587 : Nat.Prime 656587 := by norm_num
theorem hc1656587 : (K28Cubic.c1 : ZMod 656587) ≠ 0 := by decide
theorem hpExp656587 : ¬ 656587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 656587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp656599 : Nat.Prime 656599 := by norm_num
theorem hc1656599 : (K28Cubic.c1 : ZMod 656599) ≠ 0 := by decide
theorem hpExp656599 : ¬ 656599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 656599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp656701 : Nat.Prime 656701 := by norm_num
theorem hc1656701 : (K28Cubic.c1 : ZMod 656701) ≠ 0 := by decide
theorem hpExp656701 : ¬ 656701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 656701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp656737 : Nat.Prime 656737 := by norm_num
theorem hc1656737 : (K28Cubic.c1 : ZMod 656737) ≠ 0 := by decide
theorem hpExp656737 : ¬ 656737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 656737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp656741 : Nat.Prime 656741 := by norm_num
theorem hc1656741 : (K28Cubic.c1 : ZMod 656741) ≠ 0 := by decide
theorem hpExp656741 : ¬ 656741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 656741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp656771 : Nat.Prime 656771 := by norm_num
theorem hc1656771 : (K28Cubic.c1 : ZMod 656771) ≠ 0 := by decide
theorem hpExp656771 : ¬ 656771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 656771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp656783 : Nat.Prime 656783 := by norm_num
theorem hc1656783 : (K28Cubic.c1 : ZMod 656783) ≠ 0 := by decide
theorem hpExp656783 : ¬ 656783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 656783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp656791 : Nat.Prime 656791 := by norm_num
theorem hc1656791 : (K28Cubic.c1 : ZMod 656791) ≠ 0 := by decide
theorem hpExp656791 : ¬ 656791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 656791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp656819 : Nat.Prime 656819 := by norm_num
theorem hc1656819 : (K28Cubic.c1 : ZMod 656819) ≠ 0 := by decide
theorem hpExp656819 : ¬ 656819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 656819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp656833 : Nat.Prime 656833 := by norm_num
theorem hc1656833 : (K28Cubic.c1 : ZMod 656833) ≠ 0 := by decide
theorem hpExp656833 : ¬ 656833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 656833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp656839 : Nat.Prime 656839 := by norm_num
theorem hc1656839 : (K28Cubic.c1 : ZMod 656839) ≠ 0 := by decide
theorem hpExp656839 : ¬ 656839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 656839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp656891 : Nat.Prime 656891 := by norm_num
theorem hc1656891 : (K28Cubic.c1 : ZMod 656891) ≠ 0 := by decide
theorem hpExp656891 : ¬ 656891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 656891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp656917 : Nat.Prime 656917 := by norm_num
theorem hc1656917 : (K28Cubic.c1 : ZMod 656917) ≠ 0 := by decide
theorem hpExp656917 : ¬ 656917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 656917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp656923 : Nat.Prime 656923 := by norm_num
theorem hc1656923 : (K28Cubic.c1 : ZMod 656923) ≠ 0 := by decide
theorem hpExp656923 : ¬ 656923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 656923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp656939 : Nat.Prime 656939 := by norm_num
theorem hc1656939 : (K28Cubic.c1 : ZMod 656939) ≠ 0 := by decide
theorem hpExp656939 : ¬ 656939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 656939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp656959 : Nat.Prime 656959 := by norm_num
theorem hc1656959 : (K28Cubic.c1 : ZMod 656959) ≠ 0 := by decide
theorem hpExp656959 : ¬ 656959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 656959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp656977 : Nat.Prime 656977 := by norm_num
theorem hc1656977 : (K28Cubic.c1 : ZMod 656977) ≠ 0 := by decide
theorem hpExp656977 : ¬ 656977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 656977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp656989 : Nat.Prime 656989 := by norm_num
theorem hc1656989 : (K28Cubic.c1 : ZMod 656989) ≠ 0 := by decide
theorem hpExp656989 : ¬ 656989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 656989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp656993 : Nat.Prime 656993 := by norm_num
theorem hc1656993 : (K28Cubic.c1 : ZMod 656993) ≠ 0 := by decide
theorem hpExp656993 : ¬ 656993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 656993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp657017 : Nat.Prime 657017 := by norm_num
theorem hc1657017 : (K28Cubic.c1 : ZMod 657017) ≠ 0 := by decide
theorem hpExp657017 : ¬ 657017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 657017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp657029 : Nat.Prime 657029 := by norm_num
theorem hc1657029 : (K28Cubic.c1 : ZMod 657029) ≠ 0 := by decide
theorem hpExp657029 : ¬ 657029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 657029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp657049 : Nat.Prime 657049 := by norm_num
theorem hc1657049 : (K28Cubic.c1 : ZMod 657049) ≠ 0 := by decide
theorem hpExp657049 : ¬ 657049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 657049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp657089 : Nat.Prime 657089 := by norm_num
theorem hc1657089 : (K28Cubic.c1 : ZMod 657089) ≠ 0 := by decide
theorem hpExp657089 : ¬ 657089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 657089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp657091 : Nat.Prime 657091 := by norm_num
theorem hc1657091 : (K28Cubic.c1 : ZMod 657091) ≠ 0 := by decide
theorem hpExp657091 : ¬ 657091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 657091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp657113 : Nat.Prime 657113 := by norm_num
theorem hc1657113 : (K28Cubic.c1 : ZMod 657113) ≠ 0 := by decide
theorem hpExp657113 : ¬ 657113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 657113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp657121 : Nat.Prime 657121 := by norm_num
theorem hc1657121 : (K28Cubic.c1 : ZMod 657121) ≠ 0 := by decide
theorem hpExp657121 : ¬ 657121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 657121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp657131 : Nat.Prime 657131 := by norm_num
theorem hc1657131 : (K28Cubic.c1 : ZMod 657131) ≠ 0 := by decide
theorem hpExp657131 : ¬ 657131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 657131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp657187 : Nat.Prime 657187 := by norm_num
theorem hc1657187 : (K28Cubic.c1 : ZMod 657187) ≠ 0 := by decide
theorem hpExp657187 : ¬ 657187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 657187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp657193 : Nat.Prime 657193 := by norm_num
theorem hc1657193 : (K28Cubic.c1 : ZMod 657193) ≠ 0 := by decide
theorem hpExp657193 : ¬ 657193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 657193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp657197 : Nat.Prime 657197 := by norm_num
theorem hc1657197 : (K28Cubic.c1 : ZMod 657197) ≠ 0 := by decide
theorem hpExp657197 : ¬ 657197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 657197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp657233 : Nat.Prime 657233 := by norm_num
theorem hc1657233 : (K28Cubic.c1 : ZMod 657233) ≠ 0 := by decide
theorem hpExp657233 : ¬ 657233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 657233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp657281 : Nat.Prime 657281 := by norm_num
theorem hc1657281 : (K28Cubic.c1 : ZMod 657281) ≠ 0 := by decide
theorem hpExp657281 : ¬ 657281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 657281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp657289 : Nat.Prime 657289 := by norm_num
theorem hc1657289 : (K28Cubic.c1 : ZMod 657289) ≠ 0 := by decide
theorem hpExp657289 : ¬ 657289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 657289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp657299 : Nat.Prime 657299 := by norm_num
theorem hc1657299 : (K28Cubic.c1 : ZMod 657299) ≠ 0 := by decide
theorem hpExp657299 : ¬ 657299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 657299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp657311 : Nat.Prime 657311 := by norm_num
theorem hc1657311 : (K28Cubic.c1 : ZMod 657311) ≠ 0 := by decide
theorem hpExp657311 : ¬ 657311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 657311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp657313 : Nat.Prime 657313 := by norm_num
theorem hc1657313 : (K28Cubic.c1 : ZMod 657313) ≠ 0 := by decide
theorem hpExp657313 : ¬ 657313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 657313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp657323 : Nat.Prime 657323 := by norm_num
theorem hc1657323 : (K28Cubic.c1 : ZMod 657323) ≠ 0 := by decide
theorem hpExp657323 : ¬ 657323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 657323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp657347 : Nat.Prime 657347 := by norm_num
theorem hc1657347 : (K28Cubic.c1 : ZMod 657347) ≠ 0 := by decide
theorem hpExp657347 : ¬ 657347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 657347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp657361 : Nat.Prime 657361 := by norm_num
theorem hc1657361 : (K28Cubic.c1 : ZMod 657361) ≠ 0 := by decide
theorem hpExp657361 : ¬ 657361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 657361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp657383 : Nat.Prime 657383 := by norm_num
theorem hc1657383 : (K28Cubic.c1 : ZMod 657383) ≠ 0 := by decide
theorem hpExp657383 : ¬ 657383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 657383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp657403 : Nat.Prime 657403 := by norm_num
theorem hc1657403 : (K28Cubic.c1 : ZMod 657403) ≠ 0 := by decide
theorem hpExp657403 : ¬ 657403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 657403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp657439 : Nat.Prime 657439 := by norm_num
theorem hc1657439 : (K28Cubic.c1 : ZMod 657439) ≠ 0 := by decide
theorem hpExp657439 : ¬ 657439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 657439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp657473 : Nat.Prime 657473 := by norm_num
theorem hc1657473 : (K28Cubic.c1 : ZMod 657473) ≠ 0 := by decide
theorem hpExp657473 : ¬ 657473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 657473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp657493 : Nat.Prime 657493 := by norm_num
theorem hc1657493 : (K28Cubic.c1 : ZMod 657493) ≠ 0 := by decide
theorem hpExp657493 : ¬ 657493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 657493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp657499 : Nat.Prime 657499 := by norm_num
theorem hc1657499 : (K28Cubic.c1 : ZMod 657499) ≠ 0 := by decide
theorem hpExp657499 : ¬ 657499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 657499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp657523 : Nat.Prime 657523 := by norm_num
theorem hc1657523 : (K28Cubic.c1 : ZMod 657523) ≠ 0 := by decide
theorem hpExp657523 : ¬ 657523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 657523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp657529 : Nat.Prime 657529 := by norm_num
theorem hc1657529 : (K28Cubic.c1 : ZMod 657529) ≠ 0 := by decide
theorem hpExp657529 : ¬ 657529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 657529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp657539 : Nat.Prime 657539 := by norm_num
theorem hc1657539 : (K28Cubic.c1 : ZMod 657539) ≠ 0 := by decide
theorem hpExp657539 : ¬ 657539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 657539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp657557 : Nat.Prime 657557 := by norm_num
theorem hc1657557 : (K28Cubic.c1 : ZMod 657557) ≠ 0 := by decide
theorem hpExp657557 : ¬ 657557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 657557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp657581 : Nat.Prime 657581 := by norm_num
theorem hc1657581 : (K28Cubic.c1 : ZMod 657581) ≠ 0 := by decide
theorem hpExp657581 : ¬ 657581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 657581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp657583 : Nat.Prime 657583 := by norm_num
theorem hc1657583 : (K28Cubic.c1 : ZMod 657583) ≠ 0 := by decide
theorem hpExp657583 : ¬ 657583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 657583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp657589 : Nat.Prime 657589 := by norm_num
theorem hc1657589 : (K28Cubic.c1 : ZMod 657589) ≠ 0 := by decide
theorem hpExp657589 : ¬ 657589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 657589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp657607 : Nat.Prime 657607 := by norm_num
theorem hc1657607 : (K28Cubic.c1 : ZMod 657607) ≠ 0 := by decide
theorem hpExp657607 : ¬ 657607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 657607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp657617 : Nat.Prime 657617 := by norm_num
theorem hc1657617 : (K28Cubic.c1 : ZMod 657617) ≠ 0 := by decide
theorem hpExp657617 : ¬ 657617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 657617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp657653 : Nat.Prime 657653 := by norm_num
theorem hc1657653 : (K28Cubic.c1 : ZMod 657653) ≠ 0 := by decide
theorem hpExp657653 : ¬ 657653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 657653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp657659 : Nat.Prime 657659 := by norm_num
theorem hc1657659 : (K28Cubic.c1 : ZMod 657659) ≠ 0 := by decide
theorem hpExp657659 : ¬ 657659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 657659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp657661 : Nat.Prime 657661 := by norm_num
theorem hc1657661 : (K28Cubic.c1 : ZMod 657661) ≠ 0 := by decide
theorem hpExp657661 : ¬ 657661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 657661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp657703 : Nat.Prime 657703 := by norm_num
theorem hc1657703 : (K28Cubic.c1 : ZMod 657703) ≠ 0 := by decide
theorem hpExp657703 : ¬ 657703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 657703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp657793 : Nat.Prime 657793 := by norm_num
theorem hc1657793 : (K28Cubic.c1 : ZMod 657793) ≠ 0 := by decide
theorem hpExp657793 : ¬ 657793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 657793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp657827 : Nat.Prime 657827 := by norm_num
theorem hc1657827 : (K28Cubic.c1 : ZMod 657827) ≠ 0 := by decide
theorem hpExp657827 : ¬ 657827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 657827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp657841 : Nat.Prime 657841 := by norm_num
theorem hc1657841 : (K28Cubic.c1 : ZMod 657841) ≠ 0 := by decide
theorem hpExp657841 : ¬ 657841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 657841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp657863 : Nat.Prime 657863 := by norm_num
theorem hc1657863 : (K28Cubic.c1 : ZMod 657863) ≠ 0 := by decide
theorem hpExp657863 : ¬ 657863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 657863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp657893 : Nat.Prime 657893 := by norm_num
theorem hc1657893 : (K28Cubic.c1 : ZMod 657893) ≠ 0 := by decide
theorem hpExp657893 : ¬ 657893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 657893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp657911 : Nat.Prime 657911 := by norm_num
theorem hc1657911 : (K28Cubic.c1 : ZMod 657911) ≠ 0 := by decide
theorem hpExp657911 : ¬ 657911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 657911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp657929 : Nat.Prime 657929 := by norm_num
theorem hc1657929 : (K28Cubic.c1 : ZMod 657929) ≠ 0 := by decide
theorem hpExp657929 : ¬ 657929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 657929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp657931 : Nat.Prime 657931 := by norm_num
theorem hc1657931 : (K28Cubic.c1 : ZMod 657931) ≠ 0 := by decide
theorem hpExp657931 : ¬ 657931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 657931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp657959 : Nat.Prime 657959 := by norm_num
theorem hc1657959 : (K28Cubic.c1 : ZMod 657959) ≠ 0 := by decide
theorem hpExp657959 : ¬ 657959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 657959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp657983 : Nat.Prime 657983 := by norm_num
theorem hc1657983 : (K28Cubic.c1 : ZMod 657983) ≠ 0 := by decide
theorem hpExp657983 : ¬ 657983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 657983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp658001 : Nat.Prime 658001 := by norm_num
theorem hc1658001 : (K28Cubic.c1 : ZMod 658001) ≠ 0 := by decide
theorem hpExp658001 : ¬ 658001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 658001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp658043 : Nat.Prime 658043 := by norm_num
theorem hc1658043 : (K28Cubic.c1 : ZMod 658043) ≠ 0 := by decide
theorem hpExp658043 : ¬ 658043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 658043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp658051 : Nat.Prime 658051 := by norm_num
theorem hc1658051 : (K28Cubic.c1 : ZMod 658051) ≠ 0 := by decide
theorem hpExp658051 : ¬ 658051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 658051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp658057 : Nat.Prime 658057 := by norm_num
theorem hc1658057 : (K28Cubic.c1 : ZMod 658057) ≠ 0 := by decide
theorem hpExp658057 : ¬ 658057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 658057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp658111 : Nat.Prime 658111 := by norm_num
theorem hc1658111 : (K28Cubic.c1 : ZMod 658111) ≠ 0 := by decide
theorem hpExp658111 : ¬ 658111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 658111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp658117 : Nat.Prime 658117 := by norm_num
theorem hc1658117 : (K28Cubic.c1 : ZMod 658117) ≠ 0 := by decide
theorem hpExp658117 : ¬ 658117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 658117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp658123 : Nat.Prime 658123 := by norm_num
theorem hc1658123 : (K28Cubic.c1 : ZMod 658123) ≠ 0 := by decide
theorem hpExp658123 : ¬ 658123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 658123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp658127 : Nat.Prime 658127 := by norm_num
theorem hc1658127 : (K28Cubic.c1 : ZMod 658127) ≠ 0 := by decide
theorem hpExp658127 : ¬ 658127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 658127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block52992

/-- Raw-root certificates 52992 through 53247; original columns are stored explicitly. -/
def cert52992 : Fin 256 → RootCert := ![
  { original := ⟨53009, by norm_num⟩, p := 654167, hp := Block52992.hp654167, r := 244756, t := 113126, hrt := by decide, hc1 := Block52992.hc1654167, hpExp := Block52992.hpExp654167, ht := by decide },
  { original := ⟨53010, by norm_num⟩, p := 654169, hp := Block52992.hp654169, r := 110684, t := 167823, hrt := by decide, hc1 := Block52992.hc1654169, hpExp := Block52992.hpExp654169, ht := by decide },
  { original := ⟨53011, by norm_num⟩, p := 654187, hp := Block52992.hp654187, r := 4832, t := 4336, hrt := by decide, hc1 := Block52992.hc1654187, hpExp := Block52992.hpExp654187, ht := by decide },
  { original := ⟨53012, by norm_num⟩, p := 654191, hp := Block52992.hp654191, r := 541506, t := 463367, hrt := by decide, hc1 := Block52992.hc1654191, hpExp := Block52992.hpExp654191, ht := by decide },
  { original := ⟨53013, by norm_num⟩, p := 654209, hp := Block52992.hp654209, r := 43923, t := 466252, hrt := by decide, hc1 := Block52992.hc1654209, hpExp := Block52992.hpExp654209, ht := by decide },
  { original := ⟨53014, by norm_num⟩, p := 654223, hp := Block52992.hp654223, r := 318369, t := 104889, hrt := by decide, hc1 := Block52992.hc1654223, hpExp := Block52992.hpExp654223, ht := by decide },
  { original := ⟨53015, by norm_num⟩, p := 654229, hp := Block52992.hp654229, r := 428373, t := 237117, hrt := by decide, hc1 := Block52992.hc1654229, hpExp := Block52992.hpExp654229, ht := by decide },
  { original := ⟨53016, by norm_num⟩, p := 654233, hp := Block52992.hp654233, r := 134470, t := 536388, hrt := by decide, hc1 := Block52992.hc1654233, hpExp := Block52992.hpExp654233, ht := by decide },
  { original := ⟨53017, by norm_num⟩, p := 654257, hp := Block52992.hp654257, r := 105877, t := 249872, hrt := by decide, hc1 := Block52992.hc1654257, hpExp := Block52992.hpExp654257, ht := by decide },
  { original := ⟨53018, by norm_num⟩, p := 654293, hp := Block52992.hp654293, r := 321913, t := 296948, hrt := by decide, hc1 := Block52992.hc1654293, hpExp := Block52992.hpExp654293, ht := by decide },
  { original := ⟨53019, by norm_num⟩, p := 654301, hp := Block52992.hp654301, r := 134569, t := 165320, hrt := by decide, hc1 := Block52992.hc1654301, hpExp := Block52992.hpExp654301, ht := by decide },
  { original := ⟨53020, by norm_num⟩, p := 654301, hp := Block52992.hp654301, r := 197074, t := 346448, hrt := by decide, hc1 := Block52992.hc1654301, hpExp := Block52992.hpExp654301, ht := by decide },
  { original := ⟨53021, by norm_num⟩, p := 654301, hp := Block52992.hp654301, r := 268509, t := 142533, hrt := by decide, hc1 := Block52992.hc1654301, hpExp := Block52992.hpExp654301, ht := by decide },
  { original := ⟨53022, by norm_num⟩, p := 654307, hp := Block52992.hp654307, r := 266909, t := 58296, hrt := by decide, hc1 := Block52992.hc1654307, hpExp := Block52992.hpExp654307, ht := by decide },
  { original := ⟨53023, by norm_num⟩, p := 654307, hp := Block52992.hp654307, r := 269651, t := 143456, hrt := by decide, hc1 := Block52992.hc1654307, hpExp := Block52992.hpExp654307, ht := by decide },
  { original := ⟨53024, by norm_num⟩, p := 654307, hp := Block52992.hp654307, r := 379993, t := 452555, hrt := by decide, hc1 := Block52992.hc1654307, hpExp := Block52992.hpExp654307, ht := by decide },
  { original := ⟨53025, by norm_num⟩, p := 654323, hp := Block52992.hp654323, r := 575255, t := 545615, hrt := by decide, hc1 := Block52992.hc1654323, hpExp := Block52992.hpExp654323, ht := by decide },
  { original := ⟨53026, by norm_num⟩, p := 654343, hp := Block52992.hp654343, r := 66767, t := 197987, hrt := by decide, hc1 := Block52992.hc1654343, hpExp := Block52992.hpExp654343, ht := by decide },
  { original := ⟨53027, by norm_num⟩, p := 654371, hp := Block52992.hp654371, r := 18450, t := 572576, hrt := by decide, hc1 := Block52992.hc1654371, hpExp := Block52992.hpExp654371, ht := by decide },
  { original := ⟨53028, by norm_num⟩, p := 654371, hp := Block52992.hp654371, r := 195358, t := 374125, hrt := by decide, hc1 := Block52992.hc1654371, hpExp := Block52992.hpExp654371, ht := by decide },
  { original := ⟨53029, by norm_num⟩, p := 654371, hp := Block52992.hp654371, r := 500505, t := 362041, hrt := by decide, hc1 := Block52992.hc1654371, hpExp := Block52992.hpExp654371, ht := by decide },
  { original := ⟨53030, by norm_num⟩, p := 654397, hp := Block52992.hp654397, r := 237624, t := 180686, hrt := by decide, hc1 := Block52992.hc1654397, hpExp := Block52992.hpExp654397, ht := by decide },
  { original := ⟨53031, by norm_num⟩, p := 654421, hp := Block52992.hp654421, r := 447167, t := 426139, hrt := by decide, hc1 := Block52992.hc1654421, hpExp := Block52992.hpExp654421, ht := by decide },
  { original := ⟨53032, by norm_num⟩, p := 654491, hp := Block52992.hp654491, r := 357385, t := 332587, hrt := by decide, hc1 := Block52992.hc1654491, hpExp := Block52992.hpExp654491, ht := by decide },
  { original := ⟨53033, by norm_num⟩, p := 654509, hp := Block52992.hp654509, r := 115617, t := 18329, hrt := by decide, hc1 := Block52992.hc1654509, hpExp := Block52992.hpExp654509, ht := by decide },
  { original := ⟨53034, by norm_num⟩, p := 654509, hp := Block52992.hp654509, r := 137636, t := 641888, hrt := by decide, hc1 := Block52992.hc1654509, hpExp := Block52992.hpExp654509, ht := by decide },
  { original := ⟨53035, by norm_num⟩, p := 654509, hp := Block52992.hp654509, r := 421019, t := 648801, hrt := by decide, hc1 := Block52992.hc1654509, hpExp := Block52992.hpExp654509, ht := by decide },
  { original := ⟨53036, by norm_num⟩, p := 654539, hp := Block52992.hp654539, r := 569411, t := 74892, hrt := by decide, hc1 := Block52992.hc1654539, hpExp := Block52992.hpExp654539, ht := by decide },
  { original := ⟨53037, by norm_num⟩, p := 654553, hp := Block52992.hp654553, r := 107543, t := 292419, hrt := by decide, hc1 := Block52992.hc1654553, hpExp := Block52992.hpExp654553, ht := by decide },
  { original := ⟨53038, by norm_num⟩, p := 654553, hp := Block52992.hp654553, r := 377935, t := 273048, hrt := by decide, hc1 := Block52992.hc1654553, hpExp := Block52992.hpExp654553, ht := by decide },
  { original := ⟨53039, by norm_num⟩, p := 654553, hp := Block52992.hp654553, r := 480307, t := 89086, hrt := by decide, hc1 := Block52992.hc1654553, hpExp := Block52992.hpExp654553, ht := by decide },
  { original := ⟨53040, by norm_num⟩, p := 654571, hp := Block52992.hp654571, r := 526424, t := 33568, hrt := by decide, hc1 := Block52992.hc1654571, hpExp := Block52992.hpExp654571, ht := by decide },
  { original := ⟨53041, by norm_num⟩, p := 654587, hp := Block52992.hp654587, r := 379262, t := 515959, hrt := by decide, hc1 := Block52992.hc1654587, hpExp := Block52992.hpExp654587, ht := by decide },
  { original := ⟨53042, by norm_num⟩, p := 654587, hp := Block52992.hp654587, r := 462448, t := 194007, hrt := by decide, hc1 := Block52992.hc1654587, hpExp := Block52992.hpExp654587, ht := by decide },
  { original := ⟨53043, by norm_num⟩, p := 654587, hp := Block52992.hp654587, r := 474778, t := 599208, hrt := by decide, hc1 := Block52992.hc1654587, hpExp := Block52992.hpExp654587, ht := by decide },
  { original := ⟨53044, by norm_num⟩, p := 654593, hp := Block52992.hp654593, r := 44021, t := 45329, hrt := by decide, hc1 := Block52992.hc1654593, hpExp := Block52992.hpExp654593, ht := by decide },
  { original := ⟨53045, by norm_num⟩, p := 654593, hp := Block52992.hp654593, r := 434706, t := 243755, hrt := by decide, hc1 := Block52992.hc1654593, hpExp := Block52992.hpExp654593, ht := by decide },
  { original := ⟨53046, by norm_num⟩, p := 654593, hp := Block52992.hp654593, r := 459518, t := 365509, hrt := by decide, hc1 := Block52992.hc1654593, hpExp := Block52992.hpExp654593, ht := by decide },
  { original := ⟨53047, by norm_num⟩, p := 654601, hp := Block52992.hp654601, r := 186492, t := 480341, hrt := by decide, hc1 := Block52992.hc1654601, hpExp := Block52992.hpExp654601, ht := by decide },
  { original := ⟨53048, by norm_num⟩, p := 654611, hp := Block52992.hp654611, r := 86479, t := 573706, hrt := by decide, hc1 := Block52992.hc1654611, hpExp := Block52992.hpExp654611, ht := by decide },
  { original := ⟨53049, by norm_num⟩, p := 654613, hp := Block52992.hp654613, r := 175530, t := 570703, hrt := by decide, hc1 := Block52992.hc1654613, hpExp := Block52992.hpExp654613, ht := by decide },
  { original := ⟨53050, by norm_num⟩, p := 654623, hp := Block52992.hp654623, r := 489997, t := 573653, hrt := by decide, hc1 := Block52992.hc1654623, hpExp := Block52992.hpExp654623, ht := by decide },
  { original := ⟨53051, by norm_num⟩, p := 654629, hp := Block52992.hp654629, r := 447052, t := 218250, hrt := by decide, hc1 := Block52992.hc1654629, hpExp := Block52992.hpExp654629, ht := by decide },
  { original := ⟨53052, by norm_num⟩, p := 654679, hp := Block52992.hp654679, r := 160211, t := 420385, hrt := by decide, hc1 := Block52992.hc1654679, hpExp := Block52992.hpExp654679, ht := by decide },
  { original := ⟨53053, by norm_num⟩, p := 654679, hp := Block52992.hp654679, r := 176401, t := 554558, hrt := by decide, hc1 := Block52992.hc1654679, hpExp := Block52992.hpExp654679, ht := by decide },
  { original := ⟨53054, by norm_num⟩, p := 654679, hp := Block52992.hp654679, r := 412357, t := 334415, hrt := by decide, hc1 := Block52992.hc1654679, hpExp := Block52992.hpExp654679, ht := by decide },
  { original := ⟨53055, by norm_num⟩, p := 654697, hp := Block52992.hp654697, r := 560881, t := 381926, hrt := by decide, hc1 := Block52992.hc1654697, hpExp := Block52992.hpExp654697, ht := by decide },
  { original := ⟨53056, by norm_num⟩, p := 654727, hp := Block52992.hp654727, r := 273737, t := 112636, hrt := by decide, hc1 := Block52992.hc1654727, hpExp := Block52992.hpExp654727, ht := by decide },
  { original := ⟨53057, by norm_num⟩, p := 654767, hp := Block52992.hp654767, r := 436655, t := 631870, hrt := by decide, hc1 := Block52992.hc1654767, hpExp := Block52992.hpExp654767, ht := by decide },
  { original := ⟨53058, by norm_num⟩, p := 654779, hp := Block52992.hp654779, r := 459199, t := 255914, hrt := by decide, hc1 := Block52992.hc1654779, hpExp := Block52992.hpExp654779, ht := by decide },
  { original := ⟨53059, by norm_num⟩, p := 654781, hp := Block52992.hp654781, r := 472968, t := 534325, hrt := by decide, hc1 := Block52992.hc1654781, hpExp := Block52992.hpExp654781, ht := by decide },
  { original := ⟨53060, by norm_num⟩, p := 654781, hp := Block52992.hp654781, r := 508977, t := 84313, hrt := by decide, hc1 := Block52992.hc1654781, hpExp := Block52992.hpExp654781, ht := by decide },
  { original := ⟨53061, by norm_num⟩, p := 654781, hp := Block52992.hp654781, r := 608069, t := 36143, hrt := by decide, hc1 := Block52992.hc1654781, hpExp := Block52992.hpExp654781, ht := by decide },
  { original := ⟨53062, by norm_num⟩, p := 654799, hp := Block52992.hp654799, r := 494292, t := 6696, hrt := by decide, hc1 := Block52992.hc1654799, hpExp := Block52992.hpExp654799, ht := by decide },
  { original := ⟨53063, by norm_num⟩, p := 654803, hp := Block52992.hp654803, r := 146048, t := 456612, hrt := by decide, hc1 := Block52992.hc1654803, hpExp := Block52992.hpExp654803, ht := by decide },
  { original := ⟨53064, by norm_num⟩, p := 654821, hp := Block52992.hp654821, r := 158186, t := 26673, hrt := by decide, hc1 := Block52992.hc1654821, hpExp := Block52992.hpExp654821, ht := by decide },
  { original := ⟨53065, by norm_num⟩, p := 654827, hp := Block52992.hp654827, r := 456625, t := 402668, hrt := by decide, hc1 := Block52992.hc1654827, hpExp := Block52992.hpExp654827, ht := by decide },
  { original := ⟨53066, by norm_num⟩, p := 654839, hp := Block52992.hp654839, r := 177818, t := 440522, hrt := by decide, hc1 := Block52992.hc1654839, hpExp := Block52992.hpExp654839, ht := by decide },
  { original := ⟨53067, by norm_num⟩, p := 654839, hp := Block52992.hp654839, r := 239860, t := 180607, hrt := by decide, hc1 := Block52992.hc1654839, hpExp := Block52992.hpExp654839, ht := by decide },
  { original := ⟨53068, by norm_num⟩, p := 654839, hp := Block52992.hp654839, r := 475469, t := 33710, hrt := by decide, hc1 := Block52992.hc1654839, hpExp := Block52992.hpExp654839, ht := by decide },
  { original := ⟨53069, by norm_num⟩, p := 654853, hp := Block52992.hp654853, r := 332421, t := 313186, hrt := by decide, hc1 := Block52992.hc1654853, hpExp := Block52992.hpExp654853, ht := by decide },
  { original := ⟨53070, by norm_num⟩, p := 654853, hp := Block52992.hp654853, r := 482275, t := 406999, hrt := by decide, hc1 := Block52992.hc1654853, hpExp := Block52992.hpExp654853, ht := by decide },
  { original := ⟨53071, by norm_num⟩, p := 654853, hp := Block52992.hp654853, r := 508407, t := 589521, hrt := by decide, hc1 := Block52992.hc1654853, hpExp := Block52992.hpExp654853, ht := by decide },
  { original := ⟨53072, by norm_num⟩, p := 654877, hp := Block52992.hp654877, r := 440012, t := 543574, hrt := by decide, hc1 := Block52992.hc1654877, hpExp := Block52992.hpExp654877, ht := by decide },
  { original := ⟨53073, by norm_num⟩, p := 654923, hp := Block52992.hp654923, r := 89898, t := 572853, hrt := by decide, hc1 := Block52992.hc1654923, hpExp := Block52992.hpExp654923, ht := by decide },
  { original := ⟨53074, by norm_num⟩, p := 654931, hp := Block52992.hp654931, r := 575032, t := 102777, hrt := by decide, hc1 := Block52992.hc1654931, hpExp := Block52992.hpExp654931, ht := by decide },
  { original := ⟨53075, by norm_num⟩, p := 654991, hp := Block52992.hp654991, r := 492034, t := 649547, hrt := by decide, hc1 := Block52992.hc1654991, hpExp := Block52992.hpExp654991, ht := by decide },
  { original := ⟨53076, by norm_num⟩, p := 655001, hp := Block52992.hp655001, r := 558881, t := 197734, hrt := by decide, hc1 := Block52992.hc1655001, hpExp := Block52992.hpExp655001, ht := by decide },
  { original := ⟨53077, by norm_num⟩, p := 655003, hp := Block52992.hp655003, r := 232578, t := 211545, hrt := by decide, hc1 := Block52992.hc1655003, hpExp := Block52992.hpExp655003, ht := by decide },
  { original := ⟨53078, by norm_num⟩, p := 655043, hp := Block52992.hp655043, r := 587851, t := 283260, hrt := by decide, hc1 := Block52992.hc1655043, hpExp := Block52992.hpExp655043, ht := by decide },
  { original := ⟨53079, by norm_num⟩, p := 655087, hp := Block52992.hp655087, r := 139540, t := 195651, hrt := by decide, hc1 := Block52992.hc1655087, hpExp := Block52992.hpExp655087, ht := by decide },
  { original := ⟨53080, by norm_num⟩, p := 655181, hp := Block52992.hp655181, r := 619702, t := 513112, hrt := by decide, hc1 := Block52992.hc1655181, hpExp := Block52992.hpExp655181, ht := by decide },
  { original := ⟨53081, by norm_num⟩, p := 655219, hp := Block52992.hp655219, r := 136379, t := 445097, hrt := by decide, hc1 := Block52992.hc1655219, hpExp := Block52992.hpExp655219, ht := by decide },
  { original := ⟨53082, by norm_num⟩, p := 655223, hp := Block52992.hp655223, r := 15620, t := 91174, hrt := by decide, hc1 := Block52992.hc1655223, hpExp := Block52992.hpExp655223, ht := by decide },
  { original := ⟨53083, by norm_num⟩, p := 655229, hp := Block52992.hp655229, r := 112954, t := 349042, hrt := by decide, hc1 := Block52992.hc1655229, hpExp := Block52992.hpExp655229, ht := by decide },
  { original := ⟨53084, by norm_num⟩, p := 655229, hp := Block52992.hp655229, r := 119533, t := 94833, hrt := by decide, hc1 := Block52992.hc1655229, hpExp := Block52992.hpExp655229, ht := by decide },
  { original := ⟨53085, by norm_num⟩, p := 655229, hp := Block52992.hp655229, r := 560882, t := 211354, hrt := by decide, hc1 := Block52992.hc1655229, hpExp := Block52992.hpExp655229, ht := by decide },
  { original := ⟨53086, by norm_num⟩, p := 655241, hp := Block52992.hp655241, r := 315557, t := 250651, hrt := by decide, hc1 := Block52992.hc1655241, hpExp := Block52992.hpExp655241, ht := by decide },
  { original := ⟨53087, by norm_num⟩, p := 655243, hp := Block52992.hp655243, r := 49608, t := 624374, hrt := by decide, hc1 := Block52992.hc1655243, hpExp := Block52992.hpExp655243, ht := by decide },
  { original := ⟨53088, by norm_num⟩, p := 655243, hp := Block52992.hp655243, r := 57012, t := 314611, hrt := by decide, hc1 := Block52992.hc1655243, hpExp := Block52992.hpExp655243, ht := by decide },
  { original := ⟨53089, by norm_num⟩, p := 655243, hp := Block52992.hp655243, r := 134020, t := 371501, hrt := by decide, hc1 := Block52992.hc1655243, hpExp := Block52992.hpExp655243, ht := by decide },
  { original := ⟨53090, by norm_num⟩, p := 655261, hp := Block52992.hp655261, r := 169942, t := 370066, hrt := by decide, hc1 := Block52992.hc1655261, hpExp := Block52992.hpExp655261, ht := by decide },
  { original := ⟨53091, by norm_num⟩, p := 655267, hp := Block52992.hp655267, r := 360249, t := 210621, hrt := by decide, hc1 := Block52992.hc1655267, hpExp := Block52992.hpExp655267, ht := by decide },
  { original := ⟨53092, by norm_num⟩, p := 655267, hp := Block52992.hp655267, r := 468313, t := 508783, hrt := by decide, hc1 := Block52992.hc1655267, hpExp := Block52992.hpExp655267, ht := by decide },
  { original := ⟨53093, by norm_num⟩, p := 655267, hp := Block52992.hp655267, r := 492018, t := 591130, hrt := by decide, hc1 := Block52992.hc1655267, hpExp := Block52992.hpExp655267, ht := by decide },
  { original := ⟨53094, by norm_num⟩, p := 655283, hp := Block52992.hp655283, r := 428375, t := 360094, hrt := by decide, hc1 := Block52992.hc1655283, hpExp := Block52992.hpExp655283, ht := by decide },
  { original := ⟨53095, by norm_num⟩, p := 655289, hp := Block52992.hp655289, r := 528182, t := 91559, hrt := by decide, hc1 := Block52992.hc1655289, hpExp := Block52992.hpExp655289, ht := by decide },
  { original := ⟨53096, by norm_num⟩, p := 655301, hp := Block52992.hp655301, r := 622619, t := 492018, hrt := by decide, hc1 := Block52992.hc1655301, hpExp := Block52992.hpExp655301, ht := by decide },
  { original := ⟨53097, by norm_num⟩, p := 655331, hp := Block52992.hp655331, r := 550220, t := 286856, hrt := by decide, hc1 := Block52992.hc1655331, hpExp := Block52992.hpExp655331, ht := by decide },
  { original := ⟨53098, by norm_num⟩, p := 655337, hp := Block52992.hp655337, r := 32204, t := 58264, hrt := by decide, hc1 := Block52992.hc1655337, hpExp := Block52992.hpExp655337, ht := by decide },
  { original := ⟨53099, by norm_num⟩, p := 655387, hp := Block52992.hp655387, r := 155762, t := 455569, hrt := by decide, hc1 := Block52992.hc1655387, hpExp := Block52992.hpExp655387, ht := by decide },
  { original := ⟨53100, by norm_num⟩, p := 655399, hp := Block52992.hp655399, r := 180560, t := 396546, hrt := by decide, hc1 := Block52992.hc1655399, hpExp := Block52992.hpExp655399, ht := by decide },
  { original := ⟨53101, by norm_num⟩, p := 655439, hp := Block52992.hp655439, r := 137681, t := 531074, hrt := by decide, hc1 := Block52992.hc1655439, hpExp := Block52992.hpExp655439, ht := by decide },
  { original := ⟨53102, by norm_num⟩, p := 655453, hp := Block52992.hp655453, r := 434078, t := 574017, hrt := by decide, hc1 := Block52992.hc1655453, hpExp := Block52992.hpExp655453, ht := by decide },
  { original := ⟨53103, by norm_num⟩, p := 655471, hp := Block52992.hp655471, r := 62859, t := 168975, hrt := by decide, hc1 := Block52992.hc1655471, hpExp := Block52992.hpExp655471, ht := by decide },
  { original := ⟨53104, by norm_num⟩, p := 655507, hp := Block52992.hp655507, r := 326106, t := 350257, hrt := by decide, hc1 := Block52992.hc1655507, hpExp := Block52992.hpExp655507, ht := by decide },
  { original := ⟨53105, by norm_num⟩, p := 655511, hp := Block52992.hp655511, r := 473992, t := 269332, hrt := by decide, hc1 := Block52992.hc1655511, hpExp := Block52992.hpExp655511, ht := by decide },
  { original := ⟨53106, by norm_num⟩, p := 655517, hp := Block52992.hp655517, r := 613419, t := 546702, hrt := by decide, hc1 := Block52992.hc1655517, hpExp := Block52992.hpExp655517, ht := by decide },
  { original := ⟨53107, by norm_num⟩, p := 655531, hp := Block52992.hp655531, r := 411307, t := 228822, hrt := by decide, hc1 := Block52992.hc1655531, hpExp := Block52992.hpExp655531, ht := by decide },
  { original := ⟨53108, by norm_num⟩, p := 655547, hp := Block52992.hp655547, r := 248339, t := 630328, hrt := by decide, hc1 := Block52992.hc1655547, hpExp := Block52992.hpExp655547, ht := by decide },
  { original := ⟨53109, by norm_num⟩, p := 655559, hp := Block52992.hp655559, r := 49545, t := 149486, hrt := by decide, hc1 := Block52992.hc1655559, hpExp := Block52992.hpExp655559, ht := by decide },
  { original := ⟨53110, by norm_num⟩, p := 655579, hp := Block52992.hp655579, r := 216289, t := 469285, hrt := by decide, hc1 := Block52992.hc1655579, hpExp := Block52992.hpExp655579, ht := by decide },
  { original := ⟨53111, by norm_num⟩, p := 655597, hp := Block52992.hp655597, r := 200707, t := 491310, hrt := by decide, hc1 := Block52992.hc1655597, hpExp := Block52992.hpExp655597, ht := by decide },
  { original := ⟨53112, by norm_num⟩, p := 655601, hp := Block52992.hp655601, r := 619443, t := 491411, hrt := by decide, hc1 := Block52992.hc1655601, hpExp := Block52992.hpExp655601, ht := by decide },
  { original := ⟨53113, by norm_num⟩, p := 655637, hp := Block52992.hp655637, r := 69147, t := 289531, hrt := by decide, hc1 := Block52992.hc1655637, hpExp := Block52992.hpExp655637, ht := by decide },
  { original := ⟨53114, by norm_num⟩, p := 655649, hp := Block52992.hp655649, r := 329836, t := 144002, hrt := by decide, hc1 := Block52992.hc1655649, hpExp := Block52992.hpExp655649, ht := by decide },
  { original := ⟨53115, by norm_num⟩, p := 655723, hp := Block52992.hp655723, r := 629377, t := 212268, hrt := by decide, hc1 := Block52992.hc1655723, hpExp := Block52992.hpExp655723, ht := by decide },
  { original := ⟨53116, by norm_num⟩, p := 655727, hp := Block52992.hp655727, r := 486867, t := 4776, hrt := by decide, hc1 := Block52992.hc1655727, hpExp := Block52992.hpExp655727, ht := by decide },
  { original := ⟨53117, by norm_num⟩, p := 655757, hp := Block52992.hp655757, r := 378211, t := 351329, hrt := by decide, hc1 := Block52992.hc1655757, hpExp := Block52992.hpExp655757, ht := by decide },
  { original := ⟨53118, by norm_num⟩, p := 655757, hp := Block52992.hp655757, r := 458278, t := 254447, hrt := by decide, hc1 := Block52992.hc1655757, hpExp := Block52992.hpExp655757, ht := by decide },
  { original := ⟨53119, by norm_num⟩, p := 655757, hp := Block52992.hp655757, r := 562156, t := 49981, hrt := by decide, hc1 := Block52992.hc1655757, hpExp := Block52992.hpExp655757, ht := by decide },
  { original := ⟨53120, by norm_num⟩, p := 655807, hp := Block52992.hp655807, r := 599172, t := 362278, hrt := by decide, hc1 := Block52992.hc1655807, hpExp := Block52992.hpExp655807, ht := by decide },
  { original := ⟨53121, by norm_num⟩, p := 655859, hp := Block52992.hp655859, r := 224724, t := 510819, hrt := by decide, hc1 := Block52992.hc1655859, hpExp := Block52992.hpExp655859, ht := by decide },
  { original := ⟨53122, by norm_num⟩, p := 655901, hp := Block52992.hp655901, r := 8730, t := 192175, hrt := by decide, hc1 := Block52992.hc1655901, hpExp := Block52992.hpExp655901, ht := by decide },
  { original := ⟨53123, by norm_num⟩, p := 655909, hp := Block52992.hp655909, r := 56681, t := 497062, hrt := by decide, hc1 := Block52992.hc1655909, hpExp := Block52992.hpExp655909, ht := by decide },
  { original := ⟨53124, by norm_num⟩, p := 655909, hp := Block52992.hp655909, r := 461556, t := 576583, hrt := by decide, hc1 := Block52992.hc1655909, hpExp := Block52992.hpExp655909, ht := by decide },
  { original := ⟨53125, by norm_num⟩, p := 655909, hp := Block52992.hp655909, r := 555558, t := 238173, hrt := by decide, hc1 := Block52992.hc1655909, hpExp := Block52992.hpExp655909, ht := by decide },
  { original := ⟨53126, by norm_num⟩, p := 655913, hp := Block52992.hp655913, r := 41187, t := 32042, hrt := by decide, hc1 := Block52992.hc1655913, hpExp := Block52992.hpExp655913, ht := by decide },
  { original := ⟨53127, by norm_num⟩, p := 655927, hp := Block52992.hp655927, r := 542410, t := 522598, hrt := by decide, hc1 := Block52992.hc1655927, hpExp := Block52992.hpExp655927, ht := by decide },
  { original := ⟨53128, by norm_num⟩, p := 655961, hp := Block52992.hp655961, r := 355456, t := 90475, hrt := by decide, hc1 := Block52992.hc1655961, hpExp := Block52992.hpExp655961, ht := by decide },
  { original := ⟨53129, by norm_num⟩, p := 655961, hp := Block52992.hp655961, r := 504203, t := 537365, hrt := by decide, hc1 := Block52992.hc1655961, hpExp := Block52992.hpExp655961, ht := by decide },
  { original := ⟨53130, by norm_num⟩, p := 655961, hp := Block52992.hp655961, r := 652529, t := 28121, hrt := by decide, hc1 := Block52992.hc1655961, hpExp := Block52992.hpExp655961, ht := by decide },
  { original := ⟨53131, by norm_num⟩, p := 655987, hp := Block52992.hp655987, r := 652460, t := 253436, hrt := by decide, hc1 := Block52992.hc1655987, hpExp := Block52992.hpExp655987, ht := by decide },
  { original := ⟨53132, by norm_num⟩, p := 656023, hp := Block52992.hp656023, r := 206424, t := 386758, hrt := by decide, hc1 := Block52992.hc1656023, hpExp := Block52992.hpExp656023, ht := by decide },
  { original := ⟨53133, by norm_num⟩, p := 656039, hp := Block52992.hp656039, r := 146705, t := 246301, hrt := by decide, hc1 := Block52992.hc1656039, hpExp := Block52992.hpExp656039, ht := by decide },
  { original := ⟨53134, by norm_num⟩, p := 656077, hp := Block52992.hp656077, r := 194311, t := 424680, hrt := by decide, hc1 := Block52992.hc1656077, hpExp := Block52992.hpExp656077, ht := by decide },
  { original := ⟨53135, by norm_num⟩, p := 656113, hp := Block52992.hp656113, r := 122381, t := 326224, hrt := by decide, hc1 := Block52992.hc1656113, hpExp := Block52992.hpExp656113, ht := by decide },
  { original := ⟨53136, by norm_num⟩, p := 656119, hp := Block52992.hp656119, r := 92723, t := 83005, hrt := by decide, hc1 := Block52992.hc1656119, hpExp := Block52992.hpExp656119, ht := by decide },
  { original := ⟨53137, by norm_num⟩, p := 656147, hp := Block52992.hp656147, r := 73762, t := 615766, hrt := by decide, hc1 := Block52992.hc1656147, hpExp := Block52992.hpExp656147, ht := by decide },
  { original := ⟨53138, by norm_num⟩, p := 656171, hp := Block52992.hp656171, r := 482074, t := 23425, hrt := by decide, hc1 := Block52992.hc1656171, hpExp := Block52992.hpExp656171, ht := by decide },
  { original := ⟨53139, by norm_num⟩, p := 656237, hp := Block52992.hp656237, r := 228012, t := 216731, hrt := by decide, hc1 := Block52992.hc1656237, hpExp := Block52992.hpExp656237, ht := by decide },
  { original := ⟨53140, by norm_num⟩, p := 656237, hp := Block52992.hp656237, r := 279923, t := 559370, hrt := by decide, hc1 := Block52992.hc1656237, hpExp := Block52992.hpExp656237, ht := by decide },
  { original := ⟨53141, by norm_num⟩, p := 656237, hp := Block52992.hp656237, r := 615096, t := 536373, hrt := by decide, hc1 := Block52992.hc1656237, hpExp := Block52992.hpExp656237, ht := by decide },
  { original := ⟨53142, by norm_num⟩, p := 656267, hp := Block52992.hp656267, r := 260446, t := 313127, hrt := by decide, hc1 := Block52992.hc1656267, hpExp := Block52992.hpExp656267, ht := by decide },
  { original := ⟨53143, by norm_num⟩, p := 656273, hp := Block52992.hp656273, r := 263760, t := 500816, hrt := by decide, hc1 := Block52992.hc1656273, hpExp := Block52992.hpExp656273, ht := by decide },
  { original := ⟨53144, by norm_num⟩, p := 656291, hp := Block52992.hp656291, r := 440523, t := 244297, hrt := by decide, hc1 := Block52992.hc1656291, hpExp := Block52992.hpExp656291, ht := by decide },
  { original := ⟨53145, by norm_num⟩, p := 656297, hp := Block52992.hp656297, r := 191265, t := 245165, hrt := by decide, hc1 := Block52992.hc1656297, hpExp := Block52992.hpExp656297, ht := by decide },
  { original := ⟨53146, by norm_num⟩, p := 656303, hp := Block52992.hp656303, r := 185512, t := 205196, hrt := by decide, hc1 := Block52992.hc1656303, hpExp := Block52992.hpExp656303, ht := by decide },
  { original := ⟨53147, by norm_num⟩, p := 656311, hp := Block52992.hp656311, r := 314079, t := 327316, hrt := by decide, hc1 := Block52992.hc1656311, hpExp := Block52992.hpExp656311, ht := by decide },
  { original := ⟨53148, by norm_num⟩, p := 656311, hp := Block52992.hp656311, r := 359356, t := 160018, hrt := by decide, hc1 := Block52992.hc1656311, hpExp := Block52992.hpExp656311, ht := by decide },
  { original := ⟨53149, by norm_num⟩, p := 656311, hp := Block52992.hp656311, r := 516735, t := 168977, hrt := by decide, hc1 := Block52992.hc1656311, hpExp := Block52992.hpExp656311, ht := by decide },
  { original := ⟨53150, by norm_num⟩, p := 656323, hp := Block52992.hp656323, r := 575906, t := 122646, hrt := by decide, hc1 := Block52992.hc1656323, hpExp := Block52992.hpExp656323, ht := by decide },
  { original := ⟨53151, by norm_num⟩, p := 656329, hp := Block52992.hp656329, r := 546834, t := 598025, hrt := by decide, hc1 := Block52992.hc1656329, hpExp := Block52992.hpExp656329, ht := by decide },
  { original := ⟨53152, by norm_num⟩, p := 656333, hp := Block52992.hp656333, r := 583720, t := 29089, hrt := by decide, hc1 := Block52992.hc1656333, hpExp := Block52992.hpExp656333, ht := by decide },
  { original := ⟨53153, by norm_num⟩, p := 656347, hp := Block52992.hp656347, r := 192259, t := 56341, hrt := by decide, hc1 := Block52992.hc1656347, hpExp := Block52992.hpExp656347, ht := by decide },
  { original := ⟨53154, by norm_num⟩, p := 656371, hp := Block52992.hp656371, r := 540178, t := 282252, hrt := by decide, hc1 := Block52992.hc1656371, hpExp := Block52992.hpExp656371, ht := by decide },
  { original := ⟨53155, by norm_num⟩, p := 656377, hp := Block52992.hp656377, r := 198443, t := 84820, hrt := by decide, hc1 := Block52992.hc1656377, hpExp := Block52992.hpExp656377, ht := by decide },
  { original := ⟨53156, by norm_num⟩, p := 656389, hp := Block52992.hp656389, r := 559038, t := 309748, hrt := by decide, hc1 := Block52992.hc1656389, hpExp := Block52992.hpExp656389, ht := by decide },
  { original := ⟨53157, by norm_num⟩, p := 656429, hp := Block52992.hp656429, r := 514232, t := 74529, hrt := by decide, hc1 := Block52992.hc1656429, hpExp := Block52992.hpExp656429, ht := by decide },
  { original := ⟨53158, by norm_num⟩, p := 656459, hp := Block52992.hp656459, r := 210250, t := 355838, hrt := by decide, hc1 := Block52992.hc1656459, hpExp := Block52992.hpExp656459, ht := by decide },
  { original := ⟨53159, by norm_num⟩, p := 656471, hp := Block52992.hp656471, r := 481600, t := 346338, hrt := by decide, hc1 := Block52992.hc1656471, hpExp := Block52992.hpExp656471, ht := by decide },
  { original := ⟨53160, by norm_num⟩, p := 656519, hp := Block52992.hp656519, r := 117008, t := 38611, hrt := by decide, hc1 := Block52992.hc1656519, hpExp := Block52992.hpExp656519, ht := by decide },
  { original := ⟨53161, by norm_num⟩, p := 656519, hp := Block52992.hp656519, r := 359322, t := 449501, hrt := by decide, hc1 := Block52992.hc1656519, hpExp := Block52992.hpExp656519, ht := by decide },
  { original := ⟨53162, by norm_num⟩, p := 656519, hp := Block52992.hp656519, r := 427828, t := 168407, hrt := by decide, hc1 := Block52992.hc1656519, hpExp := Block52992.hpExp656519, ht := by decide },
  { original := ⟨53163, by norm_num⟩, p := 656527, hp := Block52992.hp656527, r := 413410, t := 273349, hrt := by decide, hc1 := Block52992.hc1656527, hpExp := Block52992.hpExp656527, ht := by decide },
  { original := ⟨53164, by norm_num⟩, p := 656527, hp := Block52992.hp656527, r := 437281, t := 139920, hrt := by decide, hc1 := Block52992.hc1656527, hpExp := Block52992.hpExp656527, ht := by decide },
  { original := ⟨53165, by norm_num⟩, p := 656527, hp := Block52992.hp656527, r := 523190, t := 243258, hrt := by decide, hc1 := Block52992.hc1656527, hpExp := Block52992.hpExp656527, ht := by decide },
  { original := ⟨53166, by norm_num⟩, p := 656561, hp := Block52992.hp656561, r := 128792, t := 61957, hrt := by decide, hc1 := Block52992.hc1656561, hpExp := Block52992.hpExp656561, ht := by decide },
  { original := ⟨53167, by norm_num⟩, p := 656587, hp := Block52992.hp656587, r := 276042, t := 363020, hrt := by decide, hc1 := Block52992.hc1656587, hpExp := Block52992.hpExp656587, ht := by decide },
  { original := ⟨53168, by norm_num⟩, p := 656599, hp := Block52992.hp656599, r := 62845, t := 36791, hrt := by decide, hc1 := Block52992.hc1656599, hpExp := Block52992.hpExp656599, ht := by decide },
  { original := ⟨53169, by norm_num⟩, p := 656701, hp := Block52992.hp656701, r := 249356, t := 346345, hrt := by decide, hc1 := Block52992.hc1656701, hpExp := Block52992.hpExp656701, ht := by decide },
  { original := ⟨53170, by norm_num⟩, p := 656737, hp := Block52992.hp656737, r := 547676, t := 13748, hrt := by decide, hc1 := Block52992.hc1656737, hpExp := Block52992.hpExp656737, ht := by decide },
  { original := ⟨53171, by norm_num⟩, p := 656741, hp := Block52992.hp656741, r := 97024, t := 451295, hrt := by decide, hc1 := Block52992.hc1656741, hpExp := Block52992.hpExp656741, ht := by decide },
  { original := ⟨53172, by norm_num⟩, p := 656771, hp := Block52992.hp656771, r := 539304, t := 541832, hrt := by decide, hc1 := Block52992.hc1656771, hpExp := Block52992.hpExp656771, ht := by decide },
  { original := ⟨53173, by norm_num⟩, p := 656783, hp := Block52992.hp656783, r := 267581, t := 130897, hrt := by decide, hc1 := Block52992.hc1656783, hpExp := Block52992.hpExp656783, ht := by decide },
  { original := ⟨53174, by norm_num⟩, p := 656791, hp := Block52992.hp656791, r := 396176, t := 92111, hrt := by decide, hc1 := Block52992.hc1656791, hpExp := Block52992.hpExp656791, ht := by decide },
  { original := ⟨53175, by norm_num⟩, p := 656819, hp := Block52992.hp656819, r := 99113, t := 260091, hrt := by decide, hc1 := Block52992.hc1656819, hpExp := Block52992.hpExp656819, ht := by decide },
  { original := ⟨53176, by norm_num⟩, p := 656833, hp := Block52992.hp656833, r := 10749, t := 103304, hrt := by decide, hc1 := Block52992.hc1656833, hpExp := Block52992.hpExp656833, ht := by decide },
  { original := ⟨53177, by norm_num⟩, p := 656839, hp := Block52992.hp656839, r := 407132, t := 439427, hrt := by decide, hc1 := Block52992.hc1656839, hpExp := Block52992.hpExp656839, ht := by decide },
  { original := ⟨53178, by norm_num⟩, p := 656891, hp := Block52992.hp656891, r := 149276, t := 301486, hrt := by decide, hc1 := Block52992.hc1656891, hpExp := Block52992.hpExp656891, ht := by decide },
  { original := ⟨53179, by norm_num⟩, p := 656891, hp := Block52992.hp656891, r := 363015, t := 51547, hrt := by decide, hc1 := Block52992.hc1656891, hpExp := Block52992.hpExp656891, ht := by decide },
  { original := ⟨53180, by norm_num⟩, p := 656891, hp := Block52992.hp656891, r := 397910, t := 303858, hrt := by decide, hc1 := Block52992.hc1656891, hpExp := Block52992.hpExp656891, ht := by decide },
  { original := ⟨53181, by norm_num⟩, p := 656917, hp := Block52992.hp656917, r := 213022, t := 276230, hrt := by decide, hc1 := Block52992.hc1656917, hpExp := Block52992.hpExp656917, ht := by decide },
  { original := ⟨53182, by norm_num⟩, p := 656923, hp := Block52992.hp656923, r := 317031, t := 627431, hrt := by decide, hc1 := Block52992.hc1656923, hpExp := Block52992.hpExp656923, ht := by decide },
  { original := ⟨53183, by norm_num⟩, p := 656939, hp := Block52992.hp656939, r := 469241, t := 75841, hrt := by decide, hc1 := Block52992.hc1656939, hpExp := Block52992.hpExp656939, ht := by decide },
  { original := ⟨53184, by norm_num⟩, p := 656959, hp := Block52992.hp656959, r := 334349, t := 102233, hrt := by decide, hc1 := Block52992.hc1656959, hpExp := Block52992.hpExp656959, ht := by decide },
  { original := ⟨53185, by norm_num⟩, p := 656977, hp := Block52992.hp656977, r := 172077, t := 75594, hrt := by decide, hc1 := Block52992.hc1656977, hpExp := Block52992.hpExp656977, ht := by decide },
  { original := ⟨53186, by norm_num⟩, p := 656989, hp := Block52992.hp656989, r := 316581, t := 500734, hrt := by decide, hc1 := Block52992.hc1656989, hpExp := Block52992.hpExp656989, ht := by decide },
  { original := ⟨53187, by norm_num⟩, p := 656993, hp := Block52992.hp656993, r := 310139, t := 493822, hrt := by decide, hc1 := Block52992.hc1656993, hpExp := Block52992.hpExp656993, ht := by decide },
  { original := ⟨53188, by norm_num⟩, p := 657017, hp := Block52992.hp657017, r := 607921, t := 359025, hrt := by decide, hc1 := Block52992.hc1657017, hpExp := Block52992.hpExp657017, ht := by decide },
  { original := ⟨53189, by norm_num⟩, p := 657029, hp := Block52992.hp657029, r := 184612, t := 274736, hrt := by decide, hc1 := Block52992.hc1657029, hpExp := Block52992.hpExp657029, ht := by decide },
  { original := ⟨53190, by norm_num⟩, p := 657049, hp := Block52992.hp657049, r := 438421, t := 218027, hrt := by decide, hc1 := Block52992.hc1657049, hpExp := Block52992.hpExp657049, ht := by decide },
  { original := ⟨53191, by norm_num⟩, p := 657049, hp := Block52992.hp657049, r := 458661, t := 358801, hrt := by decide, hc1 := Block52992.hc1657049, hpExp := Block52992.hpExp657049, ht := by decide },
  { original := ⟨53192, by norm_num⟩, p := 657049, hp := Block52992.hp657049, r := 536525, t := 80221, hrt := by decide, hc1 := Block52992.hc1657049, hpExp := Block52992.hpExp657049, ht := by decide },
  { original := ⟨53193, by norm_num⟩, p := 657089, hp := Block52992.hp657089, r := 147748, t := 406590, hrt := by decide, hc1 := Block52992.hc1657089, hpExp := Block52992.hpExp657089, ht := by decide },
  { original := ⟨53194, by norm_num⟩, p := 657091, hp := Block52992.hp657091, r := 43267, t := 80277, hrt := by decide, hc1 := Block52992.hc1657091, hpExp := Block52992.hpExp657091, ht := by decide },
  { original := ⟨53195, by norm_num⟩, p := 657091, hp := Block52992.hp657091, r := 276955, t := 326078, hrt := by decide, hc1 := Block52992.hc1657091, hpExp := Block52992.hpExp657091, ht := by decide },
  { original := ⟨53196, by norm_num⟩, p := 657091, hp := Block52992.hp657091, r := 346402, t := 250736, hrt := by decide, hc1 := Block52992.hc1657091, hpExp := Block52992.hpExp657091, ht := by decide },
  { original := ⟨53197, by norm_num⟩, p := 657113, hp := Block52992.hp657113, r := 624678, t := 545672, hrt := by decide, hc1 := Block52992.hc1657113, hpExp := Block52992.hpExp657113, ht := by decide },
  { original := ⟨53198, by norm_num⟩, p := 657121, hp := Block52992.hp657121, r := 552210, t := 114009, hrt := by decide, hc1 := Block52992.hc1657121, hpExp := Block52992.hpExp657121, ht := by decide },
  { original := ⟨53199, by norm_num⟩, p := 657131, hp := Block52992.hp657131, r := 469029, t := 177647, hrt := by decide, hc1 := Block52992.hc1657131, hpExp := Block52992.hpExp657131, ht := by decide },
  { original := ⟨53200, by norm_num⟩, p := 657187, hp := Block52992.hp657187, r := 183713, t := 289485, hrt := by decide, hc1 := Block52992.hc1657187, hpExp := Block52992.hpExp657187, ht := by decide },
  { original := ⟨53201, by norm_num⟩, p := 657193, hp := Block52992.hp657193, r := 63713, t := 136535, hrt := by decide, hc1 := Block52992.hc1657193, hpExp := Block52992.hpExp657193, ht := by decide },
  { original := ⟨53202, by norm_num⟩, p := 657197, hp := Block52992.hp657197, r := 640409, t := 548004, hrt := by decide, hc1 := Block52992.hc1657197, hpExp := Block52992.hpExp657197, ht := by decide },
  { original := ⟨53203, by norm_num⟩, p := 657233, hp := Block52992.hp657233, r := 554053, t := 209740, hrt := by decide, hc1 := Block52992.hc1657233, hpExp := Block52992.hpExp657233, ht := by decide },
  { original := ⟨53204, by norm_num⟩, p := 657281, hp := Block52992.hp657281, r := 317796, t := 364711, hrt := by decide, hc1 := Block52992.hc1657281, hpExp := Block52992.hpExp657281, ht := by decide },
  { original := ⟨53205, by norm_num⟩, p := 657289, hp := Block52992.hp657289, r := 198561, t := 489381, hrt := by decide, hc1 := Block52992.hc1657289, hpExp := Block52992.hpExp657289, ht := by decide },
  { original := ⟨53206, by norm_num⟩, p := 657299, hp := Block52992.hp657299, r := 535612, t := 234372, hrt := by decide, hc1 := Block52992.hc1657299, hpExp := Block52992.hpExp657299, ht := by decide },
  { original := ⟨53207, by norm_num⟩, p := 657311, hp := Block52992.hp657311, r := 459705, t := 357969, hrt := by decide, hc1 := Block52992.hc1657311, hpExp := Block52992.hpExp657311, ht := by decide },
  { original := ⟨53208, by norm_num⟩, p := 657313, hp := Block52992.hp657313, r := 398045, t := 526691, hrt := by decide, hc1 := Block52992.hc1657313, hpExp := Block52992.hpExp657313, ht := by decide },
  { original := ⟨53209, by norm_num⟩, p := 657323, hp := Block52992.hp657323, r := 54787, t := 450176, hrt := by decide, hc1 := Block52992.hc1657323, hpExp := Block52992.hpExp657323, ht := by decide },
  { original := ⟨53210, by norm_num⟩, p := 657323, hp := Block52992.hp657323, r := 215352, t := 116843, hrt := by decide, hc1 := Block52992.hc1657323, hpExp := Block52992.hpExp657323, ht := by decide },
  { original := ⟨53211, by norm_num⟩, p := 657323, hp := Block52992.hp657323, r := 328160, t := 90304, hrt := by decide, hc1 := Block52992.hc1657323, hpExp := Block52992.hpExp657323, ht := by decide },
  { original := ⟨53212, by norm_num⟩, p := 657347, hp := Block52992.hp657347, r := 184932, t := 299944, hrt := by decide, hc1 := Block52992.hc1657347, hpExp := Block52992.hpExp657347, ht := by decide },
  { original := ⟨53213, by norm_num⟩, p := 657361, hp := Block52992.hp657361, r := 245174, t := 430423, hrt := by decide, hc1 := Block52992.hc1657361, hpExp := Block52992.hpExp657361, ht := by decide },
  { original := ⟨53214, by norm_num⟩, p := 657383, hp := Block52992.hp657383, r := 156170, t := 235281, hrt := by decide, hc1 := Block52992.hc1657383, hpExp := Block52992.hpExp657383, ht := by decide },
  { original := ⟨53215, by norm_num⟩, p := 657403, hp := Block52992.hp657403, r := 262704, t := 183873, hrt := by decide, hc1 := Block52992.hc1657403, hpExp := Block52992.hpExp657403, ht := by decide },
  { original := ⟨53216, by norm_num⟩, p := 657403, hp := Block52992.hp657403, r := 405391, t := 183631, hrt := by decide, hc1 := Block52992.hc1657403, hpExp := Block52992.hpExp657403, ht := by decide },
  { original := ⟨53217, by norm_num⟩, p := 657403, hp := Block52992.hp657403, r := 429584, t := 289899, hrt := by decide, hc1 := Block52992.hc1657403, hpExp := Block52992.hpExp657403, ht := by decide },
  { original := ⟨53218, by norm_num⟩, p := 657439, hp := Block52992.hp657439, r := 147769, t := 329442, hrt := by decide, hc1 := Block52992.hc1657439, hpExp := Block52992.hpExp657439, ht := by decide },
  { original := ⟨53219, by norm_num⟩, p := 657473, hp := Block52992.hp657473, r := 183173, t := 180848, hrt := by decide, hc1 := Block52992.hc1657473, hpExp := Block52992.hpExp657473, ht := by decide },
  { original := ⟨53220, by norm_num⟩, p := 657493, hp := Block52992.hp657493, r := 249963, t := 105371, hrt := by decide, hc1 := Block52992.hc1657493, hpExp := Block52992.hpExp657493, ht := by decide },
  { original := ⟨53221, by norm_num⟩, p := 657499, hp := Block52992.hp657499, r := 582890, t := 577135, hrt := by decide, hc1 := Block52992.hc1657499, hpExp := Block52992.hpExp657499, ht := by decide },
  { original := ⟨53222, by norm_num⟩, p := 657523, hp := Block52992.hp657523, r := 126347, t := 353988, hrt := by decide, hc1 := Block52992.hc1657523, hpExp := Block52992.hpExp657523, ht := by decide },
  { original := ⟨53223, by norm_num⟩, p := 657523, hp := Block52992.hp657523, r := 371378, t := 586998, hrt := by decide, hc1 := Block52992.hc1657523, hpExp := Block52992.hpExp657523, ht := by decide },
  { original := ⟨53224, by norm_num⟩, p := 657523, hp := Block52992.hp657523, r := 523344, t := 374060, hrt := by decide, hc1 := Block52992.hc1657523, hpExp := Block52992.hpExp657523, ht := by decide },
  { original := ⟨53225, by norm_num⟩, p := 657529, hp := Block52992.hp657529, r := 425070, t := 616855, hrt := by decide, hc1 := Block52992.hc1657529, hpExp := Block52992.hpExp657529, ht := by decide },
  { original := ⟨53226, by norm_num⟩, p := 657529, hp := Block52992.hp657529, r := 431090, t := 645306, hrt := by decide, hc1 := Block52992.hc1657529, hpExp := Block52992.hpExp657529, ht := by decide },
  { original := ⟨53227, by norm_num⟩, p := 657529, hp := Block52992.hp657529, r := 483441, t := 52897, hrt := by decide, hc1 := Block52992.hc1657529, hpExp := Block52992.hpExp657529, ht := by decide },
  { original := ⟨53228, by norm_num⟩, p := 657539, hp := Block52992.hp657539, r := 320072, t := 593967, hrt := by decide, hc1 := Block52992.hc1657539, hpExp := Block52992.hpExp657539, ht := by decide },
  { original := ⟨53229, by norm_num⟩, p := 657557, hp := Block52992.hp657557, r := 138941, t := 181925, hrt := by decide, hc1 := Block52992.hc1657557, hpExp := Block52992.hpExp657557, ht := by decide },
  { original := ⟨53230, by norm_num⟩, p := 657581, hp := Block52992.hp657581, r := 225894, t := 411211, hrt := by decide, hc1 := Block52992.hc1657581, hpExp := Block52992.hpExp657581, ht := by decide },
  { original := ⟨53231, by norm_num⟩, p := 657581, hp := Block52992.hp657581, r := 580731, t := 268329, hrt := by decide, hc1 := Block52992.hc1657581, hpExp := Block52992.hpExp657581, ht := by decide },
  { original := ⟨53232, by norm_num⟩, p := 657581, hp := Block52992.hp657581, r := 612331, t := 635622, hrt := by decide, hc1 := Block52992.hc1657581, hpExp := Block52992.hpExp657581, ht := by decide },
  { original := ⟨53233, by norm_num⟩, p := 657583, hp := Block52992.hp657583, r := 39005, t := 536706, hrt := by decide, hc1 := Block52992.hc1657583, hpExp := Block52992.hpExp657583, ht := by decide },
  { original := ⟨53234, by norm_num⟩, p := 657589, hp := Block52992.hp657589, r := 2338, t := 400452, hrt := by decide, hc1 := Block52992.hc1657589, hpExp := Block52992.hpExp657589, ht := by decide },
  { original := ⟨53235, by norm_num⟩, p := 657607, hp := Block52992.hp657607, r := 138803, t := 548015, hrt := by decide, hc1 := Block52992.hc1657607, hpExp := Block52992.hpExp657607, ht := by decide },
  { original := ⟨53236, by norm_num⟩, p := 657617, hp := Block52992.hp657617, r := 406036, t := 36570, hrt := by decide, hc1 := Block52992.hc1657617, hpExp := Block52992.hpExp657617, ht := by decide },
  { original := ⟨53237, by norm_num⟩, p := 657653, hp := Block52992.hp657653, r := 12687, t := 440373, hrt := by decide, hc1 := Block52992.hc1657653, hpExp := Block52992.hpExp657653, ht := by decide },
  { original := ⟨53238, by norm_num⟩, p := 657653, hp := Block52992.hp657653, r := 406248, t := 141245, hrt := by decide, hc1 := Block52992.hc1657653, hpExp := Block52992.hpExp657653, ht := by decide },
  { original := ⟨53239, by norm_num⟩, p := 657653, hp := Block52992.hp657653, r := 517860, t := 76035, hrt := by decide, hc1 := Block52992.hc1657653, hpExp := Block52992.hpExp657653, ht := by decide },
  { original := ⟨53240, by norm_num⟩, p := 657659, hp := Block52992.hp657659, r := 163097, t := 360658, hrt := by decide, hc1 := Block52992.hc1657659, hpExp := Block52992.hpExp657659, ht := by decide },
  { original := ⟨53241, by norm_num⟩, p := 657661, hp := Block52992.hp657661, r := 334428, t := 433703, hrt := by decide, hc1 := Block52992.hc1657661, hpExp := Block52992.hpExp657661, ht := by decide },
  { original := ⟨53242, by norm_num⟩, p := 657703, hp := Block52992.hp657703, r := 59825, t := 343375, hrt := by decide, hc1 := Block52992.hc1657703, hpExp := Block52992.hpExp657703, ht := by decide },
  { original := ⟨53243, by norm_num⟩, p := 657793, hp := Block52992.hp657793, r := 7443, t := 222597, hrt := by decide, hc1 := Block52992.hc1657793, hpExp := Block52992.hpExp657793, ht := by decide },
  { original := ⟨53244, by norm_num⟩, p := 657827, hp := Block52992.hp657827, r := 130308, t := 525020, hrt := by decide, hc1 := Block52992.hc1657827, hpExp := Block52992.hpExp657827, ht := by decide },
  { original := ⟨53245, by norm_num⟩, p := 657841, hp := Block52992.hp657841, r := 91059, t := 592070, hrt := by decide, hc1 := Block52992.hc1657841, hpExp := Block52992.hpExp657841, ht := by decide },
  { original := ⟨53246, by norm_num⟩, p := 657863, hp := Block52992.hp657863, r := 107189, t := 436473, hrt := by decide, hc1 := Block52992.hc1657863, hpExp := Block52992.hpExp657863, ht := by decide },
  { original := ⟨53247, by norm_num⟩, p := 657893, hp := Block52992.hp657893, r := 587271, t := 503780, hrt := by decide, hc1 := Block52992.hc1657893, hpExp := Block52992.hpExp657893, ht := by decide },
  { original := ⟨53248, by norm_num⟩, p := 657911, hp := Block52992.hp657911, r := 52416, t := 557776, hrt := by decide, hc1 := Block52992.hc1657911, hpExp := Block52992.hpExp657911, ht := by decide },
  { original := ⟨53249, by norm_num⟩, p := 657911, hp := Block52992.hp657911, r := 314177, t := 26949, hrt := by decide, hc1 := Block52992.hc1657911, hpExp := Block52992.hpExp657911, ht := by decide },
  { original := ⟨53250, by norm_num⟩, p := 657911, hp := Block52992.hp657911, r := 358001, t := 73186, hrt := by decide, hc1 := Block52992.hc1657911, hpExp := Block52992.hpExp657911, ht := by decide },
  { original := ⟨53251, by norm_num⟩, p := 657929, hp := Block52992.hp657929, r := 518928, t := 605000, hrt := by decide, hc1 := Block52992.hc1657929, hpExp := Block52992.hpExp657929, ht := by decide },
  { original := ⟨53252, by norm_num⟩, p := 657931, hp := Block52992.hp657931, r := 451711, t := 158302, hrt := by decide, hc1 := Block52992.hc1657931, hpExp := Block52992.hpExp657931, ht := by decide },
  { original := ⟨53253, by norm_num⟩, p := 657959, hp := Block52992.hp657959, r := 121790, t := 51586, hrt := by decide, hc1 := Block52992.hc1657959, hpExp := Block52992.hpExp657959, ht := by decide },
  { original := ⟨53254, by norm_num⟩, p := 657959, hp := Block52992.hp657959, r := 215844, t := 149404, hrt := by decide, hc1 := Block52992.hc1657959, hpExp := Block52992.hpExp657959, ht := by decide },
  { original := ⟨53255, by norm_num⟩, p := 657959, hp := Block52992.hp657959, r := 592667, t := 456969, hrt := by decide, hc1 := Block52992.hc1657959, hpExp := Block52992.hpExp657959, ht := by decide },
  { original := ⟨53256, by norm_num⟩, p := 657983, hp := Block52992.hp657983, r := 498745, t := 373549, hrt := by decide, hc1 := Block52992.hc1657983, hpExp := Block52992.hpExp657983, ht := by decide },
  { original := ⟨53257, by norm_num⟩, p := 658001, hp := Block52992.hp658001, r := 502108, t := 242053, hrt := by decide, hc1 := Block52992.hc1658001, hpExp := Block52992.hpExp658001, ht := by decide },
  { original := ⟨53258, by norm_num⟩, p := 658043, hp := Block52992.hp658043, r := 308436, t := 249902, hrt := by decide, hc1 := Block52992.hc1658043, hpExp := Block52992.hpExp658043, ht := by decide },
  { original := ⟨53259, by norm_num⟩, p := 658051, hp := Block52992.hp658051, r := 259499, t := 291561, hrt := by decide, hc1 := Block52992.hc1658051, hpExp := Block52992.hpExp658051, ht := by decide },
  { original := ⟨53260, by norm_num⟩, p := 658057, hp := Block52992.hp658057, r := 481448, t := 486280, hrt := by decide, hc1 := Block52992.hc1658057, hpExp := Block52992.hpExp658057, ht := by decide },
  { original := ⟨53261, by norm_num⟩, p := 658111, hp := Block52992.hp658111, r := 371666, t := 329818, hrt := by decide, hc1 := Block52992.hc1658111, hpExp := Block52992.hpExp658111, ht := by decide },
  { original := ⟨53262, by norm_num⟩, p := 658117, hp := Block52992.hp658117, r := 287659, t := 578085, hrt := by decide, hc1 := Block52992.hc1658117, hpExp := Block52992.hpExp658117, ht := by decide },
  { original := ⟨53263, by norm_num⟩, p := 658123, hp := Block52992.hp658123, r := 44297, t := 343183, hrt := by decide, hc1 := Block52992.hc1658123, hpExp := Block52992.hpExp658123, ht := by decide },
  { original := ⟨53264, by norm_num⟩, p := 658127, hp := Block52992.hp658127, r := 111945, t := 467336, hrt := by decide, hc1 := Block52992.hc1658127, hpExp := Block52992.hpExp658127, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime52992 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert52992 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert52992_original : CertSeq 52992 cert52992 := by intro i; fin_cases i <;> rfl

theorem cert52992_rawRoot (i : Fin 256) : rawEval (cert52992 i).p (cert52992 i).r = 0 := by
  exact cert_rawRoot (cert52992 i)

@[simp] theorem prime52992_absNorm (i : Fin 256) :
    (prime52992 i).asIdeal.absNorm = (cert52992 i).p := by
  simp [prime52992]

@[simp] theorem prime52992_inertiaDeg (i : Fin 256) :
    (prime52992 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime52992]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert52992_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert52992_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime52992_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime52992_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
