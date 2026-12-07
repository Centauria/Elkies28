import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block40192
theorem hp483491 : Nat.Prime 483491 := by norm_num
theorem hc1483491 : (K28Cubic.c1 : ZMod 483491) ≠ 0 := by decide
theorem hpExp483491 : ¬ 483491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 483491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp483499 : Nat.Prime 483499 := by norm_num
theorem hc1483499 : (K28Cubic.c1 : ZMod 483499) ≠ 0 := by decide
theorem hpExp483499 : ¬ 483499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 483499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp483503 : Nat.Prime 483503 := by norm_num
theorem hc1483503 : (K28Cubic.c1 : ZMod 483503) ≠ 0 := by decide
theorem hpExp483503 : ¬ 483503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 483503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp483523 : Nat.Prime 483523 := by norm_num
theorem hc1483523 : (K28Cubic.c1 : ZMod 483523) ≠ 0 := by decide
theorem hpExp483523 : ¬ 483523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 483523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp483541 : Nat.Prime 483541 := by norm_num
theorem hc1483541 : (K28Cubic.c1 : ZMod 483541) ≠ 0 := by decide
theorem hpExp483541 : ¬ 483541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 483541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp483551 : Nat.Prime 483551 := by norm_num
theorem hc1483551 : (K28Cubic.c1 : ZMod 483551) ≠ 0 := by decide
theorem hpExp483551 : ¬ 483551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 483551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp483557 : Nat.Prime 483557 := by norm_num
theorem hc1483557 : (K28Cubic.c1 : ZMod 483557) ≠ 0 := by decide
theorem hpExp483557 : ¬ 483557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 483557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp483563 : Nat.Prime 483563 := by norm_num
theorem hc1483563 : (K28Cubic.c1 : ZMod 483563) ≠ 0 := by decide
theorem hpExp483563 : ¬ 483563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 483563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp483577 : Nat.Prime 483577 := by norm_num
theorem hc1483577 : (K28Cubic.c1 : ZMod 483577) ≠ 0 := by decide
theorem hpExp483577 : ¬ 483577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 483577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp483619 : Nat.Prime 483619 := by norm_num
theorem hc1483619 : (K28Cubic.c1 : ZMod 483619) ≠ 0 := by decide
theorem hpExp483619 : ¬ 483619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 483619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp483629 : Nat.Prime 483629 := by norm_num
theorem hc1483629 : (K28Cubic.c1 : ZMod 483629) ≠ 0 := by decide
theorem hpExp483629 : ¬ 483629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 483629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp483643 : Nat.Prime 483643 := by norm_num
theorem hc1483643 : (K28Cubic.c1 : ZMod 483643) ≠ 0 := by decide
theorem hpExp483643 : ¬ 483643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 483643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp483649 : Nat.Prime 483649 := by norm_num
theorem hc1483649 : (K28Cubic.c1 : ZMod 483649) ≠ 0 := by decide
theorem hpExp483649 : ¬ 483649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 483649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp483697 : Nat.Prime 483697 := by norm_num
theorem hc1483697 : (K28Cubic.c1 : ZMod 483697) ≠ 0 := by decide
theorem hpExp483697 : ¬ 483697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 483697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp483709 : Nat.Prime 483709 := by norm_num
theorem hc1483709 : (K28Cubic.c1 : ZMod 483709) ≠ 0 := by decide
theorem hpExp483709 : ¬ 483709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 483709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp483719 : Nat.Prime 483719 := by norm_num
theorem hc1483719 : (K28Cubic.c1 : ZMod 483719) ≠ 0 := by decide
theorem hpExp483719 : ¬ 483719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 483719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp483727 : Nat.Prime 483727 := by norm_num
theorem hc1483727 : (K28Cubic.c1 : ZMod 483727) ≠ 0 := by decide
theorem hpExp483727 : ¬ 483727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 483727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp483733 : Nat.Prime 483733 := by norm_num
theorem hc1483733 : (K28Cubic.c1 : ZMod 483733) ≠ 0 := by decide
theorem hpExp483733 : ¬ 483733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 483733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp483751 : Nat.Prime 483751 := by norm_num
theorem hc1483751 : (K28Cubic.c1 : ZMod 483751) ≠ 0 := by decide
theorem hpExp483751 : ¬ 483751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 483751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp483761 : Nat.Prime 483761 := by norm_num
theorem hc1483761 : (K28Cubic.c1 : ZMod 483761) ≠ 0 := by decide
theorem hpExp483761 : ¬ 483761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 483761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp483767 : Nat.Prime 483767 := by norm_num
theorem hc1483767 : (K28Cubic.c1 : ZMod 483767) ≠ 0 := by decide
theorem hpExp483767 : ¬ 483767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 483767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp483787 : Nat.Prime 483787 := by norm_num
theorem hc1483787 : (K28Cubic.c1 : ZMod 483787) ≠ 0 := by decide
theorem hpExp483787 : ¬ 483787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 483787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp483809 : Nat.Prime 483809 := by norm_num
theorem hc1483809 : (K28Cubic.c1 : ZMod 483809) ≠ 0 := by decide
theorem hpExp483809 : ¬ 483809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 483809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp483811 : Nat.Prime 483811 := by norm_num
theorem hc1483811 : (K28Cubic.c1 : ZMod 483811) ≠ 0 := by decide
theorem hpExp483811 : ¬ 483811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 483811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp483829 : Nat.Prime 483829 := by norm_num
theorem hc1483829 : (K28Cubic.c1 : ZMod 483829) ≠ 0 := by decide
theorem hpExp483829 : ¬ 483829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 483829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp483839 : Nat.Prime 483839 := by norm_num
theorem hc1483839 : (K28Cubic.c1 : ZMod 483839) ≠ 0 := by decide
theorem hpExp483839 : ¬ 483839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 483839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp483853 : Nat.Prime 483853 := by norm_num
theorem hc1483853 : (K28Cubic.c1 : ZMod 483853) ≠ 0 := by decide
theorem hpExp483853 : ¬ 483853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 483853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp483863 : Nat.Prime 483863 := by norm_num
theorem hc1483863 : (K28Cubic.c1 : ZMod 483863) ≠ 0 := by decide
theorem hpExp483863 : ¬ 483863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 483863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp483869 : Nat.Prime 483869 := by norm_num
theorem hc1483869 : (K28Cubic.c1 : ZMod 483869) ≠ 0 := by decide
theorem hpExp483869 : ¬ 483869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 483869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp483883 : Nat.Prime 483883 := by norm_num
theorem hc1483883 : (K28Cubic.c1 : ZMod 483883) ≠ 0 := by decide
theorem hpExp483883 : ¬ 483883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 483883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp483907 : Nat.Prime 483907 := by norm_num
theorem hc1483907 : (K28Cubic.c1 : ZMod 483907) ≠ 0 := by decide
theorem hpExp483907 : ¬ 483907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 483907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp483937 : Nat.Prime 483937 := by norm_num
theorem hc1483937 : (K28Cubic.c1 : ZMod 483937) ≠ 0 := by decide
theorem hpExp483937 : ¬ 483937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 483937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp483953 : Nat.Prime 483953 := by norm_num
theorem hc1483953 : (K28Cubic.c1 : ZMod 483953) ≠ 0 := by decide
theorem hpExp483953 : ¬ 483953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 483953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp483971 : Nat.Prime 483971 := by norm_num
theorem hc1483971 : (K28Cubic.c1 : ZMod 483971) ≠ 0 := by decide
theorem hpExp483971 : ¬ 483971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 483971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp483991 : Nat.Prime 483991 := by norm_num
theorem hc1483991 : (K28Cubic.c1 : ZMod 483991) ≠ 0 := by decide
theorem hpExp483991 : ¬ 483991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 483991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp484019 : Nat.Prime 484019 := by norm_num
theorem hc1484019 : (K28Cubic.c1 : ZMod 484019) ≠ 0 := by decide
theorem hpExp484019 : ¬ 484019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 484019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp484037 : Nat.Prime 484037 := by norm_num
theorem hc1484037 : (K28Cubic.c1 : ZMod 484037) ≠ 0 := by decide
theorem hpExp484037 : ¬ 484037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 484037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp484061 : Nat.Prime 484061 := by norm_num
theorem hc1484061 : (K28Cubic.c1 : ZMod 484061) ≠ 0 := by decide
theorem hpExp484061 : ¬ 484061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 484061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp484067 : Nat.Prime 484067 := by norm_num
theorem hc1484067 : (K28Cubic.c1 : ZMod 484067) ≠ 0 := by decide
theorem hpExp484067 : ¬ 484067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 484067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp484111 : Nat.Prime 484111 := by norm_num
theorem hc1484111 : (K28Cubic.c1 : ZMod 484111) ≠ 0 := by decide
theorem hpExp484111 : ¬ 484111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 484111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp484117 : Nat.Prime 484117 := by norm_num
theorem hc1484117 : (K28Cubic.c1 : ZMod 484117) ≠ 0 := by decide
theorem hpExp484117 : ¬ 484117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 484117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp484123 : Nat.Prime 484123 := by norm_num
theorem hc1484123 : (K28Cubic.c1 : ZMod 484123) ≠ 0 := by decide
theorem hpExp484123 : ¬ 484123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 484123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp484151 : Nat.Prime 484151 := by norm_num
theorem hc1484151 : (K28Cubic.c1 : ZMod 484151) ≠ 0 := by decide
theorem hpExp484151 : ¬ 484151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 484151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp484171 : Nat.Prime 484171 := by norm_num
theorem hc1484171 : (K28Cubic.c1 : ZMod 484171) ≠ 0 := by decide
theorem hpExp484171 : ¬ 484171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 484171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp484181 : Nat.Prime 484181 := by norm_num
theorem hc1484181 : (K28Cubic.c1 : ZMod 484181) ≠ 0 := by decide
theorem hpExp484181 : ¬ 484181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 484181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp484193 : Nat.Prime 484193 := by norm_num
theorem hc1484193 : (K28Cubic.c1 : ZMod 484193) ≠ 0 := by decide
theorem hpExp484193 : ¬ 484193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 484193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp484201 : Nat.Prime 484201 := by norm_num
theorem hc1484201 : (K28Cubic.c1 : ZMod 484201) ≠ 0 := by decide
theorem hpExp484201 : ¬ 484201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 484201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp484207 : Nat.Prime 484207 := by norm_num
theorem hc1484207 : (K28Cubic.c1 : ZMod 484207) ≠ 0 := by decide
theorem hpExp484207 : ¬ 484207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 484207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp484229 : Nat.Prime 484229 := by norm_num
theorem hc1484229 : (K28Cubic.c1 : ZMod 484229) ≠ 0 := by decide
theorem hpExp484229 : ¬ 484229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 484229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp484259 : Nat.Prime 484259 := by norm_num
theorem hc1484259 : (K28Cubic.c1 : ZMod 484259) ≠ 0 := by decide
theorem hpExp484259 : ¬ 484259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 484259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp484283 : Nat.Prime 484283 := by norm_num
theorem hc1484283 : (K28Cubic.c1 : ZMod 484283) ≠ 0 := by decide
theorem hpExp484283 : ¬ 484283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 484283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp484301 : Nat.Prime 484301 := by norm_num
theorem hc1484301 : (K28Cubic.c1 : ZMod 484301) ≠ 0 := by decide
theorem hpExp484301 : ¬ 484301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 484301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp484327 : Nat.Prime 484327 := by norm_num
theorem hc1484327 : (K28Cubic.c1 : ZMod 484327) ≠ 0 := by decide
theorem hpExp484327 : ¬ 484327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 484327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp484361 : Nat.Prime 484361 := by norm_num
theorem hc1484361 : (K28Cubic.c1 : ZMod 484361) ≠ 0 := by decide
theorem hpExp484361 : ¬ 484361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 484361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp484369 : Nat.Prime 484369 := by norm_num
theorem hc1484369 : (K28Cubic.c1 : ZMod 484369) ≠ 0 := by decide
theorem hpExp484369 : ¬ 484369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 484369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp484373 : Nat.Prime 484373 := by norm_num
theorem hc1484373 : (K28Cubic.c1 : ZMod 484373) ≠ 0 := by decide
theorem hpExp484373 : ¬ 484373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 484373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp484397 : Nat.Prime 484397 := by norm_num
theorem hc1484397 : (K28Cubic.c1 : ZMod 484397) ≠ 0 := by decide
theorem hpExp484397 : ¬ 484397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 484397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp484411 : Nat.Prime 484411 := by norm_num
theorem hc1484411 : (K28Cubic.c1 : ZMod 484411) ≠ 0 := by decide
theorem hpExp484411 : ¬ 484411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 484411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp484439 : Nat.Prime 484439 := by norm_num
theorem hc1484439 : (K28Cubic.c1 : ZMod 484439) ≠ 0 := by decide
theorem hpExp484439 : ¬ 484439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 484439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp484447 : Nat.Prime 484447 := by norm_num
theorem hc1484447 : (K28Cubic.c1 : ZMod 484447) ≠ 0 := by decide
theorem hpExp484447 : ¬ 484447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 484447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp484457 : Nat.Prime 484457 := by norm_num
theorem hc1484457 : (K28Cubic.c1 : ZMod 484457) ≠ 0 := by decide
theorem hpExp484457 : ¬ 484457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 484457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp484459 : Nat.Prime 484459 := by norm_num
theorem hc1484459 : (K28Cubic.c1 : ZMod 484459) ≠ 0 := by decide
theorem hpExp484459 : ¬ 484459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 484459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp484487 : Nat.Prime 484487 := by norm_num
theorem hc1484487 : (K28Cubic.c1 : ZMod 484487) ≠ 0 := by decide
theorem hpExp484487 : ¬ 484487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 484487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp484489 : Nat.Prime 484489 := by norm_num
theorem hc1484489 : (K28Cubic.c1 : ZMod 484489) ≠ 0 := by decide
theorem hpExp484489 : ¬ 484489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 484489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp484577 : Nat.Prime 484577 := by norm_num
theorem hc1484577 : (K28Cubic.c1 : ZMod 484577) ≠ 0 := by decide
theorem hpExp484577 : ¬ 484577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 484577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp484609 : Nat.Prime 484609 := by norm_num
theorem hc1484609 : (K28Cubic.c1 : ZMod 484609) ≠ 0 := by decide
theorem hpExp484609 : ¬ 484609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 484609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp484613 : Nat.Prime 484613 := by norm_num
theorem hc1484613 : (K28Cubic.c1 : ZMod 484613) ≠ 0 := by decide
theorem hpExp484613 : ¬ 484613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 484613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp484643 : Nat.Prime 484643 := by norm_num
theorem hc1484643 : (K28Cubic.c1 : ZMod 484643) ≠ 0 := by decide
theorem hpExp484643 : ¬ 484643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 484643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp484691 : Nat.Prime 484691 := by norm_num
theorem hc1484691 : (K28Cubic.c1 : ZMod 484691) ≠ 0 := by decide
theorem hpExp484691 : ¬ 484691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 484691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp484733 : Nat.Prime 484733 := by norm_num
theorem hc1484733 : (K28Cubic.c1 : ZMod 484733) ≠ 0 := by decide
theorem hpExp484733 : ¬ 484733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 484733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp484763 : Nat.Prime 484763 := by norm_num
theorem hc1484763 : (K28Cubic.c1 : ZMod 484763) ≠ 0 := by decide
theorem hpExp484763 : ¬ 484763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 484763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp484769 : Nat.Prime 484769 := by norm_num
theorem hc1484769 : (K28Cubic.c1 : ZMod 484769) ≠ 0 := by decide
theorem hpExp484769 : ¬ 484769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 484769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp484829 : Nat.Prime 484829 := by norm_num
theorem hc1484829 : (K28Cubic.c1 : ZMod 484829) ≠ 0 := by decide
theorem hpExp484829 : ¬ 484829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 484829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp484853 : Nat.Prime 484853 := by norm_num
theorem hc1484853 : (K28Cubic.c1 : ZMod 484853) ≠ 0 := by decide
theorem hpExp484853 : ¬ 484853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 484853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp484867 : Nat.Prime 484867 := by norm_num
theorem hc1484867 : (K28Cubic.c1 : ZMod 484867) ≠ 0 := by decide
theorem hpExp484867 : ¬ 484867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 484867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp484927 : Nat.Prime 484927 := by norm_num
theorem hc1484927 : (K28Cubic.c1 : ZMod 484927) ≠ 0 := by decide
theorem hpExp484927 : ¬ 484927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 484927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp484987 : Nat.Prime 484987 := by norm_num
theorem hc1484987 : (K28Cubic.c1 : ZMod 484987) ≠ 0 := by decide
theorem hpExp484987 : ¬ 484987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 484987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp485063 : Nat.Prime 485063 := by norm_num
theorem hc1485063 : (K28Cubic.c1 : ZMod 485063) ≠ 0 := by decide
theorem hpExp485063 : ¬ 485063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 485063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp485081 : Nat.Prime 485081 := by norm_num
theorem hc1485081 : (K28Cubic.c1 : ZMod 485081) ≠ 0 := by decide
theorem hpExp485081 : ¬ 485081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 485081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp485101 : Nat.Prime 485101 := by norm_num
theorem hc1485101 : (K28Cubic.c1 : ZMod 485101) ≠ 0 := by decide
theorem hpExp485101 : ¬ 485101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 485101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp485113 : Nat.Prime 485113 := by norm_num
theorem hc1485113 : (K28Cubic.c1 : ZMod 485113) ≠ 0 := by decide
theorem hpExp485113 : ¬ 485113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 485113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp485123 : Nat.Prime 485123 := by norm_num
theorem hc1485123 : (K28Cubic.c1 : ZMod 485123) ≠ 0 := by decide
theorem hpExp485123 : ¬ 485123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 485123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp485131 : Nat.Prime 485131 := by norm_num
theorem hc1485131 : (K28Cubic.c1 : ZMod 485131) ≠ 0 := by decide
theorem hpExp485131 : ¬ 485131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 485131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp485137 : Nat.Prime 485137 := by norm_num
theorem hc1485137 : (K28Cubic.c1 : ZMod 485137) ≠ 0 := by decide
theorem hpExp485137 : ¬ 485137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 485137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp485201 : Nat.Prime 485201 := by norm_num
theorem hc1485201 : (K28Cubic.c1 : ZMod 485201) ≠ 0 := by decide
theorem hpExp485201 : ¬ 485201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 485201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp485311 : Nat.Prime 485311 := by norm_num
theorem hc1485311 : (K28Cubic.c1 : ZMod 485311) ≠ 0 := by decide
theorem hpExp485311 : ¬ 485311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 485311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp485351 : Nat.Prime 485351 := by norm_num
theorem hc1485351 : (K28Cubic.c1 : ZMod 485351) ≠ 0 := by decide
theorem hpExp485351 : ¬ 485351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 485351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp485363 : Nat.Prime 485363 := by norm_num
theorem hc1485363 : (K28Cubic.c1 : ZMod 485363) ≠ 0 := by decide
theorem hpExp485363 : ¬ 485363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 485363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp485371 : Nat.Prime 485371 := by norm_num
theorem hc1485371 : (K28Cubic.c1 : ZMod 485371) ≠ 0 := by decide
theorem hpExp485371 : ¬ 485371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 485371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp485383 : Nat.Prime 485383 := by norm_num
theorem hc1485383 : (K28Cubic.c1 : ZMod 485383) ≠ 0 := by decide
theorem hpExp485383 : ¬ 485383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 485383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp485389 : Nat.Prime 485389 := by norm_num
theorem hc1485389 : (K28Cubic.c1 : ZMod 485389) ≠ 0 := by decide
theorem hpExp485389 : ¬ 485389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 485389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp485437 : Nat.Prime 485437 := by norm_num
theorem hc1485437 : (K28Cubic.c1 : ZMod 485437) ≠ 0 := by decide
theorem hpExp485437 : ¬ 485437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 485437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp485479 : Nat.Prime 485479 := by norm_num
theorem hc1485479 : (K28Cubic.c1 : ZMod 485479) ≠ 0 := by decide
theorem hpExp485479 : ¬ 485479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 485479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp485497 : Nat.Prime 485497 := by norm_num
theorem hc1485497 : (K28Cubic.c1 : ZMod 485497) ≠ 0 := by decide
theorem hpExp485497 : ¬ 485497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 485497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp485509 : Nat.Prime 485509 := by norm_num
theorem hc1485509 : (K28Cubic.c1 : ZMod 485509) ≠ 0 := by decide
theorem hpExp485509 : ¬ 485509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 485509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp485543 : Nat.Prime 485543 := by norm_num
theorem hc1485543 : (K28Cubic.c1 : ZMod 485543) ≠ 0 := by decide
theorem hpExp485543 : ¬ 485543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 485543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp485593 : Nat.Prime 485593 := by norm_num
theorem hc1485593 : (K28Cubic.c1 : ZMod 485593) ≠ 0 := by decide
theorem hpExp485593 : ¬ 485593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 485593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp485603 : Nat.Prime 485603 := by norm_num
theorem hc1485603 : (K28Cubic.c1 : ZMod 485603) ≠ 0 := by decide
theorem hpExp485603 : ¬ 485603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 485603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp485609 : Nat.Prime 485609 := by norm_num
theorem hc1485609 : (K28Cubic.c1 : ZMod 485609) ≠ 0 := by decide
theorem hpExp485609 : ¬ 485609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 485609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp485647 : Nat.Prime 485647 := by norm_num
theorem hc1485647 : (K28Cubic.c1 : ZMod 485647) ≠ 0 := by decide
theorem hpExp485647 : ¬ 485647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 485647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp485657 : Nat.Prime 485657 := by norm_num
theorem hc1485657 : (K28Cubic.c1 : ZMod 485657) ≠ 0 := by decide
theorem hpExp485657 : ¬ 485657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 485657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp485671 : Nat.Prime 485671 := by norm_num
theorem hc1485671 : (K28Cubic.c1 : ZMod 485671) ≠ 0 := by decide
theorem hpExp485671 : ¬ 485671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 485671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp485689 : Nat.Prime 485689 := by norm_num
theorem hc1485689 : (K28Cubic.c1 : ZMod 485689) ≠ 0 := by decide
theorem hpExp485689 : ¬ 485689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 485689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp485701 : Nat.Prime 485701 := by norm_num
theorem hc1485701 : (K28Cubic.c1 : ZMod 485701) ≠ 0 := by decide
theorem hpExp485701 : ¬ 485701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 485701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp485731 : Nat.Prime 485731 := by norm_num
theorem hc1485731 : (K28Cubic.c1 : ZMod 485731) ≠ 0 := by decide
theorem hpExp485731 : ¬ 485731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 485731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp485753 : Nat.Prime 485753 := by norm_num
theorem hc1485753 : (K28Cubic.c1 : ZMod 485753) ≠ 0 := by decide
theorem hpExp485753 : ¬ 485753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 485753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp485827 : Nat.Prime 485827 := by norm_num
theorem hc1485827 : (K28Cubic.c1 : ZMod 485827) ≠ 0 := by decide
theorem hpExp485827 : ¬ 485827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 485827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp485831 : Nat.Prime 485831 := by norm_num
theorem hc1485831 : (K28Cubic.c1 : ZMod 485831) ≠ 0 := by decide
theorem hpExp485831 : ¬ 485831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 485831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp485899 : Nat.Prime 485899 := by norm_num
theorem hc1485899 : (K28Cubic.c1 : ZMod 485899) ≠ 0 := by decide
theorem hpExp485899 : ¬ 485899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 485899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp485909 : Nat.Prime 485909 := by norm_num
theorem hc1485909 : (K28Cubic.c1 : ZMod 485909) ≠ 0 := by decide
theorem hpExp485909 : ¬ 485909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 485909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp485923 : Nat.Prime 485923 := by norm_num
theorem hc1485923 : (K28Cubic.c1 : ZMod 485923) ≠ 0 := by decide
theorem hpExp485923 : ¬ 485923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 485923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp485941 : Nat.Prime 485941 := by norm_num
theorem hc1485941 : (K28Cubic.c1 : ZMod 485941) ≠ 0 := by decide
theorem hpExp485941 : ¬ 485941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 485941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp485959 : Nat.Prime 485959 := by norm_num
theorem hc1485959 : (K28Cubic.c1 : ZMod 485959) ≠ 0 := by decide
theorem hpExp485959 : ¬ 485959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 485959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp485977 : Nat.Prime 485977 := by norm_num
theorem hc1485977 : (K28Cubic.c1 : ZMod 485977) ≠ 0 := by decide
theorem hpExp485977 : ¬ 485977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 485977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp486037 : Nat.Prime 486037 := by norm_num
theorem hc1486037 : (K28Cubic.c1 : ZMod 486037) ≠ 0 := by decide
theorem hpExp486037 : ¬ 486037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 486037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp486053 : Nat.Prime 486053 := by norm_num
theorem hc1486053 : (K28Cubic.c1 : ZMod 486053) ≠ 0 := by decide
theorem hpExp486053 : ¬ 486053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 486053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp486061 : Nat.Prime 486061 := by norm_num
theorem hc1486061 : (K28Cubic.c1 : ZMod 486061) ≠ 0 := by decide
theorem hpExp486061 : ¬ 486061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 486061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp486071 : Nat.Prime 486071 := by norm_num
theorem hc1486071 : (K28Cubic.c1 : ZMod 486071) ≠ 0 := by decide
theorem hpExp486071 : ¬ 486071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 486071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp486091 : Nat.Prime 486091 := by norm_num
theorem hc1486091 : (K28Cubic.c1 : ZMod 486091) ≠ 0 := by decide
theorem hpExp486091 : ¬ 486091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 486091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp486119 : Nat.Prime 486119 := by norm_num
theorem hc1486119 : (K28Cubic.c1 : ZMod 486119) ≠ 0 := by decide
theorem hpExp486119 : ¬ 486119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 486119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp486133 : Nat.Prime 486133 := by norm_num
theorem hc1486133 : (K28Cubic.c1 : ZMod 486133) ≠ 0 := by decide
theorem hpExp486133 : ¬ 486133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 486133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp486139 : Nat.Prime 486139 := by norm_num
theorem hc1486139 : (K28Cubic.c1 : ZMod 486139) ≠ 0 := by decide
theorem hpExp486139 : ¬ 486139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 486139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp486163 : Nat.Prime 486163 := by norm_num
theorem hc1486163 : (K28Cubic.c1 : ZMod 486163) ≠ 0 := by decide
theorem hpExp486163 : ¬ 486163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 486163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp486179 : Nat.Prime 486179 := by norm_num
theorem hc1486179 : (K28Cubic.c1 : ZMod 486179) ≠ 0 := by decide
theorem hpExp486179 : ¬ 486179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 486179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp486181 : Nat.Prime 486181 := by norm_num
theorem hc1486181 : (K28Cubic.c1 : ZMod 486181) ≠ 0 := by decide
theorem hpExp486181 : ¬ 486181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 486181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp486203 : Nat.Prime 486203 := by norm_num
theorem hc1486203 : (K28Cubic.c1 : ZMod 486203) ≠ 0 := by decide
theorem hpExp486203 : ¬ 486203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 486203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp486221 : Nat.Prime 486221 := by norm_num
theorem hc1486221 : (K28Cubic.c1 : ZMod 486221) ≠ 0 := by decide
theorem hpExp486221 : ¬ 486221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 486221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp486223 : Nat.Prime 486223 := by norm_num
theorem hc1486223 : (K28Cubic.c1 : ZMod 486223) ≠ 0 := by decide
theorem hpExp486223 : ¬ 486223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 486223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp486247 : Nat.Prime 486247 := by norm_num
theorem hc1486247 : (K28Cubic.c1 : ZMod 486247) ≠ 0 := by decide
theorem hpExp486247 : ¬ 486247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 486247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp486281 : Nat.Prime 486281 := by norm_num
theorem hc1486281 : (K28Cubic.c1 : ZMod 486281) ≠ 0 := by decide
theorem hpExp486281 : ¬ 486281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 486281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp486293 : Nat.Prime 486293 := by norm_num
theorem hc1486293 : (K28Cubic.c1 : ZMod 486293) ≠ 0 := by decide
theorem hpExp486293 : ¬ 486293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 486293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp486307 : Nat.Prime 486307 := by norm_num
theorem hc1486307 : (K28Cubic.c1 : ZMod 486307) ≠ 0 := by decide
theorem hpExp486307 : ¬ 486307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 486307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp486313 : Nat.Prime 486313 := by norm_num
theorem hc1486313 : (K28Cubic.c1 : ZMod 486313) ≠ 0 := by decide
theorem hpExp486313 : ¬ 486313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 486313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp486341 : Nat.Prime 486341 := by norm_num
theorem hc1486341 : (K28Cubic.c1 : ZMod 486341) ≠ 0 := by decide
theorem hpExp486341 : ¬ 486341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 486341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp486377 : Nat.Prime 486377 := by norm_num
theorem hc1486377 : (K28Cubic.c1 : ZMod 486377) ≠ 0 := by decide
theorem hpExp486377 : ¬ 486377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 486377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp486389 : Nat.Prime 486389 := by norm_num
theorem hc1486389 : (K28Cubic.c1 : ZMod 486389) ≠ 0 := by decide
theorem hpExp486389 : ¬ 486389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 486389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp486407 : Nat.Prime 486407 := by norm_num
theorem hc1486407 : (K28Cubic.c1 : ZMod 486407) ≠ 0 := by decide
theorem hpExp486407 : ¬ 486407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 486407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp486433 : Nat.Prime 486433 := by norm_num
theorem hc1486433 : (K28Cubic.c1 : ZMod 486433) ≠ 0 := by decide
theorem hpExp486433 : ¬ 486433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 486433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp486443 : Nat.Prime 486443 := by norm_num
theorem hc1486443 : (K28Cubic.c1 : ZMod 486443) ≠ 0 := by decide
theorem hpExp486443 : ¬ 486443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 486443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp486491 : Nat.Prime 486491 := by norm_num
theorem hc1486491 : (K28Cubic.c1 : ZMod 486491) ≠ 0 := by decide
theorem hpExp486491 : ¬ 486491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 486491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp486509 : Nat.Prime 486509 := by norm_num
theorem hc1486509 : (K28Cubic.c1 : ZMod 486509) ≠ 0 := by decide
theorem hpExp486509 : ¬ 486509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 486509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp486527 : Nat.Prime 486527 := by norm_num
theorem hc1486527 : (K28Cubic.c1 : ZMod 486527) ≠ 0 := by decide
theorem hpExp486527 : ¬ 486527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 486527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp486559 : Nat.Prime 486559 := by norm_num
theorem hc1486559 : (K28Cubic.c1 : ZMod 486559) ≠ 0 := by decide
theorem hpExp486559 : ¬ 486559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 486559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp486569 : Nat.Prime 486569 := by norm_num
theorem hc1486569 : (K28Cubic.c1 : ZMod 486569) ≠ 0 := by decide
theorem hpExp486569 : ¬ 486569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 486569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp486641 : Nat.Prime 486641 := by norm_num
theorem hc1486641 : (K28Cubic.c1 : ZMod 486641) ≠ 0 := by decide
theorem hpExp486641 : ¬ 486641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 486641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp486643 : Nat.Prime 486643 := by norm_num
theorem hc1486643 : (K28Cubic.c1 : ZMod 486643) ≠ 0 := by decide
theorem hpExp486643 : ¬ 486643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 486643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp486667 : Nat.Prime 486667 := by norm_num
theorem hc1486667 : (K28Cubic.c1 : ZMod 486667) ≠ 0 := by decide
theorem hpExp486667 : ¬ 486667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 486667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp486671 : Nat.Prime 486671 := by norm_num
theorem hc1486671 : (K28Cubic.c1 : ZMod 486671) ≠ 0 := by decide
theorem hpExp486671 : ¬ 486671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 486671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp486677 : Nat.Prime 486677 := by norm_num
theorem hc1486677 : (K28Cubic.c1 : ZMod 486677) ≠ 0 := by decide
theorem hpExp486677 : ¬ 486677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 486677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp486713 : Nat.Prime 486713 := by norm_num
theorem hc1486713 : (K28Cubic.c1 : ZMod 486713) ≠ 0 := by decide
theorem hpExp486713 : ¬ 486713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 486713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp486757 : Nat.Prime 486757 := by norm_num
theorem hc1486757 : (K28Cubic.c1 : ZMod 486757) ≠ 0 := by decide
theorem hpExp486757 : ¬ 486757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 486757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp486767 : Nat.Prime 486767 := by norm_num
theorem hc1486767 : (K28Cubic.c1 : ZMod 486767) ≠ 0 := by decide
theorem hpExp486767 : ¬ 486767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 486767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp486781 : Nat.Prime 486781 := by norm_num
theorem hc1486781 : (K28Cubic.c1 : ZMod 486781) ≠ 0 := by decide
theorem hpExp486781 : ¬ 486781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 486781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp486797 : Nat.Prime 486797 := by norm_num
theorem hc1486797 : (K28Cubic.c1 : ZMod 486797) ≠ 0 := by decide
theorem hpExp486797 : ¬ 486797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 486797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp486817 : Nat.Prime 486817 := by norm_num
theorem hc1486817 : (K28Cubic.c1 : ZMod 486817) ≠ 0 := by decide
theorem hpExp486817 : ¬ 486817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 486817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp486833 : Nat.Prime 486833 := by norm_num
theorem hc1486833 : (K28Cubic.c1 : ZMod 486833) ≠ 0 := by decide
theorem hpExp486833 : ¬ 486833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 486833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp486839 : Nat.Prime 486839 := by norm_num
theorem hc1486839 : (K28Cubic.c1 : ZMod 486839) ≠ 0 := by decide
theorem hpExp486839 : ¬ 486839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 486839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp486869 : Nat.Prime 486869 := by norm_num
theorem hc1486869 : (K28Cubic.c1 : ZMod 486869) ≠ 0 := by decide
theorem hpExp486869 : ¬ 486869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 486869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp486907 : Nat.Prime 486907 := by norm_num
theorem hc1486907 : (K28Cubic.c1 : ZMod 486907) ≠ 0 := by decide
theorem hpExp486907 : ¬ 486907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 486907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp486923 : Nat.Prime 486923 := by norm_num
theorem hc1486923 : (K28Cubic.c1 : ZMod 486923) ≠ 0 := by decide
theorem hpExp486923 : ¬ 486923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 486923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp486943 : Nat.Prime 486943 := by norm_num
theorem hc1486943 : (K28Cubic.c1 : ZMod 486943) ≠ 0 := by decide
theorem hpExp486943 : ¬ 486943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 486943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp486949 : Nat.Prime 486949 := by norm_num
theorem hc1486949 : (K28Cubic.c1 : ZMod 486949) ≠ 0 := by decide
theorem hpExp486949 : ¬ 486949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 486949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp486971 : Nat.Prime 486971 := by norm_num
theorem hc1486971 : (K28Cubic.c1 : ZMod 486971) ≠ 0 := by decide
theorem hpExp486971 : ¬ 486971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 486971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp486977 : Nat.Prime 486977 := by norm_num
theorem hc1486977 : (K28Cubic.c1 : ZMod 486977) ≠ 0 := by decide
theorem hpExp486977 : ¬ 486977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 486977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp487013 : Nat.Prime 487013 := by norm_num
theorem hc1487013 : (K28Cubic.c1 : ZMod 487013) ≠ 0 := by decide
theorem hpExp487013 : ¬ 487013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 487013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp487051 : Nat.Prime 487051 := by norm_num
theorem hc1487051 : (K28Cubic.c1 : ZMod 487051) ≠ 0 := by decide
theorem hpExp487051 : ¬ 487051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 487051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block40192

/-- Raw-root certificates 40192 through 40447; original columns are stored explicitly. -/
def cert40192 : Fin 256 → RootCert := ![
  { original := ⟨40209, by norm_num⟩, p := 483491, hp := Block40192.hp483491, r := 346549, t := 434354, hrt := by decide, hc1 := Block40192.hc1483491, hpExp := Block40192.hpExp483491, ht := by decide },
  { original := ⟨40210, by norm_num⟩, p := 483499, hp := Block40192.hp483499, r := 29433, t := 355834, hrt := by decide, hc1 := Block40192.hc1483499, hpExp := Block40192.hpExp483499, ht := by decide },
  { original := ⟨40211, by norm_num⟩, p := 483499, hp := Block40192.hp483499, r := 214027, t := 119976, hrt := by decide, hc1 := Block40192.hc1483499, hpExp := Block40192.hpExp483499, ht := by decide },
  { original := ⟨40212, by norm_num⟩, p := 483499, hp := Block40192.hp483499, r := 457947, t := 7689, hrt := by decide, hc1 := Block40192.hc1483499, hpExp := Block40192.hpExp483499, ht := by decide },
  { original := ⟨40213, by norm_num⟩, p := 483503, hp := Block40192.hp483503, r := 442492, t := 215794, hrt := by decide, hc1 := Block40192.hc1483503, hpExp := Block40192.hpExp483503, ht := by decide },
  { original := ⟨40214, by norm_num⟩, p := 483523, hp := Block40192.hp483523, r := 331999, t := 115684, hrt := by decide, hc1 := Block40192.hc1483523, hpExp := Block40192.hpExp483523, ht := by decide },
  { original := ⟨40215, by norm_num⟩, p := 483541, hp := Block40192.hp483541, r := 305572, t := 244042, hrt := by decide, hc1 := Block40192.hc1483541, hpExp := Block40192.hpExp483541, ht := by decide },
  { original := ⟨40216, by norm_num⟩, p := 483551, hp := Block40192.hp483551, r := 469890, t := 230055, hrt := by decide, hc1 := Block40192.hc1483551, hpExp := Block40192.hpExp483551, ht := by decide },
  { original := ⟨40217, by norm_num⟩, p := 483557, hp := Block40192.hp483557, r := 192657, t := 462759, hrt := by decide, hc1 := Block40192.hc1483557, hpExp := Block40192.hpExp483557, ht := by decide },
  { original := ⟨40218, by norm_num⟩, p := 483563, hp := Block40192.hp483563, r := 62453, t := 479601, hrt := by decide, hc1 := Block40192.hc1483563, hpExp := Block40192.hpExp483563, ht := by decide },
  { original := ⟨40219, by norm_num⟩, p := 483577, hp := Block40192.hp483577, r := 81575, t := 206639, hrt := by decide, hc1 := Block40192.hc1483577, hpExp := Block40192.hpExp483577, ht := by decide },
  { original := ⟨40220, by norm_num⟩, p := 483577, hp := Block40192.hp483577, r := 227526, t := 291915, hrt := by decide, hc1 := Block40192.hc1483577, hpExp := Block40192.hpExp483577, ht := by decide },
  { original := ⟨40221, by norm_num⟩, p := 483577, hp := Block40192.hp483577, r := 292962, t := 468600, hrt := by decide, hc1 := Block40192.hc1483577, hpExp := Block40192.hpExp483577, ht := by decide },
  { original := ⟨40222, by norm_num⟩, p := 483619, hp := Block40192.hp483619, r := 45948, t := 289132, hrt := by decide, hc1 := Block40192.hc1483619, hpExp := Block40192.hpExp483619, ht := by decide },
  { original := ⟨40223, by norm_num⟩, p := 483629, hp := Block40192.hp483629, r := 457246, t := 282747, hrt := by decide, hc1 := Block40192.hc1483629, hpExp := Block40192.hpExp483629, ht := by decide },
  { original := ⟨40224, by norm_num⟩, p := 483643, hp := Block40192.hp483643, r := 350352, t := 225513, hrt := by decide, hc1 := Block40192.hc1483643, hpExp := Block40192.hpExp483643, ht := by decide },
  { original := ⟨40225, by norm_num⟩, p := 483649, hp := Block40192.hp483649, r := 302741, t := 170988, hrt := by decide, hc1 := Block40192.hc1483649, hpExp := Block40192.hpExp483649, ht := by decide },
  { original := ⟨40226, by norm_num⟩, p := 483649, hp := Block40192.hp483649, r := 406725, t := 380343, hrt := by decide, hc1 := Block40192.hc1483649, hpExp := Block40192.hpExp483649, ht := by decide },
  { original := ⟨40227, by norm_num⟩, p := 483649, hp := Block40192.hp483649, r := 429342, t := 415967, hrt := by decide, hc1 := Block40192.hc1483649, hpExp := Block40192.hpExp483649, ht := by decide },
  { original := ⟨40228, by norm_num⟩, p := 483697, hp := Block40192.hp483697, r := 379237, t := 11078, hrt := by decide, hc1 := Block40192.hc1483697, hpExp := Block40192.hpExp483697, ht := by decide },
  { original := ⟨40229, by norm_num⟩, p := 483709, hp := Block40192.hp483709, r := 135896, t := 415822, hrt := by decide, hc1 := Block40192.hc1483709, hpExp := Block40192.hpExp483709, ht := by decide },
  { original := ⟨40230, by norm_num⟩, p := 483709, hp := Block40192.hp483709, r := 410144, t := 359598, hrt := by decide, hc1 := Block40192.hc1483709, hpExp := Block40192.hpExp483709, ht := by decide },
  { original := ⟨40231, by norm_num⟩, p := 483709, hp := Block40192.hp483709, r := 447723, t := 191998, hrt := by decide, hc1 := Block40192.hc1483709, hpExp := Block40192.hpExp483709, ht := by decide },
  { original := ⟨40232, by norm_num⟩, p := 483719, hp := Block40192.hp483719, r := 341136, t := 222985, hrt := by decide, hc1 := Block40192.hc1483719, hpExp := Block40192.hpExp483719, ht := by decide },
  { original := ⟨40233, by norm_num⟩, p := 483727, hp := Block40192.hp483727, r := 20662, t := 460568, hrt := by decide, hc1 := Block40192.hc1483727, hpExp := Block40192.hpExp483727, ht := by decide },
  { original := ⟨40234, by norm_num⟩, p := 483733, hp := Block40192.hp483733, r := 458641, t := 112739, hrt := by decide, hc1 := Block40192.hc1483733, hpExp := Block40192.hpExp483733, ht := by decide },
  { original := ⟨40235, by norm_num⟩, p := 483751, hp := Block40192.hp483751, r := 15625, t := 133572, hrt := by decide, hc1 := Block40192.hc1483751, hpExp := Block40192.hpExp483751, ht := by decide },
  { original := ⟨40236, by norm_num⟩, p := 483751, hp := Block40192.hp483751, r := 277629, t := 311607, hrt := by decide, hc1 := Block40192.hc1483751, hpExp := Block40192.hpExp483751, ht := by decide },
  { original := ⟨40237, by norm_num⟩, p := 483751, hp := Block40192.hp483751, r := 341623, t := 38572, hrt := by decide, hc1 := Block40192.hc1483751, hpExp := Block40192.hpExp483751, ht := by decide },
  { original := ⟨40238, by norm_num⟩, p := 483761, hp := Block40192.hp483761, r := 150472, t := 88048, hrt := by decide, hc1 := Block40192.hc1483761, hpExp := Block40192.hpExp483761, ht := by decide },
  { original := ⟨40239, by norm_num⟩, p := 483767, hp := Block40192.hp483767, r := 414737, t := 80029, hrt := by decide, hc1 := Block40192.hc1483767, hpExp := Block40192.hpExp483767, ht := by decide },
  { original := ⟨40240, by norm_num⟩, p := 483787, hp := Block40192.hp483787, r := 154980, t := 457088, hrt := by decide, hc1 := Block40192.hc1483787, hpExp := Block40192.hpExp483787, ht := by decide },
  { original := ⟨40241, by norm_num⟩, p := 483809, hp := Block40192.hp483809, r := 57220, t := 468328, hrt := by decide, hc1 := Block40192.hc1483809, hpExp := Block40192.hpExp483809, ht := by decide },
  { original := ⟨40242, by norm_num⟩, p := 483811, hp := Block40192.hp483811, r := 410121, t := 341011, hrt := by decide, hc1 := Block40192.hc1483811, hpExp := Block40192.hpExp483811, ht := by decide },
  { original := ⟨40243, by norm_num⟩, p := 483829, hp := Block40192.hp483829, r := 66451, t := 333123, hrt := by decide, hc1 := Block40192.hc1483829, hpExp := Block40192.hpExp483829, ht := by decide },
  { original := ⟨40244, by norm_num⟩, p := 483839, hp := Block40192.hp483839, r := 187530, t := 333743, hrt := by decide, hc1 := Block40192.hc1483839, hpExp := Block40192.hpExp483839, ht := by decide },
  { original := ⟨40245, by norm_num⟩, p := 483853, hp := Block40192.hp483853, r := 89580, t := 316206, hrt := by decide, hc1 := Block40192.hc1483853, hpExp := Block40192.hpExp483853, ht := by decide },
  { original := ⟨40246, by norm_num⟩, p := 483853, hp := Block40192.hp483853, r := 119156, t := 191039, hrt := by decide, hc1 := Block40192.hc1483853, hpExp := Block40192.hpExp483853, ht := by decide },
  { original := ⟨40247, by norm_num⟩, p := 483853, hp := Block40192.hp483853, r := 144226, t := 460461, hrt := by decide, hc1 := Block40192.hc1483853, hpExp := Block40192.hpExp483853, ht := by decide },
  { original := ⟨40248, by norm_num⟩, p := 483863, hp := Block40192.hp483863, r := 160964, t := 429581, hrt := by decide, hc1 := Block40192.hc1483863, hpExp := Block40192.hpExp483863, ht := by decide },
  { original := ⟨40249, by norm_num⟩, p := 483869, hp := Block40192.hp483869, r := 377461, t := 387291, hrt := by decide, hc1 := Block40192.hc1483869, hpExp := Block40192.hpExp483869, ht := by decide },
  { original := ⟨40250, by norm_num⟩, p := 483883, hp := Block40192.hp483883, r := 143530, t := 394430, hrt := by decide, hc1 := Block40192.hc1483883, hpExp := Block40192.hpExp483883, ht := by decide },
  { original := ⟨40251, by norm_num⟩, p := 483907, hp := Block40192.hp483907, r := 356580, t := 473402, hrt := by decide, hc1 := Block40192.hc1483907, hpExp := Block40192.hpExp483907, ht := by decide },
  { original := ⟨40252, by norm_num⟩, p := 483937, hp := Block40192.hp483937, r := 437759, t := 327734, hrt := by decide, hc1 := Block40192.hc1483937, hpExp := Block40192.hpExp483937, ht := by decide },
  { original := ⟨40253, by norm_num⟩, p := 483953, hp := Block40192.hp483953, r := 106121, t := 55834, hrt := by decide, hc1 := Block40192.hc1483953, hpExp := Block40192.hpExp483953, ht := by decide },
  { original := ⟨40254, by norm_num⟩, p := 483971, hp := Block40192.hp483971, r := 375914, t := 194463, hrt := by decide, hc1 := Block40192.hc1483971, hpExp := Block40192.hpExp483971, ht := by decide },
  { original := ⟨40255, by norm_num⟩, p := 483971, hp := Block40192.hp483971, r := 443465, t := 169445, hrt := by decide, hc1 := Block40192.hc1483971, hpExp := Block40192.hpExp483971, ht := by decide },
  { original := ⟨40256, by norm_num⟩, p := 483971, hp := Block40192.hp483971, r := 457946, t := 120063, hrt := by decide, hc1 := Block40192.hc1483971, hpExp := Block40192.hpExp483971, ht := by decide },
  { original := ⟨40257, by norm_num⟩, p := 483991, hp := Block40192.hp483991, r := 184707, t := 39980, hrt := by decide, hc1 := Block40192.hc1483991, hpExp := Block40192.hpExp483991, ht := by decide },
  { original := ⟨40258, by norm_num⟩, p := 484019, hp := Block40192.hp484019, r := 175615, t := 331440, hrt := by decide, hc1 := Block40192.hc1484019, hpExp := Block40192.hpExp484019, ht := by decide },
  { original := ⟨40259, by norm_num⟩, p := 484037, hp := Block40192.hp484037, r := 82198, t := 246047, hrt := by decide, hc1 := Block40192.hc1484037, hpExp := Block40192.hpExp484037, ht := by decide },
  { original := ⟨40260, by norm_num⟩, p := 484061, hp := Block40192.hp484061, r := 329839, t := 436152, hrt := by decide, hc1 := Block40192.hc1484061, hpExp := Block40192.hpExp484061, ht := by decide },
  { original := ⟨40261, by norm_num⟩, p := 484067, hp := Block40192.hp484067, r := 29265, t := 474957, hrt := by decide, hc1 := Block40192.hc1484067, hpExp := Block40192.hpExp484067, ht := by decide },
  { original := ⟨40262, by norm_num⟩, p := 484067, hp := Block40192.hp484067, r := 124074, t := 306785, hrt := by decide, hc1 := Block40192.hc1484067, hpExp := Block40192.hpExp484067, ht := by decide },
  { original := ⟨40263, by norm_num⟩, p := 484067, hp := Block40192.hp484067, r := 258418, t := 186392, hrt := by decide, hc1 := Block40192.hc1484067, hpExp := Block40192.hpExp484067, ht := by decide },
  { original := ⟨40264, by norm_num⟩, p := 484111, hp := Block40192.hp484111, r := 167656, t := 225425, hrt := by decide, hc1 := Block40192.hc1484111, hpExp := Block40192.hpExp484111, ht := by decide },
  { original := ⟨40265, by norm_num⟩, p := 484111, hp := Block40192.hp484111, r := 326682, t := 321213, hrt := by decide, hc1 := Block40192.hc1484111, hpExp := Block40192.hpExp484111, ht := by decide },
  { original := ⟨40266, by norm_num⟩, p := 484111, hp := Block40192.hp484111, r := 408905, t := 421584, hrt := by decide, hc1 := Block40192.hc1484111, hpExp := Block40192.hpExp484111, ht := by decide },
  { original := ⟨40267, by norm_num⟩, p := 484117, hp := Block40192.hp484117, r := 69858, t := 26728, hrt := by decide, hc1 := Block40192.hc1484117, hpExp := Block40192.hpExp484117, ht := by decide },
  { original := ⟨40268, by norm_num⟩, p := 484117, hp := Block40192.hp484117, r := 107366, t := 480751, hrt := by decide, hc1 := Block40192.hc1484117, hpExp := Block40192.hpExp484117, ht := by decide },
  { original := ⟨40269, by norm_num⟩, p := 484117, hp := Block40192.hp484117, r := 222471, t := 460755, hrt := by decide, hc1 := Block40192.hc1484117, hpExp := Block40192.hpExp484117, ht := by decide },
  { original := ⟨40270, by norm_num⟩, p := 484123, hp := Block40192.hp484123, r := 465438, t := 287526, hrt := by decide, hc1 := Block40192.hc1484123, hpExp := Block40192.hpExp484123, ht := by decide },
  { original := ⟨40271, by norm_num⟩, p := 484151, hp := Block40192.hp484151, r := 222980, t := 474633, hrt := by decide, hc1 := Block40192.hc1484151, hpExp := Block40192.hpExp484151, ht := by decide },
  { original := ⟨40272, by norm_num⟩, p := 484151, hp := Block40192.hp484151, r := 228864, t := 209071, hrt := by decide, hc1 := Block40192.hc1484151, hpExp := Block40192.hpExp484151, ht := by decide },
  { original := ⟨40273, by norm_num⟩, p := 484151, hp := Block40192.hp484151, r := 399344, t := 284598, hrt := by decide, hc1 := Block40192.hc1484151, hpExp := Block40192.hpExp484151, ht := by decide },
  { original := ⟨40274, by norm_num⟩, p := 484171, hp := Block40192.hp484171, r := 277513, t := 462216, hrt := by decide, hc1 := Block40192.hc1484171, hpExp := Block40192.hpExp484171, ht := by decide },
  { original := ⟨40275, by norm_num⟩, p := 484181, hp := Block40192.hp484181, r := 157624, t := 298502, hrt := by decide, hc1 := Block40192.hc1484181, hpExp := Block40192.hpExp484181, ht := by decide },
  { original := ⟨40276, by norm_num⟩, p := 484193, hp := Block40192.hp484193, r := 47618, t := 195014, hrt := by decide, hc1 := Block40192.hc1484193, hpExp := Block40192.hpExp484193, ht := by decide },
  { original := ⟨40277, by norm_num⟩, p := 484201, hp := Block40192.hp484201, r := 15793, t := 177928, hrt := by decide, hc1 := Block40192.hc1484201, hpExp := Block40192.hpExp484201, ht := by decide },
  { original := ⟨40278, by norm_num⟩, p := 484207, hp := Block40192.hp484207, r := 110880, t := 35066, hrt := by decide, hc1 := Block40192.hc1484207, hpExp := Block40192.hpExp484207, ht := by decide },
  { original := ⟨40279, by norm_num⟩, p := 484229, hp := Block40192.hp484229, r := 421940, t := 273005, hrt := by decide, hc1 := Block40192.hc1484229, hpExp := Block40192.hpExp484229, ht := by decide },
  { original := ⟨40280, by norm_num⟩, p := 484259, hp := Block40192.hp484259, r := 28049, t := 72180, hrt := by decide, hc1 := Block40192.hc1484259, hpExp := Block40192.hpExp484259, ht := by decide },
  { original := ⟨40281, by norm_num⟩, p := 484259, hp := Block40192.hp484259, r := 55681, t := 224430, hrt := by decide, hc1 := Block40192.hc1484259, hpExp := Block40192.hpExp484259, ht := by decide },
  { original := ⟨40282, by norm_num⟩, p := 484259, hp := Block40192.hp484259, r := 382303, t := 187649, hrt := by decide, hc1 := Block40192.hc1484259, hpExp := Block40192.hpExp484259, ht := by decide },
  { original := ⟨40283, by norm_num⟩, p := 484283, hp := Block40192.hp484283, r := 366161, t := 122430, hrt := by decide, hc1 := Block40192.hc1484283, hpExp := Block40192.hpExp484283, ht := by decide },
  { original := ⟨40284, by norm_num⟩, p := 484283, hp := Block40192.hp484283, r := 386288, t := 129773, hrt := by decide, hc1 := Block40192.hc1484283, hpExp := Block40192.hpExp484283, ht := by decide },
  { original := ⟨40285, by norm_num⟩, p := 484283, hp := Block40192.hp484283, r := 452828, t := 232080, hrt := by decide, hc1 := Block40192.hc1484283, hpExp := Block40192.hpExp484283, ht := by decide },
  { original := ⟨40286, by norm_num⟩, p := 484301, hp := Block40192.hp484301, r := 109235, t := 192759, hrt := by decide, hc1 := Block40192.hc1484301, hpExp := Block40192.hpExp484301, ht := by decide },
  { original := ⟨40287, by norm_num⟩, p := 484327, hp := Block40192.hp484327, r := 273057, t := 400460, hrt := by decide, hc1 := Block40192.hc1484327, hpExp := Block40192.hpExp484327, ht := by decide },
  { original := ⟨40288, by norm_num⟩, p := 484361, hp := Block40192.hp484361, r := 32402, t := 267386, hrt := by decide, hc1 := Block40192.hc1484361, hpExp := Block40192.hpExp484361, ht := by decide },
  { original := ⟨40289, by norm_num⟩, p := 484369, hp := Block40192.hp484369, r := 55547, t := 271201, hrt := by decide, hc1 := Block40192.hc1484369, hpExp := Block40192.hpExp484369, ht := by decide },
  { original := ⟨40290, by norm_num⟩, p := 484369, hp := Block40192.hp484369, r := 114776, t := 134434, hrt := by decide, hc1 := Block40192.hc1484369, hpExp := Block40192.hpExp484369, ht := by decide },
  { original := ⟨40291, by norm_num⟩, p := 484369, hp := Block40192.hp484369, r := 373629, t := 78734, hrt := by decide, hc1 := Block40192.hc1484369, hpExp := Block40192.hpExp484369, ht := by decide },
  { original := ⟨40292, by norm_num⟩, p := 484373, hp := Block40192.hp484373, r := 425858, t := 393432, hrt := by decide, hc1 := Block40192.hc1484373, hpExp := Block40192.hpExp484373, ht := by decide },
  { original := ⟨40293, by norm_num⟩, p := 484397, hp := Block40192.hp484397, r := 240694, t := 66506, hrt := by decide, hc1 := Block40192.hc1484397, hpExp := Block40192.hpExp484397, ht := by decide },
  { original := ⟨40294, by norm_num⟩, p := 484397, hp := Block40192.hp484397, r := 345844, t := 293113, hrt := by decide, hc1 := Block40192.hc1484397, hpExp := Block40192.hpExp484397, ht := by decide },
  { original := ⟨40295, by norm_num⟩, p := 484397, hp := Block40192.hp484397, r := 484350, t := 124778, hrt := by decide, hc1 := Block40192.hc1484397, hpExp := Block40192.hpExp484397, ht := by decide },
  { original := ⟨40296, by norm_num⟩, p := 484411, hp := Block40192.hp484411, r := 313538, t := 423864, hrt := by decide, hc1 := Block40192.hc1484411, hpExp := Block40192.hpExp484411, ht := by decide },
  { original := ⟨40297, by norm_num⟩, p := 484439, hp := Block40192.hp484439, r := 334740, t := 262336, hrt := by decide, hc1 := Block40192.hc1484439, hpExp := Block40192.hpExp484439, ht := by decide },
  { original := ⟨40298, by norm_num⟩, p := 484447, hp := Block40192.hp484447, r := 41979, t := 267742, hrt := by decide, hc1 := Block40192.hc1484447, hpExp := Block40192.hpExp484447, ht := by decide },
  { original := ⟨40299, by norm_num⟩, p := 484447, hp := Block40192.hp484447, r := 93004, t := 480092, hrt := by decide, hc1 := Block40192.hc1484447, hpExp := Block40192.hpExp484447, ht := by decide },
  { original := ⟨40300, by norm_num⟩, p := 484447, hp := Block40192.hp484447, r := 225362, t := 221060, hrt := by decide, hc1 := Block40192.hc1484447, hpExp := Block40192.hpExp484447, ht := by decide },
  { original := ⟨40301, by norm_num⟩, p := 484457, hp := Block40192.hp484457, r := 226629, t := 179335, hrt := by decide, hc1 := Block40192.hc1484457, hpExp := Block40192.hpExp484457, ht := by decide },
  { original := ⟨40302, by norm_num⟩, p := 484459, hp := Block40192.hp484459, r := 191277, t := 319491, hrt := by decide, hc1 := Block40192.hc1484459, hpExp := Block40192.hpExp484459, ht := by decide },
  { original := ⟨40303, by norm_num⟩, p := 484459, hp := Block40192.hp484459, r := 263381, t := 358589, hrt := by decide, hc1 := Block40192.hc1484459, hpExp := Block40192.hpExp484459, ht := by decide },
  { original := ⟨40304, by norm_num⟩, p := 484459, hp := Block40192.hp484459, r := 403551, t := 290838, hrt := by decide, hc1 := Block40192.hc1484459, hpExp := Block40192.hpExp484459, ht := by decide },
  { original := ⟨40305, by norm_num⟩, p := 484487, hp := Block40192.hp484487, r := 207589, t := 287761, hrt := by decide, hc1 := Block40192.hc1484487, hpExp := Block40192.hpExp484487, ht := by decide },
  { original := ⟨40306, by norm_num⟩, p := 484489, hp := Block40192.hp484489, r := 378593, t := 389441, hrt := by decide, hc1 := Block40192.hc1484489, hpExp := Block40192.hpExp484489, ht := by decide },
  { original := ⟨40307, by norm_num⟩, p := 484577, hp := Block40192.hp484577, r := 246102, t := 334721, hrt := by decide, hc1 := Block40192.hc1484577, hpExp := Block40192.hpExp484577, ht := by decide },
  { original := ⟨40308, by norm_num⟩, p := 484609, hp := Block40192.hp484609, r := 139886, t := 469684, hrt := by decide, hc1 := Block40192.hc1484609, hpExp := Block40192.hpExp484609, ht := by decide },
  { original := ⟨40309, by norm_num⟩, p := 484613, hp := Block40192.hp484613, r := 452187, t := 244619, hrt := by decide, hc1 := Block40192.hc1484613, hpExp := Block40192.hpExp484613, ht := by decide },
  { original := ⟨40310, by norm_num⟩, p := 484643, hp := Block40192.hp484643, r := 274697, t := 7956, hrt := by decide, hc1 := Block40192.hc1484643, hpExp := Block40192.hpExp484643, ht := by decide },
  { original := ⟨40311, by norm_num⟩, p := 484691, hp := Block40192.hp484691, r := 22198, t := 80390, hrt := by decide, hc1 := Block40192.hc1484691, hpExp := Block40192.hpExp484691, ht := by decide },
  { original := ⟨40312, by norm_num⟩, p := 484733, hp := Block40192.hp484733, r := 289717, t := 265334, hrt := by decide, hc1 := Block40192.hc1484733, hpExp := Block40192.hpExp484733, ht := by decide },
  { original := ⟨40313, by norm_num⟩, p := 484763, hp := Block40192.hp484763, r := 70202, t := 63879, hrt := by decide, hc1 := Block40192.hc1484763, hpExp := Block40192.hpExp484763, ht := by decide },
  { original := ⟨40314, by norm_num⟩, p := 484769, hp := Block40192.hp484769, r := 121172, t := 377458, hrt := by decide, hc1 := Block40192.hc1484769, hpExp := Block40192.hpExp484769, ht := by decide },
  { original := ⟨40315, by norm_num⟩, p := 484829, hp := Block40192.hp484829, r := 361149, t := 320243, hrt := by decide, hc1 := Block40192.hc1484829, hpExp := Block40192.hpExp484829, ht := by decide },
  { original := ⟨40316, by norm_num⟩, p := 484853, hp := Block40192.hp484853, r := 20360, t := 244811, hrt := by decide, hc1 := Block40192.hc1484853, hpExp := Block40192.hpExp484853, ht := by decide },
  { original := ⟨40317, by norm_num⟩, p := 484853, hp := Block40192.hp484853, r := 304043, t := 194207, hrt := by decide, hc1 := Block40192.hc1484853, hpExp := Block40192.hpExp484853, ht := by decide },
  { original := ⟨40318, by norm_num⟩, p := 484853, hp := Block40192.hp484853, r := 468258, t := 45835, hrt := by decide, hc1 := Block40192.hc1484853, hpExp := Block40192.hpExp484853, ht := by decide },
  { original := ⟨40319, by norm_num⟩, p := 484867, hp := Block40192.hp484867, r := 153219, t := 396414, hrt := by decide, hc1 := Block40192.hc1484867, hpExp := Block40192.hpExp484867, ht := by decide },
  { original := ⟨40320, by norm_num⟩, p := 484927, hp := Block40192.hp484927, r := 44533, t := 331842, hrt := by decide, hc1 := Block40192.hc1484927, hpExp := Block40192.hpExp484927, ht := by decide },
  { original := ⟨40321, by norm_num⟩, p := 484927, hp := Block40192.hp484927, r := 161708, t := 50497, hrt := by decide, hc1 := Block40192.hc1484927, hpExp := Block40192.hpExp484927, ht := by decide },
  { original := ⟨40322, by norm_num⟩, p := 484927, hp := Block40192.hp484927, r := 260355, t := 102588, hrt := by decide, hc1 := Block40192.hc1484927, hpExp := Block40192.hpExp484927, ht := by decide },
  { original := ⟨40323, by norm_num⟩, p := 484987, hp := Block40192.hp484987, r := 106939, t := 474437, hrt := by decide, hc1 := Block40192.hc1484987, hpExp := Block40192.hpExp484987, ht := by decide },
  { original := ⟨40324, by norm_num⟩, p := 485063, hp := Block40192.hp485063, r := 369916, t := 354264, hrt := by decide, hc1 := Block40192.hc1485063, hpExp := Block40192.hpExp485063, ht := by decide },
  { original := ⟨40325, by norm_num⟩, p := 485081, hp := Block40192.hp485081, r := 47824, t := 254144, hrt := by decide, hc1 := Block40192.hc1485081, hpExp := Block40192.hpExp485081, ht := by decide },
  { original := ⟨40326, by norm_num⟩, p := 485101, hp := Block40192.hp485101, r := 411243, t := 39887, hrt := by decide, hc1 := Block40192.hc1485101, hpExp := Block40192.hpExp485101, ht := by decide },
  { original := ⟨40327, by norm_num⟩, p := 485113, hp := Block40192.hp485113, r := 331309, t := 416499, hrt := by decide, hc1 := Block40192.hc1485113, hpExp := Block40192.hpExp485113, ht := by decide },
  { original := ⟨40328, by norm_num⟩, p := 485123, hp := Block40192.hp485123, r := 93811, t := 191246, hrt := by decide, hc1 := Block40192.hc1485123, hpExp := Block40192.hpExp485123, ht := by decide },
  { original := ⟨40329, by norm_num⟩, p := 485123, hp := Block40192.hp485123, r := 291566, t := 359130, hrt := by decide, hc1 := Block40192.hc1485123, hpExp := Block40192.hpExp485123, ht := by decide },
  { original := ⟨40330, by norm_num⟩, p := 485123, hp := Block40192.hp485123, r := 328010, t := 419870, hrt := by decide, hc1 := Block40192.hc1485123, hpExp := Block40192.hpExp485123, ht := by decide },
  { original := ⟨40331, by norm_num⟩, p := 485131, hp := Block40192.hp485131, r := 12827, t := 223907, hrt := by decide, hc1 := Block40192.hc1485131, hpExp := Block40192.hpExp485131, ht := by decide },
  { original := ⟨40332, by norm_num⟩, p := 485137, hp := Block40192.hp485137, r := 15572, t := 285591, hrt := by decide, hc1 := Block40192.hc1485137, hpExp := Block40192.hpExp485137, ht := by decide },
  { original := ⟨40333, by norm_num⟩, p := 485137, hp := Block40192.hp485137, r := 39720, t := 4937, hrt := by decide, hc1 := Block40192.hc1485137, hpExp := Block40192.hpExp485137, ht := by decide },
  { original := ⟨40334, by norm_num⟩, p := 485137, hp := Block40192.hp485137, r := 259146, t := 194609, hrt := by decide, hc1 := Block40192.hc1485137, hpExp := Block40192.hpExp485137, ht := by decide },
  { original := ⟨40335, by norm_num⟩, p := 485201, hp := Block40192.hp485201, r := 99521, t := 355657, hrt := by decide, hc1 := Block40192.hc1485201, hpExp := Block40192.hpExp485201, ht := by decide },
  { original := ⟨40336, by norm_num⟩, p := 485201, hp := Block40192.hp485201, r := 177570, t := 104061, hrt := by decide, hc1 := Block40192.hc1485201, hpExp := Block40192.hpExp485201, ht := by decide },
  { original := ⟨40337, by norm_num⟩, p := 485201, hp := Block40192.hp485201, r := 190919, t := 25483, hrt := by decide, hc1 := Block40192.hc1485201, hpExp := Block40192.hpExp485201, ht := by decide },
  { original := ⟨40338, by norm_num⟩, p := 485311, hp := Block40192.hp485311, r := 167762, t := 191916, hrt := by decide, hc1 := Block40192.hc1485311, hpExp := Block40192.hpExp485311, ht := by decide },
  { original := ⟨40339, by norm_num⟩, p := 485351, hp := Block40192.hp485351, r := 34784, t := 484632, hrt := by decide, hc1 := Block40192.hc1485351, hpExp := Block40192.hpExp485351, ht := by decide },
  { original := ⟨40340, by norm_num⟩, p := 485351, hp := Block40192.hp485351, r := 291760, t := 117495, hrt := by decide, hc1 := Block40192.hc1485351, hpExp := Block40192.hpExp485351, ht := by decide },
  { original := ⟨40341, by norm_num⟩, p := 485351, hp := Block40192.hp485351, r := 388227, t := 368575, hrt := by decide, hc1 := Block40192.hc1485351, hpExp := Block40192.hpExp485351, ht := by decide },
  { original := ⟨40342, by norm_num⟩, p := 485363, hp := Block40192.hp485363, r := 40575, t := 388372, hrt := by decide, hc1 := Block40192.hc1485363, hpExp := Block40192.hpExp485363, ht := by decide },
  { original := ⟨40343, by norm_num⟩, p := 485363, hp := Block40192.hp485363, r := 190045, t := 290320, hrt := by decide, hc1 := Block40192.hc1485363, hpExp := Block40192.hpExp485363, ht := by decide },
  { original := ⟨40344, by norm_num⟩, p := 485363, hp := Block40192.hp485363, r := 275266, t := 292034, hrt := by decide, hc1 := Block40192.hc1485363, hpExp := Block40192.hpExp485363, ht := by decide },
  { original := ⟨40345, by norm_num⟩, p := 485371, hp := Block40192.hp485371, r := 467421, t := 282294, hrt := by decide, hc1 := Block40192.hc1485371, hpExp := Block40192.hpExp485371, ht := by decide },
  { original := ⟨40346, by norm_num⟩, p := 485383, hp := Block40192.hp485383, r := 122609, t := 374067, hrt := by decide, hc1 := Block40192.hc1485383, hpExp := Block40192.hpExp485383, ht := by decide },
  { original := ⟨40347, by norm_num⟩, p := 485383, hp := Block40192.hp485383, r := 372137, t := 128356, hrt := by decide, hc1 := Block40192.hc1485383, hpExp := Block40192.hpExp485383, ht := by decide },
  { original := ⟨40348, by norm_num⟩, p := 485383, hp := Block40192.hp485383, r := 400729, t := 468343, hrt := by decide, hc1 := Block40192.hc1485383, hpExp := Block40192.hpExp485383, ht := by decide },
  { original := ⟨40349, by norm_num⟩, p := 485389, hp := Block40192.hp485389, r := 145255, t := 273815, hrt := by decide, hc1 := Block40192.hc1485389, hpExp := Block40192.hpExp485389, ht := by decide },
  { original := ⟨40350, by norm_num⟩, p := 485437, hp := Block40192.hp485437, r := 390023, t := 7955, hrt := by decide, hc1 := Block40192.hc1485437, hpExp := Block40192.hpExp485437, ht := by decide },
  { original := ⟨40351, by norm_num⟩, p := 485479, hp := Block40192.hp485479, r := 160625, t := 5138, hrt := by decide, hc1 := Block40192.hc1485479, hpExp := Block40192.hpExp485479, ht := by decide },
  { original := ⟨40352, by norm_num⟩, p := 485479, hp := Block40192.hp485479, r := 212924, t := 399373, hrt := by decide, hc1 := Block40192.hc1485479, hpExp := Block40192.hpExp485479, ht := by decide },
  { original := ⟨40353, by norm_num⟩, p := 485479, hp := Block40192.hp485479, r := 442009, t := 80968, hrt := by decide, hc1 := Block40192.hc1485479, hpExp := Block40192.hpExp485479, ht := by decide },
  { original := ⟨40354, by norm_num⟩, p := 485497, hp := Block40192.hp485497, r := 48144, t := 38778, hrt := by decide, hc1 := Block40192.hc1485497, hpExp := Block40192.hpExp485497, ht := by decide },
  { original := ⟨40355, by norm_num⟩, p := 485497, hp := Block40192.hp485497, r := 72208, t := 143533, hrt := by decide, hc1 := Block40192.hc1485497, hpExp := Block40192.hpExp485497, ht := by decide },
  { original := ⟨40356, by norm_num⟩, p := 485497, hp := Block40192.hp485497, r := 297321, t := 303186, hrt := by decide, hc1 := Block40192.hc1485497, hpExp := Block40192.hpExp485497, ht := by decide },
  { original := ⟨40357, by norm_num⟩, p := 485509, hp := Block40192.hp485509, r := 485369, t := 229069, hrt := by decide, hc1 := Block40192.hc1485509, hpExp := Block40192.hpExp485509, ht := by decide },
  { original := ⟨40358, by norm_num⟩, p := 485543, hp := Block40192.hp485543, r := 203064, t := 177694, hrt := by decide, hc1 := Block40192.hc1485543, hpExp := Block40192.hpExp485543, ht := by decide },
  { original := ⟨40359, by norm_num⟩, p := 485593, hp := Block40192.hp485593, r := 219551, t := 158382, hrt := by decide, hc1 := Block40192.hc1485593, hpExp := Block40192.hpExp485593, ht := by decide },
  { original := ⟨40360, by norm_num⟩, p := 485593, hp := Block40192.hp485593, r := 232881, t := 78731, hrt := by decide, hc1 := Block40192.hc1485593, hpExp := Block40192.hpExp485593, ht := by decide },
  { original := ⟨40361, by norm_num⟩, p := 485593, hp := Block40192.hp485593, r := 262865, t := 248480, hrt := by decide, hc1 := Block40192.hc1485593, hpExp := Block40192.hpExp485593, ht := by decide },
  { original := ⟨40362, by norm_num⟩, p := 485603, hp := Block40192.hp485603, r := 4801, t := 17707, hrt := by decide, hc1 := Block40192.hc1485603, hpExp := Block40192.hpExp485603, ht := by decide },
  { original := ⟨40363, by norm_num⟩, p := 485609, hp := Block40192.hp485609, r := 185665, t := 96877, hrt := by decide, hc1 := Block40192.hc1485609, hpExp := Block40192.hpExp485609, ht := by decide },
  { original := ⟨40364, by norm_num⟩, p := 485609, hp := Block40192.hp485609, r := 221434, t := 46824, hrt := by decide, hc1 := Block40192.hc1485609, hpExp := Block40192.hpExp485609, ht := by decide },
  { original := ⟨40365, by norm_num⟩, p := 485609, hp := Block40192.hp485609, r := 350670, t := 341908, hrt := by decide, hc1 := Block40192.hc1485609, hpExp := Block40192.hpExp485609, ht := by decide },
  { original := ⟨40366, by norm_num⟩, p := 485647, hp := Block40192.hp485647, r := 306300, t := 187000, hrt := by decide, hc1 := Block40192.hc1485647, hpExp := Block40192.hpExp485647, ht := by decide },
  { original := ⟨40367, by norm_num⟩, p := 485657, hp := Block40192.hp485657, r := 81148, t := 156061, hrt := by decide, hc1 := Block40192.hc1485657, hpExp := Block40192.hpExp485657, ht := by decide },
  { original := ⟨40368, by norm_num⟩, p := 485657, hp := Block40192.hp485657, r := 114115, t := 92393, hrt := by decide, hc1 := Block40192.hc1485657, hpExp := Block40192.hpExp485657, ht := by decide },
  { original := ⟨40369, by norm_num⟩, p := 485657, hp := Block40192.hp485657, r := 191677, t := 237203, hrt := by decide, hc1 := Block40192.hc1485657, hpExp := Block40192.hpExp485657, ht := by decide },
  { original := ⟨40370, by norm_num⟩, p := 485671, hp := Block40192.hp485671, r := 463137, t := 20069, hrt := by decide, hc1 := Block40192.hc1485671, hpExp := Block40192.hpExp485671, ht := by decide },
  { original := ⟨40371, by norm_num⟩, p := 485689, hp := Block40192.hp485689, r := 430794, t := 234020, hrt := by decide, hc1 := Block40192.hc1485689, hpExp := Block40192.hpExp485689, ht := by decide },
  { original := ⟨40372, by norm_num⟩, p := 485701, hp := Block40192.hp485701, r := 147672, t := 59290, hrt := by decide, hc1 := Block40192.hc1485701, hpExp := Block40192.hpExp485701, ht := by decide },
  { original := ⟨40373, by norm_num⟩, p := 485731, hp := Block40192.hp485731, r := 16987, t := 141576, hrt := by decide, hc1 := Block40192.hc1485731, hpExp := Block40192.hpExp485731, ht := by decide },
  { original := ⟨40374, by norm_num⟩, p := 485731, hp := Block40192.hp485731, r := 22809, t := 313083, hrt := by decide, hc1 := Block40192.hc1485731, hpExp := Block40192.hpExp485731, ht := by decide },
  { original := ⟨40375, by norm_num⟩, p := 485731, hp := Block40192.hp485731, r := 301955, t := 31072, hrt := by decide, hc1 := Block40192.hc1485731, hpExp := Block40192.hpExp485731, ht := by decide },
  { original := ⟨40376, by norm_num⟩, p := 485753, hp := Block40192.hp485753, r := 411984, t := 210312, hrt := by decide, hc1 := Block40192.hc1485753, hpExp := Block40192.hpExp485753, ht := by decide },
  { original := ⟨40377, by norm_num⟩, p := 485827, hp := Block40192.hp485827, r := 311653, t := 38019, hrt := by decide, hc1 := Block40192.hc1485827, hpExp := Block40192.hpExp485827, ht := by decide },
  { original := ⟨40378, by norm_num⟩, p := 485831, hp := Block40192.hp485831, r := 264546, t := 129135, hrt := by decide, hc1 := Block40192.hc1485831, hpExp := Block40192.hpExp485831, ht := by decide },
  { original := ⟨40379, by norm_num⟩, p := 485831, hp := Block40192.hp485831, r := 273288, t := 168823, hrt := by decide, hc1 := Block40192.hc1485831, hpExp := Block40192.hpExp485831, ht := by decide },
  { original := ⟨40380, by norm_num⟩, p := 485831, hp := Block40192.hp485831, r := 291635, t := 187873, hrt := by decide, hc1 := Block40192.hc1485831, hpExp := Block40192.hpExp485831, ht := by decide },
  { original := ⟨40381, by norm_num⟩, p := 485899, hp := Block40192.hp485899, r := 434568, t := 336439, hrt := by decide, hc1 := Block40192.hc1485899, hpExp := Block40192.hpExp485899, ht := by decide },
  { original := ⟨40382, by norm_num⟩, p := 485909, hp := Block40192.hp485909, r := 190350, t := 49311, hrt := by decide, hc1 := Block40192.hc1485909, hpExp := Block40192.hpExp485909, ht := by decide },
  { original := ⟨40383, by norm_num⟩, p := 485909, hp := Block40192.hp485909, r := 402088, t := 434029, hrt := by decide, hc1 := Block40192.hc1485909, hpExp := Block40192.hpExp485909, ht := by decide },
  { original := ⟨40384, by norm_num⟩, p := 485909, hp := Block40192.hp485909, r := 416813, t := 2569, hrt := by decide, hc1 := Block40192.hc1485909, hpExp := Block40192.hpExp485909, ht := by decide },
  { original := ⟨40385, by norm_num⟩, p := 485923, hp := Block40192.hp485923, r := 49300, t := 62974, hrt := by decide, hc1 := Block40192.hc1485923, hpExp := Block40192.hpExp485923, ht := by decide },
  { original := ⟨40386, by norm_num⟩, p := 485923, hp := Block40192.hp485923, r := 51019, t := 430287, hrt := by decide, hc1 := Block40192.hc1485923, hpExp := Block40192.hpExp485923, ht := by decide },
  { original := ⟨40387, by norm_num⟩, p := 485923, hp := Block40192.hp485923, r := 244975, t := 478585, hrt := by decide, hc1 := Block40192.hc1485923, hpExp := Block40192.hpExp485923, ht := by decide },
  { original := ⟨40388, by norm_num⟩, p := 485941, hp := Block40192.hp485941, r := 178471, t := 117411, hrt := by decide, hc1 := Block40192.hc1485941, hpExp := Block40192.hpExp485941, ht := by decide },
  { original := ⟨40389, by norm_num⟩, p := 485959, hp := Block40192.hp485959, r := 41519, t := 200431, hrt := by decide, hc1 := Block40192.hc1485959, hpExp := Block40192.hpExp485959, ht := by decide },
  { original := ⟨40390, by norm_num⟩, p := 485977, hp := Block40192.hp485977, r := 55512, t := 428957, hrt := by decide, hc1 := Block40192.hc1485977, hpExp := Block40192.hpExp485977, ht := by decide },
  { original := ⟨40391, by norm_num⟩, p := 485977, hp := Block40192.hp485977, r := 371753, t := 307727, hrt := by decide, hc1 := Block40192.hc1485977, hpExp := Block40192.hpExp485977, ht := by decide },
  { original := ⟨40392, by norm_num⟩, p := 485977, hp := Block40192.hp485977, r := 462106, t := 235270, hrt := by decide, hc1 := Block40192.hc1485977, hpExp := Block40192.hpExp485977, ht := by decide },
  { original := ⟨40393, by norm_num⟩, p := 486037, hp := Block40192.hp486037, r := 143396, t := 267292, hrt := by decide, hc1 := Block40192.hc1486037, hpExp := Block40192.hpExp486037, ht := by decide },
  { original := ⟨40394, by norm_num⟩, p := 486037, hp := Block40192.hp486037, r := 152300, t := 216763, hrt := by decide, hc1 := Block40192.hc1486037, hpExp := Block40192.hpExp486037, ht := by decide },
  { original := ⟨40395, by norm_num⟩, p := 486037, hp := Block40192.hp486037, r := 287309, t := 1982, hrt := by decide, hc1 := Block40192.hc1486037, hpExp := Block40192.hpExp486037, ht := by decide },
  { original := ⟨40396, by norm_num⟩, p := 486053, hp := Block40192.hp486053, r := 79547, t := 364018, hrt := by decide, hc1 := Block40192.hc1486053, hpExp := Block40192.hpExp486053, ht := by decide },
  { original := ⟨40397, by norm_num⟩, p := 486053, hp := Block40192.hp486053, r := 136562, t := 107353, hrt := by decide, hc1 := Block40192.hc1486053, hpExp := Block40192.hpExp486053, ht := by decide },
  { original := ⟨40398, by norm_num⟩, p := 486053, hp := Block40192.hp486053, r := 294689, t := 14682, hrt := by decide, hc1 := Block40192.hc1486053, hpExp := Block40192.hpExp486053, ht := by decide },
  { original := ⟨40399, by norm_num⟩, p := 486061, hp := Block40192.hp486061, r := 475907, t := 247894, hrt := by decide, hc1 := Block40192.hc1486061, hpExp := Block40192.hpExp486061, ht := by decide },
  { original := ⟨40400, by norm_num⟩, p := 486071, hp := Block40192.hp486071, r := 136268, t := 98155, hrt := by decide, hc1 := Block40192.hc1486071, hpExp := Block40192.hpExp486071, ht := by decide },
  { original := ⟨40401, by norm_num⟩, p := 486071, hp := Block40192.hp486071, r := 308444, t := 204265, hrt := by decide, hc1 := Block40192.hc1486071, hpExp := Block40192.hpExp486071, ht := by decide },
  { original := ⟨40402, by norm_num⟩, p := 486071, hp := Block40192.hp486071, r := 410606, t := 183651, hrt := by decide, hc1 := Block40192.hc1486071, hpExp := Block40192.hpExp486071, ht := by decide },
  { original := ⟨40403, by norm_num⟩, p := 486091, hp := Block40192.hp486091, r := 285204, t := 436910, hrt := by decide, hc1 := Block40192.hc1486091, hpExp := Block40192.hpExp486091, ht := by decide },
  { original := ⟨40404, by norm_num⟩, p := 486119, hp := Block40192.hp486119, r := 219255, t := 371176, hrt := by decide, hc1 := Block40192.hc1486119, hpExp := Block40192.hpExp486119, ht := by decide },
  { original := ⟨40405, by norm_num⟩, p := 486133, hp := Block40192.hp486133, r := 444886, t := 362905, hrt := by decide, hc1 := Block40192.hc1486133, hpExp := Block40192.hpExp486133, ht := by decide },
  { original := ⟨40406, by norm_num⟩, p := 486139, hp := Block40192.hp486139, r := 68560, t := 61367, hrt := by decide, hc1 := Block40192.hc1486139, hpExp := Block40192.hpExp486139, ht := by decide },
  { original := ⟨40407, by norm_num⟩, p := 486163, hp := Block40192.hp486163, r := 222499, t := 429076, hrt := by decide, hc1 := Block40192.hc1486163, hpExp := Block40192.hpExp486163, ht := by decide },
  { original := ⟨40408, by norm_num⟩, p := 486163, hp := Block40192.hp486163, r := 332581, t := 335852, hrt := by decide, hc1 := Block40192.hc1486163, hpExp := Block40192.hpExp486163, ht := by decide },
  { original := ⟨40409, by norm_num⟩, p := 486163, hp := Block40192.hp486163, r := 410774, t := 207398, hrt := by decide, hc1 := Block40192.hc1486163, hpExp := Block40192.hpExp486163, ht := by decide },
  { original := ⟨40410, by norm_num⟩, p := 486179, hp := Block40192.hp486179, r := 330686, t := 237814, hrt := by decide, hc1 := Block40192.hc1486179, hpExp := Block40192.hpExp486179, ht := by decide },
  { original := ⟨40411, by norm_num⟩, p := 486181, hp := Block40192.hp486181, r := 368527, t := 75977, hrt := by decide, hc1 := Block40192.hc1486181, hpExp := Block40192.hpExp486181, ht := by decide },
  { original := ⟨40412, by norm_num⟩, p := 486203, hp := Block40192.hp486203, r := 61485, t := 198523, hrt := by decide, hc1 := Block40192.hc1486203, hpExp := Block40192.hpExp486203, ht := by decide },
  { original := ⟨40413, by norm_num⟩, p := 486221, hp := Block40192.hp486221, r := 184036, t := 8487, hrt := by decide, hc1 := Block40192.hc1486221, hpExp := Block40192.hpExp486221, ht := by decide },
  { original := ⟨40414, by norm_num⟩, p := 486223, hp := Block40192.hp486223, r := 125814, t := 222441, hrt := by decide, hc1 := Block40192.hc1486223, hpExp := Block40192.hpExp486223, ht := by decide },
  { original := ⟨40415, by norm_num⟩, p := 486223, hp := Block40192.hp486223, r := 178379, t := 435881, hrt := by decide, hc1 := Block40192.hc1486223, hpExp := Block40192.hpExp486223, ht := by decide },
  { original := ⟨40416, by norm_num⟩, p := 486223, hp := Block40192.hp486223, r := 207474, t := 314124, hrt := by decide, hc1 := Block40192.hc1486223, hpExp := Block40192.hpExp486223, ht := by decide },
  { original := ⟨40417, by norm_num⟩, p := 486247, hp := Block40192.hp486247, r := 479275, t := 14515, hrt := by decide, hc1 := Block40192.hc1486247, hpExp := Block40192.hpExp486247, ht := by decide },
  { original := ⟨40418, by norm_num⟩, p := 486281, hp := Block40192.hp486281, r := 181666, t := 67986, hrt := by decide, hc1 := Block40192.hc1486281, hpExp := Block40192.hpExp486281, ht := by decide },
  { original := ⟨40419, by norm_num⟩, p := 486293, hp := Block40192.hp486293, r := 60740, t := 112177, hrt := by decide, hc1 := Block40192.hc1486293, hpExp := Block40192.hpExp486293, ht := by decide },
  { original := ⟨40420, by norm_num⟩, p := 486307, hp := Block40192.hp486307, r := 159614, t := 349802, hrt := by decide, hc1 := Block40192.hc1486307, hpExp := Block40192.hpExp486307, ht := by decide },
  { original := ⟨40421, by norm_num⟩, p := 486307, hp := Block40192.hp486307, r := 336415, t := 4039, hrt := by decide, hc1 := Block40192.hc1486307, hpExp := Block40192.hpExp486307, ht := by decide },
  { original := ⟨40422, by norm_num⟩, p := 486307, hp := Block40192.hp486307, r := 372213, t := 132466, hrt := by decide, hc1 := Block40192.hc1486307, hpExp := Block40192.hpExp486307, ht := by decide },
  { original := ⟨40423, by norm_num⟩, p := 486313, hp := Block40192.hp486313, r := 224834, t := 381645, hrt := by decide, hc1 := Block40192.hc1486313, hpExp := Block40192.hpExp486313, ht := by decide },
  { original := ⟨40424, by norm_num⟩, p := 486341, hp := Block40192.hp486341, r := 197563, t := 70927, hrt := by decide, hc1 := Block40192.hc1486341, hpExp := Block40192.hpExp486341, ht := by decide },
  { original := ⟨40425, by norm_num⟩, p := 486377, hp := Block40192.hp486377, r := 89961, t := 224189, hrt := by decide, hc1 := Block40192.hc1486377, hpExp := Block40192.hpExp486377, ht := by decide },
  { original := ⟨40426, by norm_num⟩, p := 486389, hp := Block40192.hp486389, r := 309929, t := 457119, hrt := by decide, hc1 := Block40192.hc1486389, hpExp := Block40192.hpExp486389, ht := by decide },
  { original := ⟨40427, by norm_num⟩, p := 486389, hp := Block40192.hp486389, r := 342407, t := 304030, hrt := by decide, hc1 := Block40192.hc1486389, hpExp := Block40192.hpExp486389, ht := by decide },
  { original := ⟨40428, by norm_num⟩, p := 486389, hp := Block40192.hp486389, r := 458761, t := 211629, hrt := by decide, hc1 := Block40192.hc1486389, hpExp := Block40192.hpExp486389, ht := by decide },
  { original := ⟨40429, by norm_num⟩, p := 486407, hp := Block40192.hp486407, r := 470949, t := 346330, hrt := by decide, hc1 := Block40192.hc1486407, hpExp := Block40192.hpExp486407, ht := by decide },
  { original := ⟨40430, by norm_num⟩, p := 486433, hp := Block40192.hp486433, r := 28134, t := 369697, hrt := by decide, hc1 := Block40192.hc1486433, hpExp := Block40192.hpExp486433, ht := by decide },
  { original := ⟨40431, by norm_num⟩, p := 486433, hp := Block40192.hp486433, r := 230658, t := 291324, hrt := by decide, hc1 := Block40192.hc1486433, hpExp := Block40192.hpExp486433, ht := by decide },
  { original := ⟨40432, by norm_num⟩, p := 486433, hp := Block40192.hp486433, r := 481606, t := 311845, hrt := by decide, hc1 := Block40192.hc1486433, hpExp := Block40192.hpExp486433, ht := by decide },
  { original := ⟨40433, by norm_num⟩, p := 486443, hp := Block40192.hp486443, r := 68325, t := 66160, hrt := by decide, hc1 := Block40192.hc1486443, hpExp := Block40192.hpExp486443, ht := by decide },
  { original := ⟨40434, by norm_num⟩, p := 486491, hp := Block40192.hp486491, r := 233500, t := 299280, hrt := by decide, hc1 := Block40192.hc1486491, hpExp := Block40192.hpExp486491, ht := by decide },
  { original := ⟨40435, by norm_num⟩, p := 486509, hp := Block40192.hp486509, r := 239329, t := 71349, hrt := by decide, hc1 := Block40192.hc1486509, hpExp := Block40192.hpExp486509, ht := by decide },
  { original := ⟨40436, by norm_num⟩, p := 486527, hp := Block40192.hp486527, r := 109940, t := 362807, hrt := by decide, hc1 := Block40192.hc1486527, hpExp := Block40192.hpExp486527, ht := by decide },
  { original := ⟨40437, by norm_num⟩, p := 486559, hp := Block40192.hp486559, r := 158880, t := 303076, hrt := by decide, hc1 := Block40192.hc1486559, hpExp := Block40192.hpExp486559, ht := by decide },
  { original := ⟨40438, by norm_num⟩, p := 486569, hp := Block40192.hp486569, r := 309233, t := 62950, hrt := by decide, hc1 := Block40192.hc1486569, hpExp := Block40192.hpExp486569, ht := by decide },
  { original := ⟨40439, by norm_num⟩, p := 486641, hp := Block40192.hp486641, r := 411259, t := 310872, hrt := by decide, hc1 := Block40192.hc1486641, hpExp := Block40192.hpExp486641, ht := by decide },
  { original := ⟨40440, by norm_num⟩, p := 486643, hp := Block40192.hp486643, r := 278490, t := 55107, hrt := by decide, hc1 := Block40192.hc1486643, hpExp := Block40192.hpExp486643, ht := by decide },
  { original := ⟨40441, by norm_num⟩, p := 486667, hp := Block40192.hp486667, r := 150457, t := 77500, hrt := by decide, hc1 := Block40192.hc1486667, hpExp := Block40192.hpExp486667, ht := by decide },
  { original := ⟨40442, by norm_num⟩, p := 486671, hp := Block40192.hp486671, r := 148708, t := 448104, hrt := by decide, hc1 := Block40192.hc1486671, hpExp := Block40192.hpExp486671, ht := by decide },
  { original := ⟨40443, by norm_num⟩, p := 486677, hp := Block40192.hp486677, r := 450204, t := 57098, hrt := by decide, hc1 := Block40192.hc1486677, hpExp := Block40192.hpExp486677, ht := by decide },
  { original := ⟨40444, by norm_num⟩, p := 486713, hp := Block40192.hp486713, r := 304255, t := 54481, hrt := by decide, hc1 := Block40192.hc1486713, hpExp := Block40192.hpExp486713, ht := by decide },
  { original := ⟨40445, by norm_num⟩, p := 486757, hp := Block40192.hp486757, r := 357098, t := 13367, hrt := by decide, hc1 := Block40192.hc1486757, hpExp := Block40192.hpExp486757, ht := by decide },
  { original := ⟨40446, by norm_num⟩, p := 486767, hp := Block40192.hp486767, r := 212100, t := 255411, hrt := by decide, hc1 := Block40192.hc1486767, hpExp := Block40192.hpExp486767, ht := by decide },
  { original := ⟨40447, by norm_num⟩, p := 486781, hp := Block40192.hp486781, r := 166211, t := 481959, hrt := by decide, hc1 := Block40192.hc1486781, hpExp := Block40192.hpExp486781, ht := by decide },
  { original := ⟨40448, by norm_num⟩, p := 486797, hp := Block40192.hp486797, r := 103651, t := 484110, hrt := by decide, hc1 := Block40192.hc1486797, hpExp := Block40192.hpExp486797, ht := by decide },
  { original := ⟨40449, by norm_num⟩, p := 486817, hp := Block40192.hp486817, r := 172116, t := 267696, hrt := by decide, hc1 := Block40192.hc1486817, hpExp := Block40192.hpExp486817, ht := by decide },
  { original := ⟨40450, by norm_num⟩, p := 486833, hp := Block40192.hp486833, r := 178566, t := 312815, hrt := by decide, hc1 := Block40192.hc1486833, hpExp := Block40192.hpExp486833, ht := by decide },
  { original := ⟨40451, by norm_num⟩, p := 486833, hp := Block40192.hp486833, r := 310912, t := 80223, hrt := by decide, hc1 := Block40192.hc1486833, hpExp := Block40192.hpExp486833, ht := by decide },
  { original := ⟨40452, by norm_num⟩, p := 486833, hp := Block40192.hp486833, r := 330299, t := 93795, hrt := by decide, hc1 := Block40192.hc1486833, hpExp := Block40192.hpExp486833, ht := by decide },
  { original := ⟨40453, by norm_num⟩, p := 486839, hp := Block40192.hp486839, r := 377277, t := 285846, hrt := by decide, hc1 := Block40192.hc1486839, hpExp := Block40192.hpExp486839, ht := by decide },
  { original := ⟨40454, by norm_num⟩, p := 486869, hp := Block40192.hp486869, r := 464608, t := 58139, hrt := by decide, hc1 := Block40192.hc1486869, hpExp := Block40192.hpExp486869, ht := by decide },
  { original := ⟨40455, by norm_num⟩, p := 486907, hp := Block40192.hp486907, r := 337559, t := 456179, hrt := by decide, hc1 := Block40192.hc1486907, hpExp := Block40192.hpExp486907, ht := by decide },
  { original := ⟨40456, by norm_num⟩, p := 486923, hp := Block40192.hp486923, r := 320544, t := 306204, hrt := by decide, hc1 := Block40192.hc1486923, hpExp := Block40192.hpExp486923, ht := by decide },
  { original := ⟨40457, by norm_num⟩, p := 486943, hp := Block40192.hp486943, r := 138010, t := 420019, hrt := by decide, hc1 := Block40192.hc1486943, hpExp := Block40192.hpExp486943, ht := by decide },
  { original := ⟨40458, by norm_num⟩, p := 486949, hp := Block40192.hp486949, r := 448820, t := 147021, hrt := by decide, hc1 := Block40192.hc1486949, hpExp := Block40192.hpExp486949, ht := by decide },
  { original := ⟨40459, by norm_num⟩, p := 486971, hp := Block40192.hp486971, r := 106495, t := 200377, hrt := by decide, hc1 := Block40192.hc1486971, hpExp := Block40192.hpExp486971, ht := by decide },
  { original := ⟨40460, by norm_num⟩, p := 486977, hp := Block40192.hp486977, r := 477065, t := 182242, hrt := by decide, hc1 := Block40192.hc1486977, hpExp := Block40192.hpExp486977, ht := by decide },
  { original := ⟨40461, by norm_num⟩, p := 487013, hp := Block40192.hp487013, r := 89822, t := 89063, hrt := by decide, hc1 := Block40192.hc1487013, hpExp := Block40192.hpExp487013, ht := by decide },
  { original := ⟨40462, by norm_num⟩, p := 487051, hp := Block40192.hp487051, r := 45755, t := 215033, hrt := by decide, hc1 := Block40192.hc1487051, hpExp := Block40192.hpExp487051, ht := by decide },
  { original := ⟨40463, by norm_num⟩, p := 487051, hp := Block40192.hp487051, r := 249484, t := 468786, hrt := by decide, hc1 := Block40192.hc1487051, hpExp := Block40192.hpExp487051, ht := by decide },
  { original := ⟨40464, by norm_num⟩, p := 487051, hp := Block40192.hp487051, r := 361315, t := 290283, hrt := by decide, hc1 := Block40192.hc1487051, hpExp := Block40192.hpExp487051, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime40192 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert40192 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert40192_original : CertSeq 40192 cert40192 := by intro i; fin_cases i <;> rfl

theorem cert40192_rawRoot (i : Fin 256) : rawEval (cert40192 i).p (cert40192 i).r = 0 := by
  exact cert_rawRoot (cert40192 i)

@[simp] theorem prime40192_absNorm (i : Fin 256) :
    (prime40192 i).asIdeal.absNorm = (cert40192 i).p := by
  simp [prime40192]

@[simp] theorem prime40192_inertiaDeg (i : Fin 256) :
    (prime40192 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime40192]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert40192_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert40192_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime40192_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime40192_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
