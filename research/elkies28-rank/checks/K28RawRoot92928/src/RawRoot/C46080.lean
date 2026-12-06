import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block46080
theorem hp561767 : Nat.Prime 561767 := by norm_num
theorem hc1561767 : (K28Cubic.c1 : ZMod 561767) ≠ 0 := by decide
theorem hpExp561767 : ¬ 561767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 561767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp561787 : Nat.Prime 561787 := by norm_num
theorem hc1561787 : (K28Cubic.c1 : ZMod 561787) ≠ 0 := by decide
theorem hpExp561787 : ¬ 561787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 561787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp561797 : Nat.Prime 561797 := by norm_num
theorem hc1561797 : (K28Cubic.c1 : ZMod 561797) ≠ 0 := by decide
theorem hpExp561797 : ¬ 561797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 561797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp561829 : Nat.Prime 561829 := by norm_num
theorem hc1561829 : (K28Cubic.c1 : ZMod 561829) ≠ 0 := by decide
theorem hpExp561829 : ¬ 561829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 561829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp561839 : Nat.Prime 561839 := by norm_num
theorem hc1561839 : (K28Cubic.c1 : ZMod 561839) ≠ 0 := by decide
theorem hpExp561839 : ¬ 561839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 561839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp561907 : Nat.Prime 561907 := by norm_num
theorem hc1561907 : (K28Cubic.c1 : ZMod 561907) ≠ 0 := by decide
theorem hpExp561907 : ¬ 561907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 561907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp561923 : Nat.Prime 561923 := by norm_num
theorem hc1561923 : (K28Cubic.c1 : ZMod 561923) ≠ 0 := by decide
theorem hpExp561923 : ¬ 561923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 561923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp561943 : Nat.Prime 561943 := by norm_num
theorem hc1561943 : (K28Cubic.c1 : ZMod 561943) ≠ 0 := by decide
theorem hpExp561943 : ¬ 561943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 561943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp561947 : Nat.Prime 561947 := by norm_num
theorem hc1561947 : (K28Cubic.c1 : ZMod 561947) ≠ 0 := by decide
theorem hpExp561947 : ¬ 561947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 561947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp561973 : Nat.Prime 561973 := by norm_num
theorem hc1561973 : (K28Cubic.c1 : ZMod 561973) ≠ 0 := by decide
theorem hpExp561973 : ¬ 561973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 561973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp561983 : Nat.Prime 561983 := by norm_num
theorem hc1561983 : (K28Cubic.c1 : ZMod 561983) ≠ 0 := by decide
theorem hpExp561983 : ¬ 561983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 561983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp561997 : Nat.Prime 561997 := by norm_num
theorem hc1561997 : (K28Cubic.c1 : ZMod 561997) ≠ 0 := by decide
theorem hpExp561997 : ¬ 561997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 561997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp562019 : Nat.Prime 562019 := by norm_num
theorem hc1562019 : (K28Cubic.c1 : ZMod 562019) ≠ 0 := by decide
theorem hpExp562019 : ¬ 562019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 562019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp562043 : Nat.Prime 562043 := by norm_num
theorem hc1562043 : (K28Cubic.c1 : ZMod 562043) ≠ 0 := by decide
theorem hpExp562043 : ¬ 562043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 562043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp562091 : Nat.Prime 562091 := by norm_num
theorem hc1562091 : (K28Cubic.c1 : ZMod 562091) ≠ 0 := by decide
theorem hpExp562091 : ¬ 562091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 562091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp562147 : Nat.Prime 562147 := by norm_num
theorem hc1562147 : (K28Cubic.c1 : ZMod 562147) ≠ 0 := by decide
theorem hpExp562147 : ¬ 562147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 562147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp562181 : Nat.Prime 562181 := by norm_num
theorem hc1562181 : (K28Cubic.c1 : ZMod 562181) ≠ 0 := by decide
theorem hpExp562181 : ¬ 562181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 562181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp562193 : Nat.Prime 562193 := by norm_num
theorem hc1562193 : (K28Cubic.c1 : ZMod 562193) ≠ 0 := by decide
theorem hpExp562193 : ¬ 562193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 562193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp562201 : Nat.Prime 562201 := by norm_num
theorem hc1562201 : (K28Cubic.c1 : ZMod 562201) ≠ 0 := by decide
theorem hpExp562201 : ¬ 562201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 562201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp562231 : Nat.Prime 562231 := by norm_num
theorem hc1562231 : (K28Cubic.c1 : ZMod 562231) ≠ 0 := by decide
theorem hpExp562231 : ¬ 562231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 562231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp562259 : Nat.Prime 562259 := by norm_num
theorem hc1562259 : (K28Cubic.c1 : ZMod 562259) ≠ 0 := by decide
theorem hpExp562259 : ¬ 562259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 562259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp562283 : Nat.Prime 562283 := by norm_num
theorem hc1562283 : (K28Cubic.c1 : ZMod 562283) ≠ 0 := by decide
theorem hpExp562283 : ¬ 562283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 562283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp562297 : Nat.Prime 562297 := by norm_num
theorem hc1562297 : (K28Cubic.c1 : ZMod 562297) ≠ 0 := by decide
theorem hpExp562297 : ¬ 562297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 562297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp562301 : Nat.Prime 562301 := by norm_num
theorem hc1562301 : (K28Cubic.c1 : ZMod 562301) ≠ 0 := by decide
theorem hpExp562301 : ¬ 562301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 562301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp562313 : Nat.Prime 562313 := by norm_num
theorem hc1562313 : (K28Cubic.c1 : ZMod 562313) ≠ 0 := by decide
theorem hpExp562313 : ¬ 562313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 562313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp562333 : Nat.Prime 562333 := by norm_num
theorem hc1562333 : (K28Cubic.c1 : ZMod 562333) ≠ 0 := by decide
theorem hpExp562333 : ¬ 562333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 562333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp562337 : Nat.Prime 562337 := by norm_num
theorem hc1562337 : (K28Cubic.c1 : ZMod 562337) ≠ 0 := by decide
theorem hpExp562337 : ¬ 562337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 562337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp562349 : Nat.Prime 562349 := by norm_num
theorem hc1562349 : (K28Cubic.c1 : ZMod 562349) ≠ 0 := by decide
theorem hpExp562349 : ¬ 562349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 562349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp562351 : Nat.Prime 562351 := by norm_num
theorem hc1562351 : (K28Cubic.c1 : ZMod 562351) ≠ 0 := by decide
theorem hpExp562351 : ¬ 562351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 562351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp562361 : Nat.Prime 562361 := by norm_num
theorem hc1562361 : (K28Cubic.c1 : ZMod 562361) ≠ 0 := by decide
theorem hpExp562361 : ¬ 562361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 562361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp562399 : Nat.Prime 562399 := by norm_num
theorem hc1562399 : (K28Cubic.c1 : ZMod 562399) ≠ 0 := by decide
theorem hpExp562399 : ¬ 562399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 562399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp562403 : Nat.Prime 562403 := by norm_num
theorem hc1562403 : (K28Cubic.c1 : ZMod 562403) ≠ 0 := by decide
theorem hpExp562403 : ¬ 562403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 562403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp562409 : Nat.Prime 562409 := by norm_num
theorem hc1562409 : (K28Cubic.c1 : ZMod 562409) ≠ 0 := by decide
theorem hpExp562409 : ¬ 562409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 562409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp562417 : Nat.Prime 562417 := by norm_num
theorem hc1562417 : (K28Cubic.c1 : ZMod 562417) ≠ 0 := by decide
theorem hpExp562417 : ¬ 562417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 562417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp562421 : Nat.Prime 562421 := by norm_num
theorem hc1562421 : (K28Cubic.c1 : ZMod 562421) ≠ 0 := by decide
theorem hpExp562421 : ¬ 562421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 562421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp562439 : Nat.Prime 562439 := by norm_num
theorem hc1562439 : (K28Cubic.c1 : ZMod 562439) ≠ 0 := by decide
theorem hpExp562439 : ¬ 562439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 562439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp562459 : Nat.Prime 562459 := by norm_num
theorem hc1562459 : (K28Cubic.c1 : ZMod 562459) ≠ 0 := by decide
theorem hpExp562459 : ¬ 562459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 562459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp562477 : Nat.Prime 562477 := by norm_num
theorem hc1562477 : (K28Cubic.c1 : ZMod 562477) ≠ 0 := by decide
theorem hpExp562477 : ¬ 562477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 562477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp562501 : Nat.Prime 562501 := by norm_num
theorem hc1562501 : (K28Cubic.c1 : ZMod 562501) ≠ 0 := by decide
theorem hpExp562501 : ¬ 562501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 562501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp562517 : Nat.Prime 562517 := by norm_num
theorem hc1562517 : (K28Cubic.c1 : ZMod 562517) ≠ 0 := by decide
theorem hpExp562517 : ¬ 562517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 562517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp562519 : Nat.Prime 562519 := by norm_num
theorem hc1562519 : (K28Cubic.c1 : ZMod 562519) ≠ 0 := by decide
theorem hpExp562519 : ¬ 562519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 562519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp562577 : Nat.Prime 562577 := by norm_num
theorem hc1562577 : (K28Cubic.c1 : ZMod 562577) ≠ 0 := by decide
theorem hpExp562577 : ¬ 562577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 562577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp562589 : Nat.Prime 562589 := by norm_num
theorem hc1562589 : (K28Cubic.c1 : ZMod 562589) ≠ 0 := by decide
theorem hpExp562589 : ¬ 562589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 562589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp562591 : Nat.Prime 562591 := by norm_num
theorem hc1562591 : (K28Cubic.c1 : ZMod 562591) ≠ 0 := by decide
theorem hpExp562591 : ¬ 562591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 562591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp562607 : Nat.Prime 562607 := by norm_num
theorem hc1562607 : (K28Cubic.c1 : ZMod 562607) ≠ 0 := by decide
theorem hpExp562607 : ¬ 562607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 562607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp562613 : Nat.Prime 562613 := by norm_num
theorem hc1562613 : (K28Cubic.c1 : ZMod 562613) ≠ 0 := by decide
theorem hpExp562613 : ¬ 562613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 562613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp562621 : Nat.Prime 562621 := by norm_num
theorem hc1562621 : (K28Cubic.c1 : ZMod 562621) ≠ 0 := by decide
theorem hpExp562621 : ¬ 562621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 562621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp562631 : Nat.Prime 562631 := by norm_num
theorem hc1562631 : (K28Cubic.c1 : ZMod 562631) ≠ 0 := by decide
theorem hpExp562631 : ¬ 562631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 562631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp562633 : Nat.Prime 562633 := by norm_num
theorem hc1562633 : (K28Cubic.c1 : ZMod 562633) ≠ 0 := by decide
theorem hpExp562633 : ¬ 562633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 562633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp562663 : Nat.Prime 562663 := by norm_num
theorem hc1562663 : (K28Cubic.c1 : ZMod 562663) ≠ 0 := by decide
theorem hpExp562663 : ¬ 562663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 562663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp562669 : Nat.Prime 562669 := by norm_num
theorem hc1562669 : (K28Cubic.c1 : ZMod 562669) ≠ 0 := by decide
theorem hpExp562669 : ¬ 562669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 562669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp562673 : Nat.Prime 562673 := by norm_num
theorem hc1562673 : (K28Cubic.c1 : ZMod 562673) ≠ 0 := by decide
theorem hpExp562673 : ¬ 562673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 562673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp562691 : Nat.Prime 562691 := by norm_num
theorem hc1562691 : (K28Cubic.c1 : ZMod 562691) ≠ 0 := by decide
theorem hpExp562691 : ¬ 562691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 562691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp562693 : Nat.Prime 562693 := by norm_num
theorem hc1562693 : (K28Cubic.c1 : ZMod 562693) ≠ 0 := by decide
theorem hpExp562693 : ¬ 562693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 562693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp562703 : Nat.Prime 562703 := by norm_num
theorem hc1562703 : (K28Cubic.c1 : ZMod 562703) ≠ 0 := by decide
theorem hpExp562703 : ¬ 562703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 562703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp562711 : Nat.Prime 562711 := by norm_num
theorem hc1562711 : (K28Cubic.c1 : ZMod 562711) ≠ 0 := by decide
theorem hpExp562711 : ¬ 562711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 562711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp562721 : Nat.Prime 562721 := by norm_num
theorem hc1562721 : (K28Cubic.c1 : ZMod 562721) ≠ 0 := by decide
theorem hpExp562721 : ¬ 562721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 562721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp562739 : Nat.Prime 562739 := by norm_num
theorem hc1562739 : (K28Cubic.c1 : ZMod 562739) ≠ 0 := by decide
theorem hpExp562739 : ¬ 562739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 562739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp562753 : Nat.Prime 562753 := by norm_num
theorem hc1562753 : (K28Cubic.c1 : ZMod 562753) ≠ 0 := by decide
theorem hpExp562753 : ¬ 562753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 562753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp562759 : Nat.Prime 562759 := by norm_num
theorem hc1562759 : (K28Cubic.c1 : ZMod 562759) ≠ 0 := by decide
theorem hpExp562759 : ¬ 562759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 562759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp562763 : Nat.Prime 562763 := by norm_num
theorem hc1562763 : (K28Cubic.c1 : ZMod 562763) ≠ 0 := by decide
theorem hpExp562763 : ¬ 562763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 562763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp562789 : Nat.Prime 562789 := by norm_num
theorem hc1562789 : (K28Cubic.c1 : ZMod 562789) ≠ 0 := by decide
theorem hpExp562789 : ¬ 562789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 562789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp562831 : Nat.Prime 562831 := by norm_num
theorem hc1562831 : (K28Cubic.c1 : ZMod 562831) ≠ 0 := by decide
theorem hpExp562831 : ¬ 562831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 562831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp562901 : Nat.Prime 562901 := by norm_num
theorem hc1562901 : (K28Cubic.c1 : ZMod 562901) ≠ 0 := by decide
theorem hpExp562901 : ¬ 562901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 562901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp562909 : Nat.Prime 562909 := by norm_num
theorem hc1562909 : (K28Cubic.c1 : ZMod 562909) ≠ 0 := by decide
theorem hpExp562909 : ¬ 562909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 562909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp562949 : Nat.Prime 562949 := by norm_num
theorem hc1562949 : (K28Cubic.c1 : ZMod 562949) ≠ 0 := by decide
theorem hpExp562949 : ¬ 562949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 562949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp562963 : Nat.Prime 562963 := by norm_num
theorem hc1562963 : (K28Cubic.c1 : ZMod 562963) ≠ 0 := by decide
theorem hpExp562963 : ¬ 562963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 562963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp562973 : Nat.Prime 562973 := by norm_num
theorem hc1562973 : (K28Cubic.c1 : ZMod 562973) ≠ 0 := by decide
theorem hpExp562973 : ¬ 562973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 562973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp562979 : Nat.Prime 562979 := by norm_num
theorem hc1562979 : (K28Cubic.c1 : ZMod 562979) ≠ 0 := by decide
theorem hpExp562979 : ¬ 562979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 562979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp562987 : Nat.Prime 562987 := by norm_num
theorem hc1562987 : (K28Cubic.c1 : ZMod 562987) ≠ 0 := by decide
theorem hpExp562987 : ¬ 562987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 562987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp563009 : Nat.Prime 563009 := by norm_num
theorem hc1563009 : (K28Cubic.c1 : ZMod 563009) ≠ 0 := by decide
theorem hpExp563009 : ¬ 563009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 563009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp563011 : Nat.Prime 563011 := by norm_num
theorem hc1563011 : (K28Cubic.c1 : ZMod 563011) ≠ 0 := by decide
theorem hpExp563011 : ¬ 563011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 563011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp563021 : Nat.Prime 563021 := by norm_num
theorem hc1563021 : (K28Cubic.c1 : ZMod 563021) ≠ 0 := by decide
theorem hpExp563021 : ¬ 563021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 563021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp563039 : Nat.Prime 563039 := by norm_num
theorem hc1563039 : (K28Cubic.c1 : ZMod 563039) ≠ 0 := by decide
theorem hpExp563039 : ¬ 563039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 563039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp563047 : Nat.Prime 563047 := by norm_num
theorem hc1563047 : (K28Cubic.c1 : ZMod 563047) ≠ 0 := by decide
theorem hpExp563047 : ¬ 563047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 563047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp563051 : Nat.Prime 563051 := by norm_num
theorem hc1563051 : (K28Cubic.c1 : ZMod 563051) ≠ 0 := by decide
theorem hpExp563051 : ¬ 563051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 563051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp563077 : Nat.Prime 563077 := by norm_num
theorem hc1563077 : (K28Cubic.c1 : ZMod 563077) ≠ 0 := by decide
theorem hpExp563077 : ¬ 563077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 563077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp563113 : Nat.Prime 563113 := by norm_num
theorem hc1563113 : (K28Cubic.c1 : ZMod 563113) ≠ 0 := by decide
theorem hpExp563113 : ¬ 563113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 563113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp563131 : Nat.Prime 563131 := by norm_num
theorem hc1563131 : (K28Cubic.c1 : ZMod 563131) ≠ 0 := by decide
theorem hpExp563131 : ¬ 563131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 563131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp563183 : Nat.Prime 563183 := by norm_num
theorem hc1563183 : (K28Cubic.c1 : ZMod 563183) ≠ 0 := by decide
theorem hpExp563183 : ¬ 563183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 563183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp563197 : Nat.Prime 563197 := by norm_num
theorem hc1563197 : (K28Cubic.c1 : ZMod 563197) ≠ 0 := by decide
theorem hpExp563197 : ¬ 563197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 563197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp563219 : Nat.Prime 563219 := by norm_num
theorem hc1563219 : (K28Cubic.c1 : ZMod 563219) ≠ 0 := by decide
theorem hpExp563219 : ¬ 563219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 563219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp563249 : Nat.Prime 563249 := by norm_num
theorem hc1563249 : (K28Cubic.c1 : ZMod 563249) ≠ 0 := by decide
theorem hpExp563249 : ¬ 563249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 563249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp563263 : Nat.Prime 563263 := by norm_num
theorem hc1563263 : (K28Cubic.c1 : ZMod 563263) ≠ 0 := by decide
theorem hpExp563263 : ¬ 563263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 563263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp563287 : Nat.Prime 563287 := by norm_num
theorem hc1563287 : (K28Cubic.c1 : ZMod 563287) ≠ 0 := by decide
theorem hpExp563287 : ¬ 563287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 563287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp563327 : Nat.Prime 563327 := by norm_num
theorem hc1563327 : (K28Cubic.c1 : ZMod 563327) ≠ 0 := by decide
theorem hpExp563327 : ¬ 563327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 563327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp563401 : Nat.Prime 563401 := by norm_num
theorem hc1563401 : (K28Cubic.c1 : ZMod 563401) ≠ 0 := by decide
theorem hpExp563401 : ¬ 563401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 563401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp563411 : Nat.Prime 563411 := by norm_num
theorem hc1563411 : (K28Cubic.c1 : ZMod 563411) ≠ 0 := by decide
theorem hpExp563411 : ¬ 563411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 563411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp563419 : Nat.Prime 563419 := by norm_num
theorem hc1563419 : (K28Cubic.c1 : ZMod 563419) ≠ 0 := by decide
theorem hpExp563419 : ¬ 563419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 563419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp563447 : Nat.Prime 563447 := by norm_num
theorem hc1563447 : (K28Cubic.c1 : ZMod 563447) ≠ 0 := by decide
theorem hpExp563447 : ¬ 563447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 563447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp563467 : Nat.Prime 563467 := by norm_num
theorem hc1563467 : (K28Cubic.c1 : ZMod 563467) ≠ 0 := by decide
theorem hpExp563467 : ¬ 563467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 563467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp563503 : Nat.Prime 563503 := by norm_num
theorem hc1563503 : (K28Cubic.c1 : ZMod 563503) ≠ 0 := by decide
theorem hpExp563503 : ¬ 563503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 563503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp563543 : Nat.Prime 563543 := by norm_num
theorem hc1563543 : (K28Cubic.c1 : ZMod 563543) ≠ 0 := by decide
theorem hpExp563543 : ¬ 563543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 563543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp563551 : Nat.Prime 563551 := by norm_num
theorem hc1563551 : (K28Cubic.c1 : ZMod 563551) ≠ 0 := by decide
theorem hpExp563551 : ¬ 563551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 563551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp563561 : Nat.Prime 563561 := by norm_num
theorem hc1563561 : (K28Cubic.c1 : ZMod 563561) ≠ 0 := by decide
theorem hpExp563561 : ¬ 563561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 563561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp563587 : Nat.Prime 563587 := by norm_num
theorem hc1563587 : (K28Cubic.c1 : ZMod 563587) ≠ 0 := by decide
theorem hpExp563587 : ¬ 563587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 563587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp563599 : Nat.Prime 563599 := by norm_num
theorem hc1563599 : (K28Cubic.c1 : ZMod 563599) ≠ 0 := by decide
theorem hpExp563599 : ¬ 563599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 563599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp563623 : Nat.Prime 563623 := by norm_num
theorem hc1563623 : (K28Cubic.c1 : ZMod 563623) ≠ 0 := by decide
theorem hpExp563623 : ¬ 563623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 563623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp563657 : Nat.Prime 563657 := by norm_num
theorem hc1563657 : (K28Cubic.c1 : ZMod 563657) ≠ 0 := by decide
theorem hpExp563657 : ¬ 563657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 563657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp563663 : Nat.Prime 563663 := by norm_num
theorem hc1563663 : (K28Cubic.c1 : ZMod 563663) ≠ 0 := by decide
theorem hpExp563663 : ¬ 563663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 563663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp563743 : Nat.Prime 563743 := by norm_num
theorem hc1563743 : (K28Cubic.c1 : ZMod 563743) ≠ 0 := by decide
theorem hpExp563743 : ¬ 563743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 563743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp563747 : Nat.Prime 563747 := by norm_num
theorem hc1563747 : (K28Cubic.c1 : ZMod 563747) ≠ 0 := by decide
theorem hpExp563747 : ¬ 563747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 563747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp563777 : Nat.Prime 563777 := by norm_num
theorem hc1563777 : (K28Cubic.c1 : ZMod 563777) ≠ 0 := by decide
theorem hpExp563777 : ¬ 563777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 563777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp563809 : Nat.Prime 563809 := by norm_num
theorem hc1563809 : (K28Cubic.c1 : ZMod 563809) ≠ 0 := by decide
theorem hpExp563809 : ¬ 563809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 563809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp563813 : Nat.Prime 563813 := by norm_num
theorem hc1563813 : (K28Cubic.c1 : ZMod 563813) ≠ 0 := by decide
theorem hpExp563813 : ¬ 563813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 563813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp563821 : Nat.Prime 563821 := by norm_num
theorem hc1563821 : (K28Cubic.c1 : ZMod 563821) ≠ 0 := by decide
theorem hpExp563821 : ¬ 563821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 563821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp563831 : Nat.Prime 563831 := by norm_num
theorem hc1563831 : (K28Cubic.c1 : ZMod 563831) ≠ 0 := by decide
theorem hpExp563831 : ¬ 563831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 563831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp563837 : Nat.Prime 563837 := by norm_num
theorem hc1563837 : (K28Cubic.c1 : ZMod 563837) ≠ 0 := by decide
theorem hpExp563837 : ¬ 563837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 563837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp563851 : Nat.Prime 563851 := by norm_num
theorem hc1563851 : (K28Cubic.c1 : ZMod 563851) ≠ 0 := by decide
theorem hpExp563851 : ¬ 563851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 563851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp563881 : Nat.Prime 563881 := by norm_num
theorem hc1563881 : (K28Cubic.c1 : ZMod 563881) ≠ 0 := by decide
theorem hpExp563881 : ¬ 563881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 563881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp563887 : Nat.Prime 563887 := by norm_num
theorem hc1563887 : (K28Cubic.c1 : ZMod 563887) ≠ 0 := by decide
theorem hpExp563887 : ¬ 563887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 563887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp563897 : Nat.Prime 563897 := by norm_num
theorem hc1563897 : (K28Cubic.c1 : ZMod 563897) ≠ 0 := by decide
theorem hpExp563897 : ¬ 563897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 563897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp563929 : Nat.Prime 563929 := by norm_num
theorem hc1563929 : (K28Cubic.c1 : ZMod 563929) ≠ 0 := by decide
theorem hpExp563929 : ¬ 563929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 563929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp563933 : Nat.Prime 563933 := by norm_num
theorem hc1563933 : (K28Cubic.c1 : ZMod 563933) ≠ 0 := by decide
theorem hpExp563933 : ¬ 563933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 563933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp563947 : Nat.Prime 563947 := by norm_num
theorem hc1563947 : (K28Cubic.c1 : ZMod 563947) ≠ 0 := by decide
theorem hpExp563947 : ¬ 563947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 563947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp563971 : Nat.Prime 563971 := by norm_num
theorem hc1563971 : (K28Cubic.c1 : ZMod 563971) ≠ 0 := by decide
theorem hpExp563971 : ¬ 563971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 563971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp563999 : Nat.Prime 563999 := by norm_num
theorem hc1563999 : (K28Cubic.c1 : ZMod 563999) ≠ 0 := by decide
theorem hpExp563999 : ¬ 563999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 563999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp564013 : Nat.Prime 564013 := by norm_num
theorem hc1564013 : (K28Cubic.c1 : ZMod 564013) ≠ 0 := by decide
theorem hpExp564013 : ¬ 564013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 564013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp564059 : Nat.Prime 564059 := by norm_num
theorem hc1564059 : (K28Cubic.c1 : ZMod 564059) ≠ 0 := by decide
theorem hpExp564059 : ¬ 564059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 564059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp564061 : Nat.Prime 564061 := by norm_num
theorem hc1564061 : (K28Cubic.c1 : ZMod 564061) ≠ 0 := by decide
theorem hpExp564061 : ¬ 564061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 564061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp564097 : Nat.Prime 564097 := by norm_num
theorem hc1564097 : (K28Cubic.c1 : ZMod 564097) ≠ 0 := by decide
theorem hpExp564097 : ¬ 564097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 564097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp564133 : Nat.Prime 564133 := by norm_num
theorem hc1564133 : (K28Cubic.c1 : ZMod 564133) ≠ 0 := by decide
theorem hpExp564133 : ¬ 564133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 564133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp564149 : Nat.Prime 564149 := by norm_num
theorem hc1564149 : (K28Cubic.c1 : ZMod 564149) ≠ 0 := by decide
theorem hpExp564149 : ¬ 564149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 564149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp564173 : Nat.Prime 564173 := by norm_num
theorem hc1564173 : (K28Cubic.c1 : ZMod 564173) ≠ 0 := by decide
theorem hpExp564173 : ¬ 564173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 564173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp564191 : Nat.Prime 564191 := by norm_num
theorem hc1564191 : (K28Cubic.c1 : ZMod 564191) ≠ 0 := by decide
theorem hpExp564191 : ¬ 564191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 564191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp564227 : Nat.Prime 564227 := by norm_num
theorem hc1564227 : (K28Cubic.c1 : ZMod 564227) ≠ 0 := by decide
theorem hpExp564227 : ¬ 564227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 564227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp564229 : Nat.Prime 564229 := by norm_num
theorem hc1564229 : (K28Cubic.c1 : ZMod 564229) ≠ 0 := by decide
theorem hpExp564229 : ¬ 564229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 564229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp564233 : Nat.Prime 564233 := by norm_num
theorem hc1564233 : (K28Cubic.c1 : ZMod 564233) ≠ 0 := by decide
theorem hpExp564233 : ¬ 564233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 564233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp564251 : Nat.Prime 564251 := by norm_num
theorem hc1564251 : (K28Cubic.c1 : ZMod 564251) ≠ 0 := by decide
theorem hpExp564251 : ¬ 564251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 564251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp564299 : Nat.Prime 564299 := by norm_num
theorem hc1564299 : (K28Cubic.c1 : ZMod 564299) ≠ 0 := by decide
theorem hpExp564299 : ¬ 564299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 564299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp564301 : Nat.Prime 564301 := by norm_num
theorem hc1564301 : (K28Cubic.c1 : ZMod 564301) ≠ 0 := by decide
theorem hpExp564301 : ¬ 564301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 564301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp564313 : Nat.Prime 564313 := by norm_num
theorem hc1564313 : (K28Cubic.c1 : ZMod 564313) ≠ 0 := by decide
theorem hpExp564313 : ¬ 564313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 564313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp564367 : Nat.Prime 564367 := by norm_num
theorem hc1564367 : (K28Cubic.c1 : ZMod 564367) ≠ 0 := by decide
theorem hpExp564367 : ¬ 564367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 564367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp564371 : Nat.Prime 564371 := by norm_num
theorem hc1564371 : (K28Cubic.c1 : ZMod 564371) ≠ 0 := by decide
theorem hpExp564371 : ¬ 564371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 564371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp564373 : Nat.Prime 564373 := by norm_num
theorem hc1564373 : (K28Cubic.c1 : ZMod 564373) ≠ 0 := by decide
theorem hpExp564373 : ¬ 564373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 564373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp564391 : Nat.Prime 564391 := by norm_num
theorem hc1564391 : (K28Cubic.c1 : ZMod 564391) ≠ 0 := by decide
theorem hpExp564391 : ¬ 564391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 564391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp564401 : Nat.Prime 564401 := by norm_num
theorem hc1564401 : (K28Cubic.c1 : ZMod 564401) ≠ 0 := by decide
theorem hpExp564401 : ¬ 564401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 564401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp564407 : Nat.Prime 564407 := by norm_num
theorem hc1564407 : (K28Cubic.c1 : ZMod 564407) ≠ 0 := by decide
theorem hpExp564407 : ¬ 564407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 564407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp564419 : Nat.Prime 564419 := by norm_num
theorem hc1564419 : (K28Cubic.c1 : ZMod 564419) ≠ 0 := by decide
theorem hpExp564419 : ¬ 564419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 564419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp564437 : Nat.Prime 564437 := by norm_num
theorem hc1564437 : (K28Cubic.c1 : ZMod 564437) ≠ 0 := by decide
theorem hpExp564437 : ¬ 564437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 564437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp564457 : Nat.Prime 564457 := by norm_num
theorem hc1564457 : (K28Cubic.c1 : ZMod 564457) ≠ 0 := by decide
theorem hpExp564457 : ¬ 564457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 564457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp564463 : Nat.Prime 564463 := by norm_num
theorem hc1564463 : (K28Cubic.c1 : ZMod 564463) ≠ 0 := by decide
theorem hpExp564463 : ¬ 564463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 564463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp564467 : Nat.Prime 564467 := by norm_num
theorem hc1564467 : (K28Cubic.c1 : ZMod 564467) ≠ 0 := by decide
theorem hpExp564467 : ¬ 564467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 564467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp564491 : Nat.Prime 564491 := by norm_num
theorem hc1564491 : (K28Cubic.c1 : ZMod 564491) ≠ 0 := by decide
theorem hpExp564491 : ¬ 564491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 564491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp564523 : Nat.Prime 564523 := by norm_num
theorem hc1564523 : (K28Cubic.c1 : ZMod 564523) ≠ 0 := by decide
theorem hpExp564523 : ¬ 564523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 564523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp564593 : Nat.Prime 564593 := by norm_num
theorem hc1564593 : (K28Cubic.c1 : ZMod 564593) ≠ 0 := by decide
theorem hpExp564593 : ¬ 564593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 564593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp564607 : Nat.Prime 564607 := by norm_num
theorem hc1564607 : (K28Cubic.c1 : ZMod 564607) ≠ 0 := by decide
theorem hpExp564607 : ¬ 564607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 564607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp564643 : Nat.Prime 564643 := by norm_num
theorem hc1564643 : (K28Cubic.c1 : ZMod 564643) ≠ 0 := by decide
theorem hpExp564643 : ¬ 564643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 564643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp564667 : Nat.Prime 564667 := by norm_num
theorem hc1564667 : (K28Cubic.c1 : ZMod 564667) ≠ 0 := by decide
theorem hpExp564667 : ¬ 564667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 564667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp564671 : Nat.Prime 564671 := by norm_num
theorem hc1564671 : (K28Cubic.c1 : ZMod 564671) ≠ 0 := by decide
theorem hpExp564671 : ¬ 564671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 564671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp564679 : Nat.Prime 564679 := by norm_num
theorem hc1564679 : (K28Cubic.c1 : ZMod 564679) ≠ 0 := by decide
theorem hpExp564679 : ¬ 564679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 564679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp564709 : Nat.Prime 564709 := by norm_num
theorem hc1564709 : (K28Cubic.c1 : ZMod 564709) ≠ 0 := by decide
theorem hpExp564709 : ¬ 564709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 564709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp564779 : Nat.Prime 564779 := by norm_num
theorem hc1564779 : (K28Cubic.c1 : ZMod 564779) ≠ 0 := by decide
theorem hpExp564779 : ¬ 564779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 564779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp564797 : Nat.Prime 564797 := by norm_num
theorem hc1564797 : (K28Cubic.c1 : ZMod 564797) ≠ 0 := by decide
theorem hpExp564797 : ¬ 564797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 564797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp564871 : Nat.Prime 564871 := by norm_num
theorem hc1564871 : (K28Cubic.c1 : ZMod 564871) ≠ 0 := by decide
theorem hpExp564871 : ¬ 564871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 564871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp564899 : Nat.Prime 564899 := by norm_num
theorem hc1564899 : (K28Cubic.c1 : ZMod 564899) ≠ 0 := by decide
theorem hpExp564899 : ¬ 564899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 564899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp564917 : Nat.Prime 564917 := by norm_num
theorem hc1564917 : (K28Cubic.c1 : ZMod 564917) ≠ 0 := by decide
theorem hpExp564917 : ¬ 564917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 564917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp564919 : Nat.Prime 564919 := by norm_num
theorem hc1564919 : (K28Cubic.c1 : ZMod 564919) ≠ 0 := by decide
theorem hpExp564919 : ¬ 564919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 564919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp564923 : Nat.Prime 564923 := by norm_num
theorem hc1564923 : (K28Cubic.c1 : ZMod 564923) ≠ 0 := by decide
theorem hpExp564923 : ¬ 564923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 564923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp564937 : Nat.Prime 564937 := by norm_num
theorem hc1564937 : (K28Cubic.c1 : ZMod 564937) ≠ 0 := by decide
theorem hpExp564937 : ¬ 564937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 564937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp564959 : Nat.Prime 564959 := by norm_num
theorem hc1564959 : (K28Cubic.c1 : ZMod 564959) ≠ 0 := by decide
theorem hpExp564959 : ¬ 564959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 564959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp564973 : Nat.Prime 564973 := by norm_num
theorem hc1564973 : (K28Cubic.c1 : ZMod 564973) ≠ 0 := by decide
theorem hpExp564973 : ¬ 564973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 564973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp564979 : Nat.Prime 564979 := by norm_num
theorem hc1564979 : (K28Cubic.c1 : ZMod 564979) ≠ 0 := by decide
theorem hpExp564979 : ¬ 564979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 564979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp564989 : Nat.Prime 564989 := by norm_num
theorem hc1564989 : (K28Cubic.c1 : ZMod 564989) ≠ 0 := by decide
theorem hpExp564989 : ¬ 564989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 564989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp564997 : Nat.Prime 564997 := by norm_num
theorem hc1564997 : (K28Cubic.c1 : ZMod 564997) ≠ 0 := by decide
theorem hpExp564997 : ¬ 564997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 564997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp565013 : Nat.Prime 565013 := by norm_num
theorem hc1565013 : (K28Cubic.c1 : ZMod 565013) ≠ 0 := by decide
theorem hpExp565013 : ¬ 565013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 565013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp565039 : Nat.Prime 565039 := by norm_num
theorem hc1565039 : (K28Cubic.c1 : ZMod 565039) ≠ 0 := by decide
theorem hpExp565039 : ¬ 565039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 565039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp565057 : Nat.Prime 565057 := by norm_num
theorem hc1565057 : (K28Cubic.c1 : ZMod 565057) ≠ 0 := by decide
theorem hpExp565057 : ¬ 565057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 565057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp565109 : Nat.Prime 565109 := by norm_num
theorem hc1565109 : (K28Cubic.c1 : ZMod 565109) ≠ 0 := by decide
theorem hpExp565109 : ¬ 565109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 565109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp565127 : Nat.Prime 565127 := by norm_num
theorem hc1565127 : (K28Cubic.c1 : ZMod 565127) ≠ 0 := by decide
theorem hpExp565127 : ¬ 565127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 565127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp565163 : Nat.Prime 565163 := by norm_num
theorem hc1565163 : (K28Cubic.c1 : ZMod 565163) ≠ 0 := by decide
theorem hpExp565163 : ¬ 565163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 565163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp565171 : Nat.Prime 565171 := by norm_num
theorem hc1565171 : (K28Cubic.c1 : ZMod 565171) ≠ 0 := by decide
theorem hpExp565171 : ¬ 565171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 565171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block46080

/-- Raw-root certificates 46080 through 46335; original columns are stored explicitly. -/
def cert46080 : Fin 256 → RootCert := ![
  { original := ⟨46097, by norm_num⟩, p := 561767, hp := Block46080.hp561767, r := 250351, t := 533998, hrt := by decide, hc1 := Block46080.hc1561767, hpExp := Block46080.hpExp561767, ht := by decide },
  { original := ⟨46098, by norm_num⟩, p := 561787, hp := Block46080.hp561787, r := 279917, t := 373223, hrt := by decide, hc1 := Block46080.hc1561787, hpExp := Block46080.hpExp561787, ht := by decide },
  { original := ⟨46099, by norm_num⟩, p := 561787, hp := Block46080.hp561787, r := 411570, t := 97079, hrt := by decide, hc1 := Block46080.hc1561787, hpExp := Block46080.hpExp561787, ht := by decide },
  { original := ⟨46100, by norm_num⟩, p := 561787, hp := Block46080.hp561787, r := 541985, t := 91485, hrt := by decide, hc1 := Block46080.hc1561787, hpExp := Block46080.hpExp561787, ht := by decide },
  { original := ⟨46101, by norm_num⟩, p := 561797, hp := Block46080.hp561797, r := 65405, t := 101519, hrt := by decide, hc1 := Block46080.hc1561797, hpExp := Block46080.hpExp561797, ht := by decide },
  { original := ⟨46102, by norm_num⟩, p := 561797, hp := Block46080.hp561797, r := 68479, t := 328480, hrt := by decide, hc1 := Block46080.hc1561797, hpExp := Block46080.hpExp561797, ht := by decide },
  { original := ⟨46103, by norm_num⟩, p := 561797, hp := Block46080.hp561797, r := 493124, t := 131798, hrt := by decide, hc1 := Block46080.hc1561797, hpExp := Block46080.hpExp561797, ht := by decide },
  { original := ⟨46104, by norm_num⟩, p := 561829, hp := Block46080.hp561829, r := 128257, t := 365946, hrt := by decide, hc1 := Block46080.hc1561829, hpExp := Block46080.hpExp561829, ht := by decide },
  { original := ⟨46105, by norm_num⟩, p := 561839, hp := Block46080.hp561839, r := 451384, t := 310381, hrt := by decide, hc1 := Block46080.hc1561839, hpExp := Block46080.hpExp561839, ht := by decide },
  { original := ⟨46106, by norm_num⟩, p := 561907, hp := Block46080.hp561907, r := 484896, t := 286138, hrt := by decide, hc1 := Block46080.hc1561907, hpExp := Block46080.hpExp561907, ht := by decide },
  { original := ⟨46107, by norm_num⟩, p := 561923, hp := Block46080.hp561923, r := 242659, t := 296311, hrt := by decide, hc1 := Block46080.hc1561923, hpExp := Block46080.hpExp561923, ht := by decide },
  { original := ⟨46108, by norm_num⟩, p := 561943, hp := Block46080.hp561943, r := 27557, t := 9735, hrt := by decide, hc1 := Block46080.hc1561943, hpExp := Block46080.hpExp561943, ht := by decide },
  { original := ⟨46109, by norm_num⟩, p := 561947, hp := Block46080.hp561947, r := 49333, t := 269534, hrt := by decide, hc1 := Block46080.hc1561947, hpExp := Block46080.hpExp561947, ht := by decide },
  { original := ⟨46110, by norm_num⟩, p := 561973, hp := Block46080.hp561973, r := 147389, t := 365121, hrt := by decide, hc1 := Block46080.hc1561973, hpExp := Block46080.hpExp561973, ht := by decide },
  { original := ⟨46111, by norm_num⟩, p := 561973, hp := Block46080.hp561973, r := 225971, t := 201197, hrt := by decide, hc1 := Block46080.hc1561973, hpExp := Block46080.hpExp561973, ht := by decide },
  { original := ⟨46112, by norm_num⟩, p := 561973, hp := Block46080.hp561973, r := 421592, t := 557628, hrt := by decide, hc1 := Block46080.hc1561973, hpExp := Block46080.hpExp561973, ht := by decide },
  { original := ⟨46113, by norm_num⟩, p := 561983, hp := Block46080.hp561983, r := 84354, t := 29750, hrt := by decide, hc1 := Block46080.hc1561983, hpExp := Block46080.hpExp561983, ht := by decide },
  { original := ⟨46114, by norm_num⟩, p := 561983, hp := Block46080.hp561983, r := 454778, t := 180335, hrt := by decide, hc1 := Block46080.hc1561983, hpExp := Block46080.hpExp561983, ht := by decide },
  { original := ⟨46115, by norm_num⟩, p := 561983, hp := Block46080.hp561983, r := 489596, t := 351898, hrt := by decide, hc1 := Block46080.hc1561983, hpExp := Block46080.hpExp561983, ht := by decide },
  { original := ⟨46116, by norm_num⟩, p := 561997, hp := Block46080.hp561997, r := 298441, t := 554947, hrt := by decide, hc1 := Block46080.hc1561997, hpExp := Block46080.hpExp561997, ht := by decide },
  { original := ⟨46117, by norm_num⟩, p := 562019, hp := Block46080.hp562019, r := 38497, t := 134014, hrt := by decide, hc1 := Block46080.hc1562019, hpExp := Block46080.hpExp562019, ht := by decide },
  { original := ⟨46118, by norm_num⟩, p := 562019, hp := Block46080.hp562019, r := 210416, t := 168380, hrt := by decide, hc1 := Block46080.hc1562019, hpExp := Block46080.hpExp562019, ht := by decide },
  { original := ⟨46119, by norm_num⟩, p := 562019, hp := Block46080.hp562019, r := 220039, t := 259625, hrt := by decide, hc1 := Block46080.hc1562019, hpExp := Block46080.hpExp562019, ht := by decide },
  { original := ⟨46120, by norm_num⟩, p := 562043, hp := Block46080.hp562043, r := 256135, t := 273620, hrt := by decide, hc1 := Block46080.hc1562043, hpExp := Block46080.hpExp562043, ht := by decide },
  { original := ⟨46121, by norm_num⟩, p := 562091, hp := Block46080.hp562091, r := 276628, t := 260793, hrt := by decide, hc1 := Block46080.hc1562091, hpExp := Block46080.hpExp562091, ht := by decide },
  { original := ⟨46122, by norm_num⟩, p := 562091, hp := Block46080.hp562091, r := 370674, t := 409196, hrt := by decide, hc1 := Block46080.hc1562091, hpExp := Block46080.hpExp562091, ht := by decide },
  { original := ⟨46123, by norm_num⟩, p := 562091, hp := Block46080.hp562091, r := 444243, t := 454193, hrt := by decide, hc1 := Block46080.hc1562091, hpExp := Block46080.hpExp562091, ht := by decide },
  { original := ⟨46124, by norm_num⟩, p := 562147, hp := Block46080.hp562147, r := 92806, t := 10384, hrt := by decide, hc1 := Block46080.hc1562147, hpExp := Block46080.hpExp562147, ht := by decide },
  { original := ⟨46125, by norm_num⟩, p := 562147, hp := Block46080.hp562147, r := 169549, t := 111486, hrt := by decide, hc1 := Block46080.hc1562147, hpExp := Block46080.hpExp562147, ht := by decide },
  { original := ⟨46126, by norm_num⟩, p := 562147, hp := Block46080.hp562147, r := 405150, t := 440277, hrt := by decide, hc1 := Block46080.hc1562147, hpExp := Block46080.hpExp562147, ht := by decide },
  { original := ⟨46127, by norm_num⟩, p := 562181, hp := Block46080.hp562181, r := 247180, t := 90084, hrt := by decide, hc1 := Block46080.hc1562181, hpExp := Block46080.hpExp562181, ht := by decide },
  { original := ⟨46128, by norm_num⟩, p := 562181, hp := Block46080.hp562181, r := 379123, t := 24415, hrt := by decide, hc1 := Block46080.hc1562181, hpExp := Block46080.hpExp562181, ht := by decide },
  { original := ⟨46129, by norm_num⟩, p := 562181, hp := Block46080.hp562181, r := 505206, t := 447682, hrt := by decide, hc1 := Block46080.hc1562181, hpExp := Block46080.hpExp562181, ht := by decide },
  { original := ⟨46130, by norm_num⟩, p := 562193, hp := Block46080.hp562193, r := 441818, t := 456861, hrt := by decide, hc1 := Block46080.hc1562193, hpExp := Block46080.hpExp562193, ht := by decide },
  { original := ⟨46131, by norm_num⟩, p := 562201, hp := Block46080.hp562201, r := 8256, t := 472634, hrt := by decide, hc1 := Block46080.hc1562201, hpExp := Block46080.hpExp562201, ht := by decide },
  { original := ⟨46132, by norm_num⟩, p := 562201, hp := Block46080.hp562201, r := 339900, t := 192889, hrt := by decide, hc1 := Block46080.hc1562201, hpExp := Block46080.hpExp562201, ht := by decide },
  { original := ⟨46133, by norm_num⟩, p := 562201, hp := Block46080.hp562201, r := 422964, t := 458879, hrt := by decide, hc1 := Block46080.hc1562201, hpExp := Block46080.hpExp562201, ht := by decide },
  { original := ⟨46134, by norm_num⟩, p := 562231, hp := Block46080.hp562231, r := 455533, t := 433979, hrt := by decide, hc1 := Block46080.hc1562231, hpExp := Block46080.hpExp562231, ht := by decide },
  { original := ⟨46135, by norm_num⟩, p := 562259, hp := Block46080.hp562259, r := 131505, t := 525214, hrt := by decide, hc1 := Block46080.hc1562259, hpExp := Block46080.hpExp562259, ht := by decide },
  { original := ⟨46136, by norm_num⟩, p := 562259, hp := Block46080.hp562259, r := 210538, t := 543157, hrt := by decide, hc1 := Block46080.hc1562259, hpExp := Block46080.hpExp562259, ht := by decide },
  { original := ⟨46137, by norm_num⟩, p := 562259, hp := Block46080.hp562259, r := 379070, t := 56147, hrt := by decide, hc1 := Block46080.hc1562259, hpExp := Block46080.hpExp562259, ht := by decide },
  { original := ⟨46138, by norm_num⟩, p := 562283, hp := Block46080.hp562283, r := 247537, t := 521466, hrt := by decide, hc1 := Block46080.hc1562283, hpExp := Block46080.hpExp562283, ht := by decide },
  { original := ⟨46139, by norm_num⟩, p := 562297, hp := Block46080.hp562297, r := 298399, t := 71131, hrt := by decide, hc1 := Block46080.hc1562297, hpExp := Block46080.hpExp562297, ht := by decide },
  { original := ⟨46140, by norm_num⟩, p := 562301, hp := Block46080.hp562301, r := 394132, t := 50020, hrt := by decide, hc1 := Block46080.hc1562301, hpExp := Block46080.hpExp562301, ht := by decide },
  { original := ⟨46141, by norm_num⟩, p := 562313, hp := Block46080.hp562313, r := 140855, t := 11332, hrt := by decide, hc1 := Block46080.hc1562313, hpExp := Block46080.hpExp562313, ht := by decide },
  { original := ⟨46142, by norm_num⟩, p := 562333, hp := Block46080.hp562333, r := 463043, t := 196268, hrt := by decide, hc1 := Block46080.hc1562333, hpExp := Block46080.hpExp562333, ht := by decide },
  { original := ⟨46143, by norm_num⟩, p := 562337, hp := Block46080.hp562337, r := 94663, t := 352570, hrt := by decide, hc1 := Block46080.hc1562337, hpExp := Block46080.hpExp562337, ht := by decide },
  { original := ⟨46144, by norm_num⟩, p := 562349, hp := Block46080.hp562349, r := 380282, t := 98991, hrt := by decide, hc1 := Block46080.hc1562349, hpExp := Block46080.hpExp562349, ht := by decide },
  { original := ⟨46145, by norm_num⟩, p := 562351, hp := Block46080.hp562351, r := 73593, t := 426385, hrt := by decide, hc1 := Block46080.hc1562351, hpExp := Block46080.hpExp562351, ht := by decide },
  { original := ⟨46146, by norm_num⟩, p := 562351, hp := Block46080.hp562351, r := 211839, t := 285133, hrt := by decide, hc1 := Block46080.hc1562351, hpExp := Block46080.hpExp562351, ht := by decide },
  { original := ⟨46147, by norm_num⟩, p := 562351, hp := Block46080.hp562351, r := 337543, t := 413184, hrt := by decide, hc1 := Block46080.hc1562351, hpExp := Block46080.hpExp562351, ht := by decide },
  { original := ⟨46148, by norm_num⟩, p := 562361, hp := Block46080.hp562361, r := 187032, t := 310311, hrt := by decide, hc1 := Block46080.hc1562361, hpExp := Block46080.hpExp562361, ht := by decide },
  { original := ⟨46149, by norm_num⟩, p := 562399, hp := Block46080.hp562399, r := 528463, t := 51859, hrt := by decide, hc1 := Block46080.hc1562399, hpExp := Block46080.hpExp562399, ht := by decide },
  { original := ⟨46150, by norm_num⟩, p := 562403, hp := Block46080.hp562403, r := 89532, t := 500317, hrt := by decide, hc1 := Block46080.hc1562403, hpExp := Block46080.hpExp562403, ht := by decide },
  { original := ⟨46151, by norm_num⟩, p := 562409, hp := Block46080.hp562409, r := 339197, t := 198116, hrt := by decide, hc1 := Block46080.hc1562409, hpExp := Block46080.hpExp562409, ht := by decide },
  { original := ⟨46152, by norm_num⟩, p := 562417, hp := Block46080.hp562417, r := 190286, t := 39019, hrt := by decide, hc1 := Block46080.hc1562417, hpExp := Block46080.hpExp562417, ht := by decide },
  { original := ⟨46153, by norm_num⟩, p := 562421, hp := Block46080.hp562421, r := 26927, t := 38314, hrt := by decide, hc1 := Block46080.hc1562421, hpExp := Block46080.hpExp562421, ht := by decide },
  { original := ⟨46154, by norm_num⟩, p := 562439, hp := Block46080.hp562439, r := 424805, t := 247402, hrt := by decide, hc1 := Block46080.hc1562439, hpExp := Block46080.hpExp562439, ht := by decide },
  { original := ⟨46155, by norm_num⟩, p := 562459, hp := Block46080.hp562459, r := 290117, t := 435305, hrt := by decide, hc1 := Block46080.hc1562459, hpExp := Block46080.hpExp562459, ht := by decide },
  { original := ⟨46156, by norm_num⟩, p := 562477, hp := Block46080.hp562477, r := 79885, t := 355486, hrt := by decide, hc1 := Block46080.hc1562477, hpExp := Block46080.hpExp562477, ht := by decide },
  { original := ⟨46157, by norm_num⟩, p := 562477, hp := Block46080.hp562477, r := 109192, t := 270999, hrt := by decide, hc1 := Block46080.hc1562477, hpExp := Block46080.hpExp562477, ht := by decide },
  { original := ⟨46158, by norm_num⟩, p := 562477, hp := Block46080.hp562477, r := 298593, t := 498469, hrt := by decide, hc1 := Block46080.hc1562477, hpExp := Block46080.hpExp562477, ht := by decide },
  { original := ⟨46159, by norm_num⟩, p := 562501, hp := Block46080.hp562501, r := 73262, t := 481582, hrt := by decide, hc1 := Block46080.hc1562501, hpExp := Block46080.hpExp562501, ht := by decide },
  { original := ⟨46160, by norm_num⟩, p := 562517, hp := Block46080.hp562517, r := 64723, t := 44481, hrt := by decide, hc1 := Block46080.hc1562517, hpExp := Block46080.hpExp562517, ht := by decide },
  { original := ⟨46161, by norm_num⟩, p := 562517, hp := Block46080.hp562517, r := 111689, t := 173930, hrt := by decide, hc1 := Block46080.hc1562517, hpExp := Block46080.hpExp562517, ht := by decide },
  { original := ⟨46162, by norm_num⟩, p := 562517, hp := Block46080.hp562517, r := 547759, t := 344106, hrt := by decide, hc1 := Block46080.hc1562517, hpExp := Block46080.hpExp562517, ht := by decide },
  { original := ⟨46163, by norm_num⟩, p := 562519, hp := Block46080.hp562519, r := 498676, t := 8940, hrt := by decide, hc1 := Block46080.hc1562519, hpExp := Block46080.hpExp562519, ht := by decide },
  { original := ⟨46164, by norm_num⟩, p := 562577, hp := Block46080.hp562577, r := 382530, t := 121700, hrt := by decide, hc1 := Block46080.hc1562577, hpExp := Block46080.hpExp562577, ht := by decide },
  { original := ⟨46165, by norm_num⟩, p := 562589, hp := Block46080.hp562589, r := 118274, t := 434031, hrt := by decide, hc1 := Block46080.hc1562589, hpExp := Block46080.hpExp562589, ht := by decide },
  { original := ⟨46166, by norm_num⟩, p := 562591, hp := Block46080.hp562591, r := 42980, t := 214689, hrt := by decide, hc1 := Block46080.hc1562591, hpExp := Block46080.hpExp562591, ht := by decide },
  { original := ⟨46167, by norm_num⟩, p := 562607, hp := Block46080.hp562607, r := 525897, t := 559218, hrt := by decide, hc1 := Block46080.hc1562607, hpExp := Block46080.hpExp562607, ht := by decide },
  { original := ⟨46168, by norm_num⟩, p := 562613, hp := Block46080.hp562613, r := 390486, t := 27273, hrt := by decide, hc1 := Block46080.hc1562613, hpExp := Block46080.hpExp562613, ht := by decide },
  { original := ⟨46169, by norm_num⟩, p := 562621, hp := Block46080.hp562621, r := 348293, t := 496912, hrt := by decide, hc1 := Block46080.hc1562621, hpExp := Block46080.hpExp562621, ht := by decide },
  { original := ⟨46170, by norm_num⟩, p := 562631, hp := Block46080.hp562631, r := 534341, t := 126725, hrt := by decide, hc1 := Block46080.hc1562631, hpExp := Block46080.hpExp562631, ht := by decide },
  { original := ⟨46171, by norm_num⟩, p := 562633, hp := Block46080.hp562633, r := 209718, t := 324191, hrt := by decide, hc1 := Block46080.hc1562633, hpExp := Block46080.hpExp562633, ht := by decide },
  { original := ⟨46172, by norm_num⟩, p := 562663, hp := Block46080.hp562663, r := 18185, t := 383356, hrt := by decide, hc1 := Block46080.hc1562663, hpExp := Block46080.hpExp562663, ht := by decide },
  { original := ⟨46173, by norm_num⟩, p := 562669, hp := Block46080.hp562669, r := 48422, t := 207343, hrt := by decide, hc1 := Block46080.hc1562669, hpExp := Block46080.hpExp562669, ht := by decide },
  { original := ⟨46174, by norm_num⟩, p := 562669, hp := Block46080.hp562669, r := 138593, t := 103628, hrt := by decide, hc1 := Block46080.hc1562669, hpExp := Block46080.hpExp562669, ht := by decide },
  { original := ⟨46175, by norm_num⟩, p := 562669, hp := Block46080.hp562669, r := 204839, t := 251698, hrt := by decide, hc1 := Block46080.hc1562669, hpExp := Block46080.hpExp562669, ht := by decide },
  { original := ⟨46176, by norm_num⟩, p := 562673, hp := Block46080.hp562673, r := 356922, t := 475059, hrt := by decide, hc1 := Block46080.hc1562673, hpExp := Block46080.hpExp562673, ht := by decide },
  { original := ⟨46177, by norm_num⟩, p := 562691, hp := Block46080.hp562691, r := 185408, t := 269786, hrt := by decide, hc1 := Block46080.hc1562691, hpExp := Block46080.hpExp562691, ht := by decide },
  { original := ⟨46178, by norm_num⟩, p := 562693, hp := Block46080.hp562693, r := 76185, t := 145791, hrt := by decide, hc1 := Block46080.hc1562693, hpExp := Block46080.hpExp562693, ht := by decide },
  { original := ⟨46179, by norm_num⟩, p := 562703, hp := Block46080.hp562703, r := 113931, t := 57495, hrt := by decide, hc1 := Block46080.hc1562703, hpExp := Block46080.hpExp562703, ht := by decide },
  { original := ⟨46180, by norm_num⟩, p := 562711, hp := Block46080.hp562711, r := 166796, t := 113220, hrt := by decide, hc1 := Block46080.hc1562711, hpExp := Block46080.hpExp562711, ht := by decide },
  { original := ⟨46181, by norm_num⟩, p := 562721, hp := Block46080.hp562721, r := 60284, t := 221446, hrt := by decide, hc1 := Block46080.hc1562721, hpExp := Block46080.hpExp562721, ht := by decide },
  { original := ⟨46182, by norm_num⟩, p := 562739, hp := Block46080.hp562739, r := 118722, t := 504673, hrt := by decide, hc1 := Block46080.hc1562739, hpExp := Block46080.hpExp562739, ht := by decide },
  { original := ⟨46183, by norm_num⟩, p := 562753, hp := Block46080.hp562753, r := 544907, t := 210287, hrt := by decide, hc1 := Block46080.hc1562753, hpExp := Block46080.hpExp562753, ht := by decide },
  { original := ⟨46184, by norm_num⟩, p := 562759, hp := Block46080.hp562759, r := 322552, t := 18253, hrt := by decide, hc1 := Block46080.hc1562759, hpExp := Block46080.hpExp562759, ht := by decide },
  { original := ⟨46185, by norm_num⟩, p := 562763, hp := Block46080.hp562763, r := 505636, t := 377605, hrt := by decide, hc1 := Block46080.hc1562763, hpExp := Block46080.hpExp562763, ht := by decide },
  { original := ⟨46186, by norm_num⟩, p := 562789, hp := Block46080.hp562789, r := 244185, t := 250172, hrt := by decide, hc1 := Block46080.hc1562789, hpExp := Block46080.hpExp562789, ht := by decide },
  { original := ⟨46187, by norm_num⟩, p := 562789, hp := Block46080.hp562789, r := 423826, t := 423970, hrt := by decide, hc1 := Block46080.hc1562789, hpExp := Block46080.hpExp562789, ht := by decide },
  { original := ⟨46188, by norm_num⟩, p := 562789, hp := Block46080.hp562789, r := 507109, t := 451436, hrt := by decide, hc1 := Block46080.hc1562789, hpExp := Block46080.hpExp562789, ht := by decide },
  { original := ⟨46189, by norm_num⟩, p := 562831, hp := Block46080.hp562831, r := 426879, t := 505111, hrt := by decide, hc1 := Block46080.hc1562831, hpExp := Block46080.hpExp562831, ht := by decide },
  { original := ⟨46190, by norm_num⟩, p := 562901, hp := Block46080.hp562901, r := 35368, t := 503234, hrt := by decide, hc1 := Block46080.hc1562901, hpExp := Block46080.hpExp562901, ht := by decide },
  { original := ⟨46191, by norm_num⟩, p := 562901, hp := Block46080.hp562901, r := 37420, t := 216014, hrt := by decide, hc1 := Block46080.hc1562901, hpExp := Block46080.hpExp562901, ht := by decide },
  { original := ⟨46192, by norm_num⟩, p := 562901, hp := Block46080.hp562901, r := 349082, t := 406554, hrt := by decide, hc1 := Block46080.hc1562901, hpExp := Block46080.hpExp562901, ht := by decide },
  { original := ⟨46193, by norm_num⟩, p := 562909, hp := Block46080.hp562909, r := 275891, t := 278823, hrt := by decide, hc1 := Block46080.hc1562909, hpExp := Block46080.hpExp562909, ht := by decide },
  { original := ⟨46194, by norm_num⟩, p := 562949, hp := Block46080.hp562949, r := 199664, t := 108263, hrt := by decide, hc1 := Block46080.hc1562949, hpExp := Block46080.hpExp562949, ht := by decide },
  { original := ⟨46195, by norm_num⟩, p := 562949, hp := Block46080.hp562949, r := 215355, t := 278972, hrt := by decide, hc1 := Block46080.hc1562949, hpExp := Block46080.hpExp562949, ht := by decide },
  { original := ⟨46196, by norm_num⟩, p := 562949, hp := Block46080.hp562949, r := 278585, t := 175714, hrt := by decide, hc1 := Block46080.hc1562949, hpExp := Block46080.hpExp562949, ht := by decide },
  { original := ⟨46197, by norm_num⟩, p := 562963, hp := Block46080.hp562963, r := 60562, t := 81858, hrt := by decide, hc1 := Block46080.hc1562963, hpExp := Block46080.hpExp562963, ht := by decide },
  { original := ⟨46198, by norm_num⟩, p := 562973, hp := Block46080.hp562973, r := 299900, t := 221162, hrt := by decide, hc1 := Block46080.hc1562973, hpExp := Block46080.hpExp562973, ht := by decide },
  { original := ⟨46199, by norm_num⟩, p := 562979, hp := Block46080.hp562979, r := 208037, t := 102819, hrt := by decide, hc1 := Block46080.hc1562979, hpExp := Block46080.hpExp562979, ht := by decide },
  { original := ⟨46200, by norm_num⟩, p := 562979, hp := Block46080.hp562979, r := 256611, t := 466177, hrt := by decide, hc1 := Block46080.hc1562979, hpExp := Block46080.hpExp562979, ht := by decide },
  { original := ⟨46201, by norm_num⟩, p := 562979, hp := Block46080.hp562979, r := 348283, t := 556962, hrt := by decide, hc1 := Block46080.hc1562979, hpExp := Block46080.hpExp562979, ht := by decide },
  { original := ⟨46202, by norm_num⟩, p := 562987, hp := Block46080.hp562987, r := 290204, t := 531213, hrt := by decide, hc1 := Block46080.hc1562987, hpExp := Block46080.hpExp562987, ht := by decide },
  { original := ⟨46203, by norm_num⟩, p := 563009, hp := Block46080.hp563009, r := 189722, t := 305782, hrt := by decide, hc1 := Block46080.hc1563009, hpExp := Block46080.hpExp563009, ht := by decide },
  { original := ⟨46204, by norm_num⟩, p := 563009, hp := Block46080.hp563009, r := 346065, t := 457092, hrt := by decide, hc1 := Block46080.hc1563009, hpExp := Block46080.hpExp563009, ht := by decide },
  { original := ⟨46205, by norm_num⟩, p := 563009, hp := Block46080.hp563009, r := 436622, t := 363144, hrt := by decide, hc1 := Block46080.hc1563009, hpExp := Block46080.hpExp563009, ht := by decide },
  { original := ⟨46206, by norm_num⟩, p := 563011, hp := Block46080.hp563011, r := 136399, t := 44486, hrt := by decide, hc1 := Block46080.hc1563011, hpExp := Block46080.hpExp563011, ht := by decide },
  { original := ⟨46207, by norm_num⟩, p := 563021, hp := Block46080.hp563021, r := 208946, t := 474088, hrt := by decide, hc1 := Block46080.hc1563021, hpExp := Block46080.hpExp563021, ht := by decide },
  { original := ⟨46208, by norm_num⟩, p := 563039, hp := Block46080.hp563039, r := 45924, t := 461849, hrt := by decide, hc1 := Block46080.hc1563039, hpExp := Block46080.hpExp563039, ht := by decide },
  { original := ⟨46209, by norm_num⟩, p := 563047, hp := Block46080.hp563047, r := 547199, t := 471223, hrt := by decide, hc1 := Block46080.hc1563047, hpExp := Block46080.hpExp563047, ht := by decide },
  { original := ⟨46210, by norm_num⟩, p := 563051, hp := Block46080.hp563051, r := 287229, t := 534337, hrt := by decide, hc1 := Block46080.hc1563051, hpExp := Block46080.hpExp563051, ht := by decide },
  { original := ⟨46211, by norm_num⟩, p := 563077, hp := Block46080.hp563077, r := 30497, t := 80914, hrt := by decide, hc1 := Block46080.hc1563077, hpExp := Block46080.hpExp563077, ht := by decide },
  { original := ⟨46212, by norm_num⟩, p := 563113, hp := Block46080.hp563113, r := 266364, t := 9082, hrt := by decide, hc1 := Block46080.hc1563113, hpExp := Block46080.hpExp563113, ht := by decide },
  { original := ⟨46213, by norm_num⟩, p := 563113, hp := Block46080.hp563113, r := 312278, t := 508943, hrt := by decide, hc1 := Block46080.hc1563113, hpExp := Block46080.hpExp563113, ht := by decide },
  { original := ⟨46214, by norm_num⟩, p := 563113, hp := Block46080.hp563113, r := 387122, t := 45088, hrt := by decide, hc1 := Block46080.hc1563113, hpExp := Block46080.hpExp563113, ht := by decide },
  { original := ⟨46215, by norm_num⟩, p := 563131, hp := Block46080.hp563131, r := 221140, t := 488766, hrt := by decide, hc1 := Block46080.hc1563131, hpExp := Block46080.hpExp563131, ht := by decide },
  { original := ⟨46216, by norm_num⟩, p := 563131, hp := Block46080.hp563131, r := 264391, t := 301580, hrt := by decide, hc1 := Block46080.hc1563131, hpExp := Block46080.hpExp563131, ht := by decide },
  { original := ⟨46217, by norm_num⟩, p := 563131, hp := Block46080.hp563131, r := 346186, t := 335916, hrt := by decide, hc1 := Block46080.hc1563131, hpExp := Block46080.hpExp563131, ht := by decide },
  { original := ⟨46218, by norm_num⟩, p := 563183, hp := Block46080.hp563183, r := 512400, t := 493465, hrt := by decide, hc1 := Block46080.hc1563183, hpExp := Block46080.hpExp563183, ht := by decide },
  { original := ⟨46219, by norm_num⟩, p := 563197, hp := Block46080.hp563197, r := 92269, t := 340419, hrt := by decide, hc1 := Block46080.hc1563197, hpExp := Block46080.hpExp563197, ht := by decide },
  { original := ⟨46220, by norm_num⟩, p := 563219, hp := Block46080.hp563219, r := 321603, t := 440297, hrt := by decide, hc1 := Block46080.hc1563219, hpExp := Block46080.hpExp563219, ht := by decide },
  { original := ⟨46221, by norm_num⟩, p := 563249, hp := Block46080.hp563249, r := 510199, t := 242321, hrt := by decide, hc1 := Block46080.hc1563249, hpExp := Block46080.hpExp563249, ht := by decide },
  { original := ⟨46222, by norm_num⟩, p := 563263, hp := Block46080.hp563263, r := 305220, t := 478895, hrt := by decide, hc1 := Block46080.hc1563263, hpExp := Block46080.hpExp563263, ht := by decide },
  { original := ⟨46223, by norm_num⟩, p := 563287, hp := Block46080.hp563287, r := 452993, t := 295312, hrt := by decide, hc1 := Block46080.hc1563287, hpExp := Block46080.hpExp563287, ht := by decide },
  { original := ⟨46224, by norm_num⟩, p := 563327, hp := Block46080.hp563327, r := 550879, t := 52205, hrt := by decide, hc1 := Block46080.hc1563327, hpExp := Block46080.hpExp563327, ht := by decide },
  { original := ⟨46225, by norm_num⟩, p := 563401, hp := Block46080.hp563401, r := 226218, t := 498400, hrt := by decide, hc1 := Block46080.hc1563401, hpExp := Block46080.hpExp563401, ht := by decide },
  { original := ⟨46226, by norm_num⟩, p := 563411, hp := Block46080.hp563411, r := 468965, t := 182737, hrt := by decide, hc1 := Block46080.hc1563411, hpExp := Block46080.hpExp563411, ht := by decide },
  { original := ⟨46227, by norm_num⟩, p := 563411, hp := Block46080.hp563411, r := 477451, t := 545094, hrt := by decide, hc1 := Block46080.hc1563411, hpExp := Block46080.hpExp563411, ht := by decide },
  { original := ⟨46228, by norm_num⟩, p := 563411, hp := Block46080.hp563411, r := 505610, t := 398991, hrt := by decide, hc1 := Block46080.hc1563411, hpExp := Block46080.hpExp563411, ht := by decide },
  { original := ⟨46229, by norm_num⟩, p := 563419, hp := Block46080.hp563419, r := 96236, t := 340051, hrt := by decide, hc1 := Block46080.hc1563419, hpExp := Block46080.hpExp563419, ht := by decide },
  { original := ⟨46230, by norm_num⟩, p := 563447, hp := Block46080.hp563447, r := 69758, t := 321268, hrt := by decide, hc1 := Block46080.hc1563447, hpExp := Block46080.hpExp563447, ht := by decide },
  { original := ⟨46231, by norm_num⟩, p := 563467, hp := Block46080.hp563467, r := 204324, t := 488757, hrt := by decide, hc1 := Block46080.hc1563467, hpExp := Block46080.hpExp563467, ht := by decide },
  { original := ⟨46232, by norm_num⟩, p := 563503, hp := Block46080.hp563503, r := 25164, t := 311141, hrt := by decide, hc1 := Block46080.hc1563503, hpExp := Block46080.hpExp563503, ht := by decide },
  { original := ⟨46233, by norm_num⟩, p := 563543, hp := Block46080.hp563543, r := 51107, t := 60582, hrt := by decide, hc1 := Block46080.hc1563543, hpExp := Block46080.hpExp563543, ht := by decide },
  { original := ⟨46234, by norm_num⟩, p := 563543, hp := Block46080.hp563543, r := 146009, t := 198577, hrt := by decide, hc1 := Block46080.hc1563543, hpExp := Block46080.hpExp563543, ht := by decide },
  { original := ⟨46235, by norm_num⟩, p := 563543, hp := Block46080.hp563543, r := 330740, t := 304384, hrt := by decide, hc1 := Block46080.hc1563543, hpExp := Block46080.hpExp563543, ht := by decide },
  { original := ⟨46236, by norm_num⟩, p := 563551, hp := Block46080.hp563551, r := 177212, t := 199382, hrt := by decide, hc1 := Block46080.hc1563551, hpExp := Block46080.hpExp563551, ht := by decide },
  { original := ⟨46237, by norm_num⟩, p := 563551, hp := Block46080.hp563551, r := 238430, t := 23262, hrt := by decide, hc1 := Block46080.hc1563551, hpExp := Block46080.hpExp563551, ht := by decide },
  { original := ⟨46238, by norm_num⟩, p := 563551, hp := Block46080.hp563551, r := 349414, t := 340907, hrt := by decide, hc1 := Block46080.hc1563551, hpExp := Block46080.hpExp563551, ht := by decide },
  { original := ⟨46239, by norm_num⟩, p := 563561, hp := Block46080.hp563561, r := 55300, t := 246853, hrt := by decide, hc1 := Block46080.hc1563561, hpExp := Block46080.hpExp563561, ht := by decide },
  { original := ⟨46240, by norm_num⟩, p := 563587, hp := Block46080.hp563587, r := 146437, t := 32827, hrt := by decide, hc1 := Block46080.hc1563587, hpExp := Block46080.hpExp563587, ht := by decide },
  { original := ⟨46241, by norm_num⟩, p := 563599, hp := Block46080.hp563599, r := 540327, t := 74141, hrt := by decide, hc1 := Block46080.hc1563599, hpExp := Block46080.hpExp563599, ht := by decide },
  { original := ⟨46242, by norm_num⟩, p := 563623, hp := Block46080.hp563623, r := 474024, t := 460293, hrt := by decide, hc1 := Block46080.hc1563623, hpExp := Block46080.hpExp563623, ht := by decide },
  { original := ⟨46243, by norm_num⟩, p := 563657, hp := Block46080.hp563657, r := 97316, t := 176399, hrt := by decide, hc1 := Block46080.hc1563657, hpExp := Block46080.hpExp563657, ht := by decide },
  { original := ⟨46244, by norm_num⟩, p := 563657, hp := Block46080.hp563657, r := 237753, t := 433194, hrt := by decide, hc1 := Block46080.hc1563657, hpExp := Block46080.hpExp563657, ht := by decide },
  { original := ⟨46245, by norm_num⟩, p := 563657, hp := Block46080.hp563657, r := 513909, t := 517721, hrt := by decide, hc1 := Block46080.hc1563657, hpExp := Block46080.hpExp563657, ht := by decide },
  { original := ⟨46246, by norm_num⟩, p := 563663, hp := Block46080.hp563663, r := 244053, t := 282126, hrt := by decide, hc1 := Block46080.hc1563663, hpExp := Block46080.hpExp563663, ht := by decide },
  { original := ⟨46247, by norm_num⟩, p := 563743, hp := Block46080.hp563743, r := 60350, t := 174532, hrt := by decide, hc1 := Block46080.hc1563743, hpExp := Block46080.hpExp563743, ht := by decide },
  { original := ⟨46248, by norm_num⟩, p := 563747, hp := Block46080.hp563747, r := 455507, t := 504936, hrt := by decide, hc1 := Block46080.hc1563747, hpExp := Block46080.hpExp563747, ht := by decide },
  { original := ⟨46249, by norm_num⟩, p := 563777, hp := Block46080.hp563777, r := 264588, t := 13907, hrt := by decide, hc1 := Block46080.hc1563777, hpExp := Block46080.hpExp563777, ht := by decide },
  { original := ⟨46250, by norm_num⟩, p := 563809, hp := Block46080.hp563809, r := 331411, t := 552561, hrt := by decide, hc1 := Block46080.hc1563809, hpExp := Block46080.hpExp563809, ht := by decide },
  { original := ⟨46251, by norm_num⟩, p := 563813, hp := Block46080.hp563813, r := 520887, t := 48533, hrt := by decide, hc1 := Block46080.hc1563813, hpExp := Block46080.hpExp563813, ht := by decide },
  { original := ⟨46252, by norm_num⟩, p := 563821, hp := Block46080.hp563821, r := 483599, t := 428230, hrt := by decide, hc1 := Block46080.hc1563821, hpExp := Block46080.hpExp563821, ht := by decide },
  { original := ⟨46253, by norm_num⟩, p := 563831, hp := Block46080.hp563831, r := 255088, t := 341680, hrt := by decide, hc1 := Block46080.hc1563831, hpExp := Block46080.hpExp563831, ht := by decide },
  { original := ⟨46254, by norm_num⟩, p := 563837, hp := Block46080.hp563837, r := 20617, t := 26826, hrt := by decide, hc1 := Block46080.hc1563837, hpExp := Block46080.hpExp563837, ht := by decide },
  { original := ⟨46255, by norm_num⟩, p := 563851, hp := Block46080.hp563851, r := 98991, t := 29477, hrt := by decide, hc1 := Block46080.hc1563851, hpExp := Block46080.hpExp563851, ht := by decide },
  { original := ⟨46256, by norm_num⟩, p := 563881, hp := Block46080.hp563881, r := 272003, t := 481328, hrt := by decide, hc1 := Block46080.hc1563881, hpExp := Block46080.hpExp563881, ht := by decide },
  { original := ⟨46257, by norm_num⟩, p := 563887, hp := Block46080.hp563887, r := 11146, t := 352394, hrt := by decide, hc1 := Block46080.hc1563887, hpExp := Block46080.hpExp563887, ht := by decide },
  { original := ⟨46258, by norm_num⟩, p := 563897, hp := Block46080.hp563897, r := 402086, t := 238999, hrt := by decide, hc1 := Block46080.hc1563897, hpExp := Block46080.hpExp563897, ht := by decide },
  { original := ⟨46259, by norm_num⟩, p := 563929, hp := Block46080.hp563929, r := 189989, t := 560268, hrt := by decide, hc1 := Block46080.hc1563929, hpExp := Block46080.hpExp563929, ht := by decide },
  { original := ⟨46260, by norm_num⟩, p := 563933, hp := Block46080.hp563933, r := 253145, t := 478553, hrt := by decide, hc1 := Block46080.hc1563933, hpExp := Block46080.hpExp563933, ht := by decide },
  { original := ⟨46261, by norm_num⟩, p := 563947, hp := Block46080.hp563947, r := 97253, t := 422220, hrt := by decide, hc1 := Block46080.hc1563947, hpExp := Block46080.hpExp563947, ht := by decide },
  { original := ⟨46262, by norm_num⟩, p := 563971, hp := Block46080.hp563971, r := 444579, t := 180430, hrt := by decide, hc1 := Block46080.hc1563971, hpExp := Block46080.hpExp563971, ht := by decide },
  { original := ⟨46263, by norm_num⟩, p := 563999, hp := Block46080.hp563999, r := 96024, t := 100035, hrt := by decide, hc1 := Block46080.hc1563999, hpExp := Block46080.hpExp563999, ht := by decide },
  { original := ⟨46264, by norm_num⟩, p := 563999, hp := Block46080.hp563999, r := 406356, t := 284910, hrt := by decide, hc1 := Block46080.hc1563999, hpExp := Block46080.hpExp563999, ht := by decide },
  { original := ⟨46265, by norm_num⟩, p := 563999, hp := Block46080.hp563999, r := 557556, t := 179054, hrt := by decide, hc1 := Block46080.hc1563999, hpExp := Block46080.hpExp563999, ht := by decide },
  { original := ⟨46266, by norm_num⟩, p := 564013, hp := Block46080.hp564013, r := 188776, t := 171998, hrt := by decide, hc1 := Block46080.hc1564013, hpExp := Block46080.hpExp564013, ht := by decide },
  { original := ⟨46267, by norm_num⟩, p := 564013, hp := Block46080.hp564013, r := 404393, t := 125005, hrt := by decide, hc1 := Block46080.hc1564013, hpExp := Block46080.hpExp564013, ht := by decide },
  { original := ⟨46268, by norm_num⟩, p := 564013, hp := Block46080.hp564013, r := 442293, t := 267010, hrt := by decide, hc1 := Block46080.hc1564013, hpExp := Block46080.hpExp564013, ht := by decide },
  { original := ⟨46269, by norm_num⟩, p := 564059, hp := Block46080.hp564059, r := 157075, t := 428473, hrt := by decide, hc1 := Block46080.hc1564059, hpExp := Block46080.hpExp564059, ht := by decide },
  { original := ⟨46270, by norm_num⟩, p := 564061, hp := Block46080.hp564061, r := 399026, t := 279330, hrt := by decide, hc1 := Block46080.hc1564061, hpExp := Block46080.hpExp564061, ht := by decide },
  { original := ⟨46271, by norm_num⟩, p := 564097, hp := Block46080.hp564097, r := 252295, t := 433186, hrt := by decide, hc1 := Block46080.hc1564097, hpExp := Block46080.hpExp564097, ht := by decide },
  { original := ⟨46272, by norm_num⟩, p := 564133, hp := Block46080.hp564133, r := 163447, t := 357872, hrt := by decide, hc1 := Block46080.hc1564133, hpExp := Block46080.hpExp564133, ht := by decide },
  { original := ⟨46273, by norm_num⟩, p := 564133, hp := Block46080.hp564133, r := 244741, t := 66672, hrt := by decide, hc1 := Block46080.hc1564133, hpExp := Block46080.hpExp564133, ht := by decide },
  { original := ⟨46274, by norm_num⟩, p := 564133, hp := Block46080.hp564133, r := 291426, t := 139589, hrt := by decide, hc1 := Block46080.hc1564133, hpExp := Block46080.hpExp564133, ht := by decide },
  { original := ⟨46275, by norm_num⟩, p := 564149, hp := Block46080.hp564149, r := 44859, t := 369444, hrt := by decide, hc1 := Block46080.hc1564149, hpExp := Block46080.hpExp564149, ht := by decide },
  { original := ⟨46276, by norm_num⟩, p := 564173, hp := Block46080.hp564173, r := 409806, t := 206741, hrt := by decide, hc1 := Block46080.hc1564173, hpExp := Block46080.hpExp564173, ht := by decide },
  { original := ⟨46277, by norm_num⟩, p := 564191, hp := Block46080.hp564191, r := 385822, t := 165486, hrt := by decide, hc1 := Block46080.hc1564191, hpExp := Block46080.hpExp564191, ht := by decide },
  { original := ⟨46278, by norm_num⟩, p := 564227, hp := Block46080.hp564227, r := 78009, t := 345321, hrt := by decide, hc1 := Block46080.hc1564227, hpExp := Block46080.hpExp564227, ht := by decide },
  { original := ⟨46279, by norm_num⟩, p := 564229, hp := Block46080.hp564229, r := 211634, t := 526423, hrt := by decide, hc1 := Block46080.hc1564229, hpExp := Block46080.hpExp564229, ht := by decide },
  { original := ⟨46280, by norm_num⟩, p := 564229, hp := Block46080.hp564229, r := 353308, t := 345134, hrt := by decide, hc1 := Block46080.hc1564229, hpExp := Block46080.hpExp564229, ht := by decide },
  { original := ⟨46281, by norm_num⟩, p := 564229, hp := Block46080.hp564229, r := 401022, t := 256901, hrt := by decide, hc1 := Block46080.hc1564229, hpExp := Block46080.hpExp564229, ht := by decide },
  { original := ⟨46282, by norm_num⟩, p := 564233, hp := Block46080.hp564233, r := 257235, t := 24269, hrt := by decide, hc1 := Block46080.hc1564233, hpExp := Block46080.hpExp564233, ht := by decide },
  { original := ⟨46283, by norm_num⟩, p := 564233, hp := Block46080.hp564233, r := 338499, t := 518825, hrt := by decide, hc1 := Block46080.hc1564233, hpExp := Block46080.hpExp564233, ht := by decide },
  { original := ⟨46284, by norm_num⟩, p := 564233, hp := Block46080.hp564233, r := 367615, t := 21139, hrt := by decide, hc1 := Block46080.hc1564233, hpExp := Block46080.hpExp564233, ht := by decide },
  { original := ⟨46285, by norm_num⟩, p := 564251, hp := Block46080.hp564251, r := 531609, t := 285751, hrt := by decide, hc1 := Block46080.hc1564251, hpExp := Block46080.hpExp564251, ht := by decide },
  { original := ⟨46286, by norm_num⟩, p := 564299, hp := Block46080.hp564299, r := 344119, t := 194148, hrt := by decide, hc1 := Block46080.hc1564299, hpExp := Block46080.hpExp564299, ht := by decide },
  { original := ⟨46287, by norm_num⟩, p := 564301, hp := Block46080.hp564301, r := 189232, t := 551490, hrt := by decide, hc1 := Block46080.hc1564301, hpExp := Block46080.hpExp564301, ht := by decide },
  { original := ⟨46288, by norm_num⟩, p := 564313, hp := Block46080.hp564313, r := 333651, t := 183565, hrt := by decide, hc1 := Block46080.hc1564313, hpExp := Block46080.hpExp564313, ht := by decide },
  { original := ⟨46289, by norm_num⟩, p := 564367, hp := Block46080.hp564367, r := 8364, t := 126877, hrt := by decide, hc1 := Block46080.hc1564367, hpExp := Block46080.hpExp564367, ht := by decide },
  { original := ⟨46290, by norm_num⟩, p := 564371, hp := Block46080.hp564371, r := 235909, t := 504821, hrt := by decide, hc1 := Block46080.hc1564371, hpExp := Block46080.hpExp564371, ht := by decide },
  { original := ⟨46291, by norm_num⟩, p := 564371, hp := Block46080.hp564371, r := 365348, t := 135035, hrt := by decide, hc1 := Block46080.hc1564371, hpExp := Block46080.hpExp564371, ht := by decide },
  { original := ⟨46292, by norm_num⟩, p := 564371, hp := Block46080.hp564371, r := 479455, t := 488886, hrt := by decide, hc1 := Block46080.hc1564371, hpExp := Block46080.hpExp564371, ht := by decide },
  { original := ⟨46293, by norm_num⟩, p := 564373, hp := Block46080.hp564373, r := 77138, t := 147786, hrt := by decide, hc1 := Block46080.hc1564373, hpExp := Block46080.hpExp564373, ht := by decide },
  { original := ⟨46294, by norm_num⟩, p := 564373, hp := Block46080.hp564373, r := 98777, t := 300583, hrt := by decide, hc1 := Block46080.hc1564373, hpExp := Block46080.hpExp564373, ht := by decide },
  { original := ⟨46295, by norm_num⟩, p := 564373, hp := Block46080.hp564373, r := 505824, t := 116004, hrt := by decide, hc1 := Block46080.hc1564373, hpExp := Block46080.hpExp564373, ht := by decide },
  { original := ⟨46296, by norm_num⟩, p := 564391, hp := Block46080.hp564391, r := 119443, t := 278938, hrt := by decide, hc1 := Block46080.hc1564391, hpExp := Block46080.hpExp564391, ht := by decide },
  { original := ⟨46297, by norm_num⟩, p := 564401, hp := Block46080.hp564401, r := 405493, t := 292909, hrt := by decide, hc1 := Block46080.hc1564401, hpExp := Block46080.hpExp564401, ht := by decide },
  { original := ⟨46298, by norm_num⟩, p := 564407, hp := Block46080.hp564407, r := 71550, t := 154636, hrt := by decide, hc1 := Block46080.hc1564407, hpExp := Block46080.hpExp564407, ht := by decide },
  { original := ⟨46299, by norm_num⟩, p := 564407, hp := Block46080.hp564407, r := 325517, t := 462979, hrt := by decide, hc1 := Block46080.hc1564407, hpExp := Block46080.hpExp564407, ht := by decide },
  { original := ⟨46300, by norm_num⟩, p := 564407, hp := Block46080.hp564407, r := 334815, t := 511199, hrt := by decide, hc1 := Block46080.hc1564407, hpExp := Block46080.hpExp564407, ht := by decide },
  { original := ⟨46301, by norm_num⟩, p := 564419, hp := Block46080.hp564419, r := 33895, t := 271524, hrt := by decide, hc1 := Block46080.hc1564419, hpExp := Block46080.hpExp564419, ht := by decide },
  { original := ⟨46302, by norm_num⟩, p := 564437, hp := Block46080.hp564437, r := 42703, t := 371028, hrt := by decide, hc1 := Block46080.hc1564437, hpExp := Block46080.hpExp564437, ht := by decide },
  { original := ⟨46303, by norm_num⟩, p := 564457, hp := Block46080.hp564457, r := 515141, t := 28327, hrt := by decide, hc1 := Block46080.hc1564457, hpExp := Block46080.hpExp564457, ht := by decide },
  { original := ⟨46304, by norm_num⟩, p := 564463, hp := Block46080.hp564463, r := 523763, t := 431706, hrt := by decide, hc1 := Block46080.hc1564463, hpExp := Block46080.hpExp564463, ht := by decide },
  { original := ⟨46305, by norm_num⟩, p := 564467, hp := Block46080.hp564467, r := 1205, t := 191685, hrt := by decide, hc1 := Block46080.hc1564467, hpExp := Block46080.hpExp564467, ht := by decide },
  { original := ⟨46306, by norm_num⟩, p := 564491, hp := Block46080.hp564491, r := 361382, t := 282757, hrt := by decide, hc1 := Block46080.hc1564491, hpExp := Block46080.hpExp564491, ht := by decide },
  { original := ⟨46307, by norm_num⟩, p := 564523, hp := Block46080.hp564523, r := 130745, t := 149505, hrt := by decide, hc1 := Block46080.hc1564523, hpExp := Block46080.hpExp564523, ht := by decide },
  { original := ⟨46308, by norm_num⟩, p := 564593, hp := Block46080.hp564593, r := 105171, t := 171091, hrt := by decide, hc1 := Block46080.hc1564593, hpExp := Block46080.hpExp564593, ht := by decide },
  { original := ⟨46309, by norm_num⟩, p := 564593, hp := Block46080.hp564593, r := 346916, t := 68538, hrt := by decide, hc1 := Block46080.hc1564593, hpExp := Block46080.hpExp564593, ht := by decide },
  { original := ⟨46310, by norm_num⟩, p := 564593, hp := Block46080.hp564593, r := 473444, t := 324964, hrt := by decide, hc1 := Block46080.hc1564593, hpExp := Block46080.hpExp564593, ht := by decide },
  { original := ⟨46311, by norm_num⟩, p := 564607, hp := Block46080.hp564607, r := 538166, t := 21155, hrt := by decide, hc1 := Block46080.hc1564607, hpExp := Block46080.hpExp564607, ht := by decide },
  { original := ⟨46312, by norm_num⟩, p := 564643, hp := Block46080.hp564643, r := 317256, t := 123210, hrt := by decide, hc1 := Block46080.hc1564643, hpExp := Block46080.hpExp564643, ht := by decide },
  { original := ⟨46313, by norm_num⟩, p := 564667, hp := Block46080.hp564667, r := 531290, t := 200137, hrt := by decide, hc1 := Block46080.hc1564667, hpExp := Block46080.hpExp564667, ht := by decide },
  { original := ⟨46314, by norm_num⟩, p := 564671, hp := Block46080.hp564671, r := 98965, t := 164274, hrt := by decide, hc1 := Block46080.hc1564671, hpExp := Block46080.hpExp564671, ht := by decide },
  { original := ⟨46315, by norm_num⟩, p := 564679, hp := Block46080.hp564679, r := 194934, t := 191225, hrt := by decide, hc1 := Block46080.hc1564679, hpExp := Block46080.hpExp564679, ht := by decide },
  { original := ⟨46316, by norm_num⟩, p := 564679, hp := Block46080.hp564679, r := 220497, t := 341859, hrt := by decide, hc1 := Block46080.hc1564679, hpExp := Block46080.hpExp564679, ht := by decide },
  { original := ⟨46317, by norm_num⟩, p := 564679, hp := Block46080.hp564679, r := 350915, t := 31595, hrt := by decide, hc1 := Block46080.hc1564679, hpExp := Block46080.hpExp564679, ht := by decide },
  { original := ⟨46318, by norm_num⟩, p := 564709, hp := Block46080.hp564709, r := 235387, t := 7508, hrt := by decide, hc1 := Block46080.hc1564709, hpExp := Block46080.hpExp564709, ht := by decide },
  { original := ⟨46319, by norm_num⟩, p := 564709, hp := Block46080.hp564709, r := 276054, t := 321103, hrt := by decide, hc1 := Block46080.hc1564709, hpExp := Block46080.hpExp564709, ht := by decide },
  { original := ⟨46320, by norm_num⟩, p := 564709, hp := Block46080.hp564709, r := 342022, t := 236098, hrt := by decide, hc1 := Block46080.hc1564709, hpExp := Block46080.hpExp564709, ht := by decide },
  { original := ⟨46321, by norm_num⟩, p := 564779, hp := Block46080.hp564779, r := 60481, t := 559024, hrt := by decide, hc1 := Block46080.hc1564779, hpExp := Block46080.hpExp564779, ht := by decide },
  { original := ⟨46322, by norm_num⟩, p := 564797, hp := Block46080.hp564797, r := 50253, t := 466991, hrt := by decide, hc1 := Block46080.hc1564797, hpExp := Block46080.hpExp564797, ht := by decide },
  { original := ⟨46323, by norm_num⟩, p := 564871, hp := Block46080.hp564871, r := 23780, t := 289084, hrt := by decide, hc1 := Block46080.hc1564871, hpExp := Block46080.hpExp564871, ht := by decide },
  { original := ⟨46324, by norm_num⟩, p := 564871, hp := Block46080.hp564871, r := 323806, t := 76054, hrt := by decide, hc1 := Block46080.hc1564871, hpExp := Block46080.hpExp564871, ht := by decide },
  { original := ⟨46325, by norm_num⟩, p := 564871, hp := Block46080.hp564871, r := 378278, t := 199733, hrt := by decide, hc1 := Block46080.hc1564871, hpExp := Block46080.hpExp564871, ht := by decide },
  { original := ⟨46326, by norm_num⟩, p := 564899, hp := Block46080.hp564899, r := 348665, t := 170131, hrt := by decide, hc1 := Block46080.hc1564899, hpExp := Block46080.hpExp564899, ht := by decide },
  { original := ⟨46327, by norm_num⟩, p := 564917, hp := Block46080.hp564917, r := 87411, t := 376647, hrt := by decide, hc1 := Block46080.hc1564917, hpExp := Block46080.hpExp564917, ht := by decide },
  { original := ⟨46328, by norm_num⟩, p := 564917, hp := Block46080.hp564917, r := 405744, t := 371743, hrt := by decide, hc1 := Block46080.hc1564917, hpExp := Block46080.hpExp564917, ht := by decide },
  { original := ⟨46329, by norm_num⟩, p := 564917, hp := Block46080.hp564917, r := 452104, t := 381444, hrt := by decide, hc1 := Block46080.hc1564917, hpExp := Block46080.hpExp564917, ht := by decide },
  { original := ⟨46330, by norm_num⟩, p := 564919, hp := Block46080.hp564919, r := 558885, t := 428750, hrt := by decide, hc1 := Block46080.hc1564919, hpExp := Block46080.hpExp564919, ht := by decide },
  { original := ⟨46331, by norm_num⟩, p := 564923, hp := Block46080.hp564923, r := 377004, t := 176919, hrt := by decide, hc1 := Block46080.hc1564923, hpExp := Block46080.hpExp564923, ht := by decide },
  { original := ⟨46332, by norm_num⟩, p := 564937, hp := Block46080.hp564937, r := 90644, t := 46188, hrt := by decide, hc1 := Block46080.hc1564937, hpExp := Block46080.hpExp564937, ht := by decide },
  { original := ⟨46333, by norm_num⟩, p := 564959, hp := Block46080.hp564959, r := 7244, t := 41082, hrt := by decide, hc1 := Block46080.hc1564959, hpExp := Block46080.hpExp564959, ht := by decide },
  { original := ⟨46334, by norm_num⟩, p := 564973, hp := Block46080.hp564973, r := 444141, t := 548022, hrt := by decide, hc1 := Block46080.hc1564973, hpExp := Block46080.hpExp564973, ht := by decide },
  { original := ⟨46335, by norm_num⟩, p := 564979, hp := Block46080.hp564979, r := 520277, t := 101052, hrt := by decide, hc1 := Block46080.hc1564979, hpExp := Block46080.hpExp564979, ht := by decide },
  { original := ⟨46336, by norm_num⟩, p := 564989, hp := Block46080.hp564989, r := 61318, t := 218888, hrt := by decide, hc1 := Block46080.hc1564989, hpExp := Block46080.hpExp564989, ht := by decide },
  { original := ⟨46337, by norm_num⟩, p := 564997, hp := Block46080.hp564997, r := 309332, t := 550022, hrt := by decide, hc1 := Block46080.hc1564997, hpExp := Block46080.hpExp564997, ht := by decide },
  { original := ⟨46338, by norm_num⟩, p := 564997, hp := Block46080.hp564997, r := 415338, t := 542999, hrt := by decide, hc1 := Block46080.hc1564997, hpExp := Block46080.hpExp564997, ht := by decide },
  { original := ⟨46339, by norm_num⟩, p := 564997, hp := Block46080.hp564997, r := 459483, t := 36973, hrt := by decide, hc1 := Block46080.hc1564997, hpExp := Block46080.hpExp564997, ht := by decide },
  { original := ⟨46340, by norm_num⟩, p := 565013, hp := Block46080.hp565013, r := 498147, t := 233092, hrt := by decide, hc1 := Block46080.hc1565013, hpExp := Block46080.hpExp565013, ht := by decide },
  { original := ⟨46341, by norm_num⟩, p := 565039, hp := Block46080.hp565039, r := 466504, t := 559241, hrt := by decide, hc1 := Block46080.hc1565039, hpExp := Block46080.hpExp565039, ht := by decide },
  { original := ⟨46342, by norm_num⟩, p := 565057, hp := Block46080.hp565057, r := 82397, t := 360914, hrt := by decide, hc1 := Block46080.hc1565057, hpExp := Block46080.hpExp565057, ht := by decide },
  { original := ⟨46343, by norm_num⟩, p := 565057, hp := Block46080.hp565057, r := 315729, t := 294369, hrt := by decide, hc1 := Block46080.hc1565057, hpExp := Block46080.hpExp565057, ht := by decide },
  { original := ⟨46344, by norm_num⟩, p := 565057, hp := Block46080.hp565057, r := 480528, t := 474831, hrt := by decide, hc1 := Block46080.hc1565057, hpExp := Block46080.hpExp565057, ht := by decide },
  { original := ⟨46345, by norm_num⟩, p := 565109, hp := Block46080.hp565109, r := 268658, t := 91637, hrt := by decide, hc1 := Block46080.hc1565109, hpExp := Block46080.hpExp565109, ht := by decide },
  { original := ⟨46346, by norm_num⟩, p := 565127, hp := Block46080.hp565127, r := 176523, t := 14929, hrt := by decide, hc1 := Block46080.hc1565127, hpExp := Block46080.hpExp565127, ht := by decide },
  { original := ⟨46347, by norm_num⟩, p := 565163, hp := Block46080.hp565163, r := 202959, t := 363667, hrt := by decide, hc1 := Block46080.hc1565163, hpExp := Block46080.hpExp565163, ht := by decide },
  { original := ⟨46348, by norm_num⟩, p := 565163, hp := Block46080.hp565163, r := 313922, t := 312063, hrt := by decide, hc1 := Block46080.hc1565163, hpExp := Block46080.hpExp565163, ht := by decide },
  { original := ⟨46349, by norm_num⟩, p := 565163, hp := Block46080.hp565163, r := 537126, t := 454596, hrt := by decide, hc1 := Block46080.hc1565163, hpExp := Block46080.hpExp565163, ht := by decide },
  { original := ⟨46350, by norm_num⟩, p := 565171, hp := Block46080.hp565171, r := 62743, t := 534611, hrt := by decide, hc1 := Block46080.hc1565171, hpExp := Block46080.hpExp565171, ht := by decide },
  { original := ⟨46351, by norm_num⟩, p := 565171, hp := Block46080.hp565171, r := 239467, t := 510855, hrt := by decide, hc1 := Block46080.hc1565171, hpExp := Block46080.hpExp565171, ht := by decide },
  { original := ⟨46352, by norm_num⟩, p := 565171, hp := Block46080.hp565171, r := 246316, t := 84876, hrt := by decide, hc1 := Block46080.hc1565171, hpExp := Block46080.hpExp565171, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime46080 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert46080 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert46080_original : CertSeq 46080 cert46080 := by intro i; fin_cases i <;> rfl

theorem cert46080_rawRoot (i : Fin 256) : rawEval (cert46080 i).p (cert46080 i).r = 0 := by
  exact cert_rawRoot (cert46080 i)

@[simp] theorem prime46080_absNorm (i : Fin 256) :
    (prime46080 i).asIdeal.absNorm = (cert46080 i).p := by
  simp [prime46080]

@[simp] theorem prime46080_inertiaDeg (i : Fin 256) :
    (prime46080 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime46080]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert46080_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert46080_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime46080_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime46080_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
