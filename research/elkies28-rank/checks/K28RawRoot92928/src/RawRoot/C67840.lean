import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block67840
theorem hp855727 : Nat.Prime 855727 := by norm_num
theorem hc1855727 : (K28Cubic.c1 : ZMod 855727) ≠ 0 := by decide
theorem hpExp855727 : ¬ 855727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 855727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp855731 : Nat.Prime 855731 := by norm_num
theorem hc1855731 : (K28Cubic.c1 : ZMod 855731) ≠ 0 := by decide
theorem hpExp855731 : ¬ 855731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 855731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp855733 : Nat.Prime 855733 := by norm_num
theorem hc1855733 : (K28Cubic.c1 : ZMod 855733) ≠ 0 := by decide
theorem hpExp855733 : ¬ 855733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 855733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp855737 : Nat.Prime 855737 := by norm_num
theorem hc1855737 : (K28Cubic.c1 : ZMod 855737) ≠ 0 := by decide
theorem hpExp855737 : ¬ 855737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 855737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp855739 : Nat.Prime 855739 := by norm_num
theorem hc1855739 : (K28Cubic.c1 : ZMod 855739) ≠ 0 := by decide
theorem hpExp855739 : ¬ 855739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 855739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp855781 : Nat.Prime 855781 := by norm_num
theorem hc1855781 : (K28Cubic.c1 : ZMod 855781) ≠ 0 := by decide
theorem hpExp855781 : ¬ 855781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 855781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp855787 : Nat.Prime 855787 := by norm_num
theorem hc1855787 : (K28Cubic.c1 : ZMod 855787) ≠ 0 := by decide
theorem hpExp855787 : ¬ 855787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 855787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp855821 : Nat.Prime 855821 := by norm_num
theorem hc1855821 : (K28Cubic.c1 : ZMod 855821) ≠ 0 := by decide
theorem hpExp855821 : ¬ 855821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 855821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp855857 : Nat.Prime 855857 := by norm_num
theorem hc1855857 : (K28Cubic.c1 : ZMod 855857) ≠ 0 := by decide
theorem hpExp855857 : ¬ 855857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 855857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp855863 : Nat.Prime 855863 := by norm_num
theorem hc1855863 : (K28Cubic.c1 : ZMod 855863) ≠ 0 := by decide
theorem hpExp855863 : ¬ 855863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 855863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp855901 : Nat.Prime 855901 := by norm_num
theorem hc1855901 : (K28Cubic.c1 : ZMod 855901) ≠ 0 := by decide
theorem hpExp855901 : ¬ 855901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 855901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp855919 : Nat.Prime 855919 := by norm_num
theorem hc1855919 : (K28Cubic.c1 : ZMod 855919) ≠ 0 := by decide
theorem hpExp855919 : ¬ 855919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 855919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp855923 : Nat.Prime 855923 := by norm_num
theorem hc1855923 : (K28Cubic.c1 : ZMod 855923) ≠ 0 := by decide
theorem hpExp855923 : ¬ 855923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 855923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp855937 : Nat.Prime 855937 := by norm_num
theorem hc1855937 : (K28Cubic.c1 : ZMod 855937) ≠ 0 := by decide
theorem hpExp855937 : ¬ 855937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 855937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp855983 : Nat.Prime 855983 := by norm_num
theorem hc1855983 : (K28Cubic.c1 : ZMod 855983) ≠ 0 := by decide
theorem hpExp855983 : ¬ 855983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 855983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp855989 : Nat.Prime 855989 := by norm_num
theorem hc1855989 : (K28Cubic.c1 : ZMod 855989) ≠ 0 := by decide
theorem hpExp855989 : ¬ 855989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 855989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp855997 : Nat.Prime 855997 := by norm_num
theorem hc1855997 : (K28Cubic.c1 : ZMod 855997) ≠ 0 := by decide
theorem hpExp855997 : ¬ 855997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 855997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp856021 : Nat.Prime 856021 := by norm_num
theorem hc1856021 : (K28Cubic.c1 : ZMod 856021) ≠ 0 := by decide
theorem hpExp856021 : ¬ 856021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 856021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp856061 : Nat.Prime 856061 := by norm_num
theorem hc1856061 : (K28Cubic.c1 : ZMod 856061) ≠ 0 := by decide
theorem hpExp856061 : ¬ 856061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 856061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp856111 : Nat.Prime 856111 := by norm_num
theorem hc1856111 : (K28Cubic.c1 : ZMod 856111) ≠ 0 := by decide
theorem hpExp856111 : ¬ 856111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 856111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp856117 : Nat.Prime 856117 := by norm_num
theorem hc1856117 : (K28Cubic.c1 : ZMod 856117) ≠ 0 := by decide
theorem hpExp856117 : ¬ 856117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 856117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp856133 : Nat.Prime 856133 := by norm_num
theorem hc1856133 : (K28Cubic.c1 : ZMod 856133) ≠ 0 := by decide
theorem hpExp856133 : ¬ 856133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 856133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp856139 : Nat.Prime 856139 := by norm_num
theorem hc1856139 : (K28Cubic.c1 : ZMod 856139) ≠ 0 := by decide
theorem hpExp856139 : ¬ 856139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 856139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp856147 : Nat.Prime 856147 := by norm_num
theorem hc1856147 : (K28Cubic.c1 : ZMod 856147) ≠ 0 := by decide
theorem hpExp856147 : ¬ 856147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 856147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp856153 : Nat.Prime 856153 := by norm_num
theorem hc1856153 : (K28Cubic.c1 : ZMod 856153) ≠ 0 := by decide
theorem hpExp856153 : ¬ 856153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 856153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp856169 : Nat.Prime 856169 := by norm_num
theorem hc1856169 : (K28Cubic.c1 : ZMod 856169) ≠ 0 := by decide
theorem hpExp856169 : ¬ 856169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 856169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp856181 : Nat.Prime 856181 := by norm_num
theorem hc1856181 : (K28Cubic.c1 : ZMod 856181) ≠ 0 := by decide
theorem hpExp856181 : ¬ 856181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 856181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp856187 : Nat.Prime 856187 := by norm_num
theorem hc1856187 : (K28Cubic.c1 : ZMod 856187) ≠ 0 := by decide
theorem hpExp856187 : ¬ 856187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 856187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp856213 : Nat.Prime 856213 := by norm_num
theorem hc1856213 : (K28Cubic.c1 : ZMod 856213) ≠ 0 := by decide
theorem hpExp856213 : ¬ 856213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 856213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp856237 : Nat.Prime 856237 := by norm_num
theorem hc1856237 : (K28Cubic.c1 : ZMod 856237) ≠ 0 := by decide
theorem hpExp856237 : ¬ 856237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 856237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp856249 : Nat.Prime 856249 := by norm_num
theorem hc1856249 : (K28Cubic.c1 : ZMod 856249) ≠ 0 := by decide
theorem hpExp856249 : ¬ 856249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 856249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp856279 : Nat.Prime 856279 := by norm_num
theorem hc1856279 : (K28Cubic.c1 : ZMod 856279) ≠ 0 := by decide
theorem hpExp856279 : ¬ 856279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 856279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp856301 : Nat.Prime 856301 := by norm_num
theorem hc1856301 : (K28Cubic.c1 : ZMod 856301) ≠ 0 := by decide
theorem hpExp856301 : ¬ 856301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 856301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp856309 : Nat.Prime 856309 := by norm_num
theorem hc1856309 : (K28Cubic.c1 : ZMod 856309) ≠ 0 := by decide
theorem hpExp856309 : ¬ 856309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 856309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp856333 : Nat.Prime 856333 := by norm_num
theorem hc1856333 : (K28Cubic.c1 : ZMod 856333) ≠ 0 := by decide
theorem hpExp856333 : ¬ 856333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 856333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp856351 : Nat.Prime 856351 := by norm_num
theorem hc1856351 : (K28Cubic.c1 : ZMod 856351) ≠ 0 := by decide
theorem hpExp856351 : ¬ 856351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 856351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp856369 : Nat.Prime 856369 := by norm_num
theorem hc1856369 : (K28Cubic.c1 : ZMod 856369) ≠ 0 := by decide
theorem hpExp856369 : ¬ 856369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 856369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp856381 : Nat.Prime 856381 := by norm_num
theorem hc1856381 : (K28Cubic.c1 : ZMod 856381) ≠ 0 := by decide
theorem hpExp856381 : ¬ 856381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 856381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp856391 : Nat.Prime 856391 := by norm_num
theorem hc1856391 : (K28Cubic.c1 : ZMod 856391) ≠ 0 := by decide
theorem hpExp856391 : ¬ 856391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 856391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp856393 : Nat.Prime 856393 := by norm_num
theorem hc1856393 : (K28Cubic.c1 : ZMod 856393) ≠ 0 := by decide
theorem hpExp856393 : ¬ 856393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 856393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp856417 : Nat.Prime 856417 := by norm_num
theorem hc1856417 : (K28Cubic.c1 : ZMod 856417) ≠ 0 := by decide
theorem hpExp856417 : ¬ 856417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 856417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp856421 : Nat.Prime 856421 := by norm_num
theorem hc1856421 : (K28Cubic.c1 : ZMod 856421) ≠ 0 := by decide
theorem hpExp856421 : ¬ 856421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 856421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp856441 : Nat.Prime 856441 := by norm_num
theorem hc1856441 : (K28Cubic.c1 : ZMod 856441) ≠ 0 := by decide
theorem hpExp856441 : ¬ 856441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 856441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp856459 : Nat.Prime 856459 := by norm_num
theorem hc1856459 : (K28Cubic.c1 : ZMod 856459) ≠ 0 := by decide
theorem hpExp856459 : ¬ 856459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 856459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp856469 : Nat.Prime 856469 := by norm_num
theorem hc1856469 : (K28Cubic.c1 : ZMod 856469) ≠ 0 := by decide
theorem hpExp856469 : ¬ 856469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 856469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp856483 : Nat.Prime 856483 := by norm_num
theorem hc1856483 : (K28Cubic.c1 : ZMod 856483) ≠ 0 := by decide
theorem hpExp856483 : ¬ 856483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 856483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp856487 : Nat.Prime 856487 := by norm_num
theorem hc1856487 : (K28Cubic.c1 : ZMod 856487) ≠ 0 := by decide
theorem hpExp856487 : ¬ 856487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 856487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp856529 : Nat.Prime 856529 := by norm_num
theorem hc1856529 : (K28Cubic.c1 : ZMod 856529) ≠ 0 := by decide
theorem hpExp856529 : ¬ 856529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 856529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp856547 : Nat.Prime 856547 := by norm_num
theorem hc1856547 : (K28Cubic.c1 : ZMod 856547) ≠ 0 := by decide
theorem hpExp856547 : ¬ 856547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 856547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp856549 : Nat.Prime 856549 := by norm_num
theorem hc1856549 : (K28Cubic.c1 : ZMod 856549) ≠ 0 := by decide
theorem hpExp856549 : ¬ 856549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 856549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp856553 : Nat.Prime 856553 := by norm_num
theorem hc1856553 : (K28Cubic.c1 : ZMod 856553) ≠ 0 := by decide
theorem hpExp856553 : ¬ 856553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 856553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp856571 : Nat.Prime 856571 := by norm_num
theorem hc1856571 : (K28Cubic.c1 : ZMod 856571) ≠ 0 := by decide
theorem hpExp856571 : ¬ 856571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 856571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp856649 : Nat.Prime 856649 := by norm_num
theorem hc1856649 : (K28Cubic.c1 : ZMod 856649) ≠ 0 := by decide
theorem hpExp856649 : ¬ 856649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 856649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp856697 : Nat.Prime 856697 := by norm_num
theorem hc1856697 : (K28Cubic.c1 : ZMod 856697) ≠ 0 := by decide
theorem hpExp856697 : ¬ 856697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 856697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp856699 : Nat.Prime 856699 := by norm_num
theorem hc1856699 : (K28Cubic.c1 : ZMod 856699) ≠ 0 := by decide
theorem hpExp856699 : ¬ 856699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 856699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp856711 : Nat.Prime 856711 := by norm_num
theorem hc1856711 : (K28Cubic.c1 : ZMod 856711) ≠ 0 := by decide
theorem hpExp856711 : ¬ 856711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 856711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp856717 : Nat.Prime 856717 := by norm_num
theorem hc1856717 : (K28Cubic.c1 : ZMod 856717) ≠ 0 := by decide
theorem hpExp856717 : ¬ 856717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 856717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp856721 : Nat.Prime 856721 := by norm_num
theorem hc1856721 : (K28Cubic.c1 : ZMod 856721) ≠ 0 := by decide
theorem hpExp856721 : ¬ 856721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 856721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp856759 : Nat.Prime 856759 := by norm_num
theorem hc1856759 : (K28Cubic.c1 : ZMod 856759) ≠ 0 := by decide
theorem hpExp856759 : ¬ 856759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 856759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp856787 : Nat.Prime 856787 := by norm_num
theorem hc1856787 : (K28Cubic.c1 : ZMod 856787) ≠ 0 := by decide
theorem hpExp856787 : ¬ 856787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 856787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp856789 : Nat.Prime 856789 := by norm_num
theorem hc1856789 : (K28Cubic.c1 : ZMod 856789) ≠ 0 := by decide
theorem hpExp856789 : ¬ 856789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 856789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp856799 : Nat.Prime 856799 := by norm_num
theorem hc1856799 : (K28Cubic.c1 : ZMod 856799) ≠ 0 := by decide
theorem hpExp856799 : ¬ 856799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 856799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp856811 : Nat.Prime 856811 := by norm_num
theorem hc1856811 : (K28Cubic.c1 : ZMod 856811) ≠ 0 := by decide
theorem hpExp856811 : ¬ 856811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 856811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp856831 : Nat.Prime 856831 := by norm_num
theorem hc1856831 : (K28Cubic.c1 : ZMod 856831) ≠ 0 := by decide
theorem hpExp856831 : ¬ 856831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 856831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp856841 : Nat.Prime 856841 := by norm_num
theorem hc1856841 : (K28Cubic.c1 : ZMod 856841) ≠ 0 := by decide
theorem hpExp856841 : ¬ 856841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 856841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp856847 : Nat.Prime 856847 := by norm_num
theorem hc1856847 : (K28Cubic.c1 : ZMod 856847) ≠ 0 := by decide
theorem hpExp856847 : ¬ 856847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 856847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp856897 : Nat.Prime 856897 := by norm_num
theorem hc1856897 : (K28Cubic.c1 : ZMod 856897) ≠ 0 := by decide
theorem hpExp856897 : ¬ 856897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 856897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp856901 : Nat.Prime 856901 := by norm_num
theorem hc1856901 : (K28Cubic.c1 : ZMod 856901) ≠ 0 := by decide
theorem hpExp856901 : ¬ 856901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 856901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp856909 : Nat.Prime 856909 := by norm_num
theorem hc1856909 : (K28Cubic.c1 : ZMod 856909) ≠ 0 := by decide
theorem hpExp856909 : ¬ 856909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 856909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp856943 : Nat.Prime 856943 := by norm_num
theorem hc1856943 : (K28Cubic.c1 : ZMod 856943) ≠ 0 := by decide
theorem hpExp856943 : ¬ 856943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 856943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp856949 : Nat.Prime 856949 := by norm_num
theorem hc1856949 : (K28Cubic.c1 : ZMod 856949) ≠ 0 := by decide
theorem hpExp856949 : ¬ 856949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 856949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp856969 : Nat.Prime 856969 := by norm_num
theorem hc1856969 : (K28Cubic.c1 : ZMod 856969) ≠ 0 := by decide
theorem hpExp856969 : ¬ 856969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 856969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp856993 : Nat.Prime 856993 := by norm_num
theorem hc1856993 : (K28Cubic.c1 : ZMod 856993) ≠ 0 := by decide
theorem hpExp856993 : ¬ 856993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 856993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp857009 : Nat.Prime 857009 := by norm_num
theorem hc1857009 : (K28Cubic.c1 : ZMod 857009) ≠ 0 := by decide
theorem hpExp857009 : ¬ 857009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 857009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp857027 : Nat.Prime 857027 := by norm_num
theorem hc1857027 : (K28Cubic.c1 : ZMod 857027) ≠ 0 := by decide
theorem hpExp857027 : ¬ 857027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 857027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp857039 : Nat.Prime 857039 := by norm_num
theorem hc1857039 : (K28Cubic.c1 : ZMod 857039) ≠ 0 := by decide
theorem hpExp857039 : ¬ 857039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 857039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp857047 : Nat.Prime 857047 := by norm_num
theorem hc1857047 : (K28Cubic.c1 : ZMod 857047) ≠ 0 := by decide
theorem hpExp857047 : ¬ 857047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 857047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp857069 : Nat.Prime 857069 := by norm_num
theorem hc1857069 : (K28Cubic.c1 : ZMod 857069) ≠ 0 := by decide
theorem hpExp857069 : ¬ 857069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 857069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp857083 : Nat.Prime 857083 := by norm_num
theorem hc1857083 : (K28Cubic.c1 : ZMod 857083) ≠ 0 := by decide
theorem hpExp857083 : ¬ 857083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 857083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp857099 : Nat.Prime 857099 := by norm_num
theorem hc1857099 : (K28Cubic.c1 : ZMod 857099) ≠ 0 := by decide
theorem hpExp857099 : ¬ 857099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 857099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp857107 : Nat.Prime 857107 := by norm_num
theorem hc1857107 : (K28Cubic.c1 : ZMod 857107) ≠ 0 := by decide
theorem hpExp857107 : ¬ 857107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 857107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp857137 : Nat.Prime 857137 := by norm_num
theorem hc1857137 : (K28Cubic.c1 : ZMod 857137) ≠ 0 := by decide
theorem hpExp857137 : ¬ 857137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 857137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp857161 : Nat.Prime 857161 := by norm_num
theorem hc1857161 : (K28Cubic.c1 : ZMod 857161) ≠ 0 := by decide
theorem hpExp857161 : ¬ 857161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 857161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp857167 : Nat.Prime 857167 := by norm_num
theorem hc1857167 : (K28Cubic.c1 : ZMod 857167) ≠ 0 := by decide
theorem hpExp857167 : ¬ 857167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 857167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp857201 : Nat.Prime 857201 := by norm_num
theorem hc1857201 : (K28Cubic.c1 : ZMod 857201) ≠ 0 := by decide
theorem hpExp857201 : ¬ 857201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 857201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp857249 : Nat.Prime 857249 := by norm_num
theorem hc1857249 : (K28Cubic.c1 : ZMod 857249) ≠ 0 := by decide
theorem hpExp857249 : ¬ 857249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 857249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp857273 : Nat.Prime 857273 := by norm_num
theorem hc1857273 : (K28Cubic.c1 : ZMod 857273) ≠ 0 := by decide
theorem hpExp857273 : ¬ 857273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 857273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp857281 : Nat.Prime 857281 := by norm_num
theorem hc1857281 : (K28Cubic.c1 : ZMod 857281) ≠ 0 := by decide
theorem hpExp857281 : ¬ 857281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 857281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp857287 : Nat.Prime 857287 := by norm_num
theorem hc1857287 : (K28Cubic.c1 : ZMod 857287) ≠ 0 := by decide
theorem hpExp857287 : ¬ 857287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 857287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp857309 : Nat.Prime 857309 := by norm_num
theorem hc1857309 : (K28Cubic.c1 : ZMod 857309) ≠ 0 := by decide
theorem hpExp857309 : ¬ 857309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 857309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp857333 : Nat.Prime 857333 := by norm_num
theorem hc1857333 : (K28Cubic.c1 : ZMod 857333) ≠ 0 := by decide
theorem hpExp857333 : ¬ 857333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 857333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp857341 : Nat.Prime 857341 := by norm_num
theorem hc1857341 : (K28Cubic.c1 : ZMod 857341) ≠ 0 := by decide
theorem hpExp857341 : ¬ 857341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 857341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp857357 : Nat.Prime 857357 := by norm_num
theorem hc1857357 : (K28Cubic.c1 : ZMod 857357) ≠ 0 := by decide
theorem hpExp857357 : ¬ 857357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 857357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp857407 : Nat.Prime 857407 := by norm_num
theorem hc1857407 : (K28Cubic.c1 : ZMod 857407) ≠ 0 := by decide
theorem hpExp857407 : ¬ 857407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 857407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp857411 : Nat.Prime 857411 := by norm_num
theorem hc1857411 : (K28Cubic.c1 : ZMod 857411) ≠ 0 := by decide
theorem hpExp857411 : ¬ 857411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 857411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp857459 : Nat.Prime 857459 := by norm_num
theorem hc1857459 : (K28Cubic.c1 : ZMod 857459) ≠ 0 := by decide
theorem hpExp857459 : ¬ 857459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 857459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp857471 : Nat.Prime 857471 := by norm_num
theorem hc1857471 : (K28Cubic.c1 : ZMod 857471) ≠ 0 := by decide
theorem hpExp857471 : ¬ 857471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 857471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp857513 : Nat.Prime 857513 := by norm_num
theorem hc1857513 : (K28Cubic.c1 : ZMod 857513) ≠ 0 := by decide
theorem hpExp857513 : ¬ 857513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 857513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp857539 : Nat.Prime 857539 := by norm_num
theorem hc1857539 : (K28Cubic.c1 : ZMod 857539) ≠ 0 := by decide
theorem hpExp857539 : ¬ 857539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 857539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp857551 : Nat.Prime 857551 := by norm_num
theorem hc1857551 : (K28Cubic.c1 : ZMod 857551) ≠ 0 := by decide
theorem hpExp857551 : ¬ 857551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 857551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp857569 : Nat.Prime 857569 := by norm_num
theorem hc1857569 : (K28Cubic.c1 : ZMod 857569) ≠ 0 := by decide
theorem hpExp857569 : ¬ 857569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 857569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp857573 : Nat.Prime 857573 := by norm_num
theorem hc1857573 : (K28Cubic.c1 : ZMod 857573) ≠ 0 := by decide
theorem hpExp857573 : ¬ 857573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 857573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp857581 : Nat.Prime 857581 := by norm_num
theorem hc1857581 : (K28Cubic.c1 : ZMod 857581) ≠ 0 := by decide
theorem hpExp857581 : ¬ 857581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 857581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp857653 : Nat.Prime 857653 := by norm_num
theorem hc1857653 : (K28Cubic.c1 : ZMod 857653) ≠ 0 := by decide
theorem hpExp857653 : ¬ 857653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 857653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp857671 : Nat.Prime 857671 := by norm_num
theorem hc1857671 : (K28Cubic.c1 : ZMod 857671) ≠ 0 := by decide
theorem hpExp857671 : ¬ 857671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 857671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp857687 : Nat.Prime 857687 := by norm_num
theorem hc1857687 : (K28Cubic.c1 : ZMod 857687) ≠ 0 := by decide
theorem hpExp857687 : ¬ 857687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 857687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp857711 : Nat.Prime 857711 := by norm_num
theorem hc1857711 : (K28Cubic.c1 : ZMod 857711) ≠ 0 := by decide
theorem hpExp857711 : ¬ 857711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 857711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp857713 : Nat.Prime 857713 := by norm_num
theorem hc1857713 : (K28Cubic.c1 : ZMod 857713) ≠ 0 := by decide
theorem hpExp857713 : ¬ 857713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 857713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp857723 : Nat.Prime 857723 := by norm_num
theorem hc1857723 : (K28Cubic.c1 : ZMod 857723) ≠ 0 := by decide
theorem hpExp857723 : ¬ 857723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 857723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp857741 : Nat.Prime 857741 := by norm_num
theorem hc1857741 : (K28Cubic.c1 : ZMod 857741) ≠ 0 := by decide
theorem hpExp857741 : ¬ 857741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 857741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp857743 : Nat.Prime 857743 := by norm_num
theorem hc1857743 : (K28Cubic.c1 : ZMod 857743) ≠ 0 := by decide
theorem hpExp857743 : ¬ 857743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 857743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp857749 : Nat.Prime 857749 := by norm_num
theorem hc1857749 : (K28Cubic.c1 : ZMod 857749) ≠ 0 := by decide
theorem hpExp857749 : ¬ 857749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 857749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp857827 : Nat.Prime 857827 := by norm_num
theorem hc1857827 : (K28Cubic.c1 : ZMod 857827) ≠ 0 := by decide
theorem hpExp857827 : ¬ 857827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 857827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp857839 : Nat.Prime 857839 := by norm_num
theorem hc1857839 : (K28Cubic.c1 : ZMod 857839) ≠ 0 := by decide
theorem hpExp857839 : ¬ 857839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 857839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp857851 : Nat.Prime 857851 := by norm_num
theorem hc1857851 : (K28Cubic.c1 : ZMod 857851) ≠ 0 := by decide
theorem hpExp857851 : ¬ 857851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 857851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp857867 : Nat.Prime 857867 := by norm_num
theorem hc1857867 : (K28Cubic.c1 : ZMod 857867) ≠ 0 := by decide
theorem hpExp857867 : ¬ 857867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 857867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp857873 : Nat.Prime 857873 := by norm_num
theorem hc1857873 : (K28Cubic.c1 : ZMod 857873) ≠ 0 := by decide
theorem hpExp857873 : ¬ 857873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 857873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp857897 : Nat.Prime 857897 := by norm_num
theorem hc1857897 : (K28Cubic.c1 : ZMod 857897) ≠ 0 := by decide
theorem hpExp857897 : ¬ 857897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 857897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp857903 : Nat.Prime 857903 := by norm_num
theorem hc1857903 : (K28Cubic.c1 : ZMod 857903) ≠ 0 := by decide
theorem hpExp857903 : ¬ 857903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 857903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp857953 : Nat.Prime 857953 := by norm_num
theorem hc1857953 : (K28Cubic.c1 : ZMod 857953) ≠ 0 := by decide
theorem hpExp857953 : ¬ 857953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 857953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp857957 : Nat.Prime 857957 := by norm_num
theorem hc1857957 : (K28Cubic.c1 : ZMod 857957) ≠ 0 := by decide
theorem hpExp857957 : ¬ 857957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 857957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp857959 : Nat.Prime 857959 := by norm_num
theorem hc1857959 : (K28Cubic.c1 : ZMod 857959) ≠ 0 := by decide
theorem hpExp857959 : ¬ 857959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 857959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp857963 : Nat.Prime 857963 := by norm_num
theorem hc1857963 : (K28Cubic.c1 : ZMod 857963) ≠ 0 := by decide
theorem hpExp857963 : ¬ 857963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 857963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp858001 : Nat.Prime 858001 := by norm_num
theorem hc1858001 : (K28Cubic.c1 : ZMod 858001) ≠ 0 := by decide
theorem hpExp858001 : ¬ 858001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 858001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp858043 : Nat.Prime 858043 := by norm_num
theorem hc1858043 : (K28Cubic.c1 : ZMod 858043) ≠ 0 := by decide
theorem hpExp858043 : ¬ 858043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 858043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp858083 : Nat.Prime 858083 := by norm_num
theorem hc1858083 : (K28Cubic.c1 : ZMod 858083) ≠ 0 := by decide
theorem hpExp858083 : ¬ 858083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 858083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp858103 : Nat.Prime 858103 := by norm_num
theorem hc1858103 : (K28Cubic.c1 : ZMod 858103) ≠ 0 := by decide
theorem hpExp858103 : ¬ 858103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 858103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp858113 : Nat.Prime 858113 := by norm_num
theorem hc1858113 : (K28Cubic.c1 : ZMod 858113) ≠ 0 := by decide
theorem hpExp858113 : ¬ 858113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 858113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp858127 : Nat.Prime 858127 := by norm_num
theorem hc1858127 : (K28Cubic.c1 : ZMod 858127) ≠ 0 := by decide
theorem hpExp858127 : ¬ 858127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 858127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp858149 : Nat.Prime 858149 := by norm_num
theorem hc1858149 : (K28Cubic.c1 : ZMod 858149) ≠ 0 := by decide
theorem hpExp858149 : ¬ 858149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 858149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp858161 : Nat.Prime 858161 := by norm_num
theorem hc1858161 : (K28Cubic.c1 : ZMod 858161) ≠ 0 := by decide
theorem hpExp858161 : ¬ 858161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 858161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp858167 : Nat.Prime 858167 := by norm_num
theorem hc1858167 : (K28Cubic.c1 : ZMod 858167) ≠ 0 := by decide
theorem hpExp858167 : ¬ 858167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 858167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp858217 : Nat.Prime 858217 := by norm_num
theorem hc1858217 : (K28Cubic.c1 : ZMod 858217) ≠ 0 := by decide
theorem hpExp858217 : ¬ 858217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 858217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp858233 : Nat.Prime 858233 := by norm_num
theorem hc1858233 : (K28Cubic.c1 : ZMod 858233) ≠ 0 := by decide
theorem hpExp858233 : ¬ 858233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 858233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp858239 : Nat.Prime 858239 := by norm_num
theorem hc1858239 : (K28Cubic.c1 : ZMod 858239) ≠ 0 := by decide
theorem hpExp858239 : ¬ 858239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 858239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp858251 : Nat.Prime 858251 := by norm_num
theorem hc1858251 : (K28Cubic.c1 : ZMod 858251) ≠ 0 := by decide
theorem hpExp858251 : ¬ 858251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 858251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp858259 : Nat.Prime 858259 := by norm_num
theorem hc1858259 : (K28Cubic.c1 : ZMod 858259) ≠ 0 := by decide
theorem hpExp858259 : ¬ 858259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 858259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp858269 : Nat.Prime 858269 := by norm_num
theorem hc1858269 : (K28Cubic.c1 : ZMod 858269) ≠ 0 := by decide
theorem hpExp858269 : ¬ 858269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 858269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp858281 : Nat.Prime 858281 := by norm_num
theorem hc1858281 : (K28Cubic.c1 : ZMod 858281) ≠ 0 := by decide
theorem hpExp858281 : ¬ 858281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 858281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp858293 : Nat.Prime 858293 := by norm_num
theorem hc1858293 : (K28Cubic.c1 : ZMod 858293) ≠ 0 := by decide
theorem hpExp858293 : ¬ 858293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 858293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp858307 : Nat.Prime 858307 := by norm_num
theorem hc1858307 : (K28Cubic.c1 : ZMod 858307) ≠ 0 := by decide
theorem hpExp858307 : ¬ 858307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 858307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp858311 : Nat.Prime 858311 := by norm_num
theorem hc1858311 : (K28Cubic.c1 : ZMod 858311) ≠ 0 := by decide
theorem hpExp858311 : ¬ 858311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 858311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp858317 : Nat.Prime 858317 := by norm_num
theorem hc1858317 : (K28Cubic.c1 : ZMod 858317) ≠ 0 := by decide
theorem hpExp858317 : ¬ 858317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 858317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp858373 : Nat.Prime 858373 := by norm_num
theorem hc1858373 : (K28Cubic.c1 : ZMod 858373) ≠ 0 := by decide
theorem hpExp858373 : ¬ 858373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 858373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp858427 : Nat.Prime 858427 := by norm_num
theorem hc1858427 : (K28Cubic.c1 : ZMod 858427) ≠ 0 := by decide
theorem hpExp858427 : ¬ 858427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 858427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp858433 : Nat.Prime 858433 := by norm_num
theorem hc1858433 : (K28Cubic.c1 : ZMod 858433) ≠ 0 := by decide
theorem hpExp858433 : ¬ 858433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 858433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp858457 : Nat.Prime 858457 := by norm_num
theorem hc1858457 : (K28Cubic.c1 : ZMod 858457) ≠ 0 := by decide
theorem hpExp858457 : ¬ 858457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 858457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp858467 : Nat.Prime 858467 := by norm_num
theorem hc1858467 : (K28Cubic.c1 : ZMod 858467) ≠ 0 := by decide
theorem hpExp858467 : ¬ 858467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 858467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp858479 : Nat.Prime 858479 := by norm_num
theorem hc1858479 : (K28Cubic.c1 : ZMod 858479) ≠ 0 := by decide
theorem hpExp858479 : ¬ 858479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 858479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp858497 : Nat.Prime 858497 := by norm_num
theorem hc1858497 : (K28Cubic.c1 : ZMod 858497) ≠ 0 := by decide
theorem hpExp858497 : ¬ 858497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 858497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp858503 : Nat.Prime 858503 := by norm_num
theorem hc1858503 : (K28Cubic.c1 : ZMod 858503) ≠ 0 := by decide
theorem hpExp858503 : ¬ 858503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 858503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp858563 : Nat.Prime 858563 := by norm_num
theorem hc1858563 : (K28Cubic.c1 : ZMod 858563) ≠ 0 := by decide
theorem hpExp858563 : ¬ 858563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 858563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp858589 : Nat.Prime 858589 := by norm_num
theorem hc1858589 : (K28Cubic.c1 : ZMod 858589) ≠ 0 := by decide
theorem hpExp858589 : ¬ 858589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 858589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp858623 : Nat.Prime 858623 := by norm_num
theorem hc1858623 : (K28Cubic.c1 : ZMod 858623) ≠ 0 := by decide
theorem hpExp858623 : ¬ 858623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 858623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp858631 : Nat.Prime 858631 := by norm_num
theorem hc1858631 : (K28Cubic.c1 : ZMod 858631) ≠ 0 := by decide
theorem hpExp858631 : ¬ 858631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 858631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp858673 : Nat.Prime 858673 := by norm_num
theorem hc1858673 : (K28Cubic.c1 : ZMod 858673) ≠ 0 := by decide
theorem hpExp858673 : ¬ 858673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 858673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp858691 : Nat.Prime 858691 := by norm_num
theorem hc1858691 : (K28Cubic.c1 : ZMod 858691) ≠ 0 := by decide
theorem hpExp858691 : ¬ 858691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 858691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp858709 : Nat.Prime 858709 := by norm_num
theorem hc1858709 : (K28Cubic.c1 : ZMod 858709) ≠ 0 := by decide
theorem hpExp858709 : ¬ 858709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 858709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp858713 : Nat.Prime 858713 := by norm_num
theorem hc1858713 : (K28Cubic.c1 : ZMod 858713) ≠ 0 := by decide
theorem hpExp858713 : ¬ 858713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 858713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp858769 : Nat.Prime 858769 := by norm_num
theorem hc1858769 : (K28Cubic.c1 : ZMod 858769) ≠ 0 := by decide
theorem hpExp858769 : ¬ 858769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 858769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp858821 : Nat.Prime 858821 := by norm_num
theorem hc1858821 : (K28Cubic.c1 : ZMod 858821) ≠ 0 := by decide
theorem hpExp858821 : ¬ 858821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 858821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp858833 : Nat.Prime 858833 := by norm_num
theorem hc1858833 : (K28Cubic.c1 : ZMod 858833) ≠ 0 := by decide
theorem hpExp858833 : ¬ 858833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 858833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp858859 : Nat.Prime 858859 := by norm_num
theorem hc1858859 : (K28Cubic.c1 : ZMod 858859) ≠ 0 := by decide
theorem hpExp858859 : ¬ 858859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 858859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp858899 : Nat.Prime 858899 := by norm_num
theorem hc1858899 : (K28Cubic.c1 : ZMod 858899) ≠ 0 := by decide
theorem hpExp858899 : ¬ 858899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 858899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp858911 : Nat.Prime 858911 := by norm_num
theorem hc1858911 : (K28Cubic.c1 : ZMod 858911) ≠ 0 := by decide
theorem hpExp858911 : ¬ 858911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 858911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp858919 : Nat.Prime 858919 := by norm_num
theorem hc1858919 : (K28Cubic.c1 : ZMod 858919) ≠ 0 := by decide
theorem hpExp858919 : ¬ 858919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 858919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp858943 : Nat.Prime 858943 := by norm_num
theorem hc1858943 : (K28Cubic.c1 : ZMod 858943) ≠ 0 := by decide
theorem hpExp858943 : ¬ 858943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 858943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp858989 : Nat.Prime 858989 := by norm_num
theorem hc1858989 : (K28Cubic.c1 : ZMod 858989) ≠ 0 := by decide
theorem hpExp858989 : ¬ 858989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 858989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp858997 : Nat.Prime 858997 := by norm_num
theorem hc1858997 : (K28Cubic.c1 : ZMod 858997) ≠ 0 := by decide
theorem hpExp858997 : ¬ 858997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 858997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp859003 : Nat.Prime 859003 := by norm_num
theorem hc1859003 : (K28Cubic.c1 : ZMod 859003) ≠ 0 := by decide
theorem hpExp859003 : ¬ 859003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 859003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp859031 : Nat.Prime 859031 := by norm_num
theorem hc1859031 : (K28Cubic.c1 : ZMod 859031) ≠ 0 := by decide
theorem hpExp859031 : ¬ 859031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 859031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp859049 : Nat.Prime 859049 := by norm_num
theorem hc1859049 : (K28Cubic.c1 : ZMod 859049) ≠ 0 := by decide
theorem hpExp859049 : ¬ 859049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 859049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp859051 : Nat.Prime 859051 := by norm_num
theorem hc1859051 : (K28Cubic.c1 : ZMod 859051) ≠ 0 := by decide
theorem hpExp859051 : ¬ 859051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 859051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp859057 : Nat.Prime 859057 := by norm_num
theorem hc1859057 : (K28Cubic.c1 : ZMod 859057) ≠ 0 := by decide
theorem hpExp859057 : ¬ 859057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 859057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block67840

/-- Raw-root certificates 67840 through 68095; original columns are stored explicitly. -/
def cert67840 : Fin 256 → RootCert := ![
  { original := ⟨67857, by norm_num⟩, p := 855727, hp := Block67840.hp855727, r := 790287, t := 834936, hrt := by decide, hc1 := Block67840.hc1855727, hpExp := Block67840.hpExp855727, ht := by decide },
  { original := ⟨67858, by norm_num⟩, p := 855731, hp := Block67840.hp855731, r := 312666, t := 19307, hrt := by decide, hc1 := Block67840.hc1855731, hpExp := Block67840.hpExp855731, ht := by decide },
  { original := ⟨67859, by norm_num⟩, p := 855731, hp := Block67840.hp855731, r := 355318, t := 496913, hrt := by decide, hc1 := Block67840.hc1855731, hpExp := Block67840.hpExp855731, ht := by decide },
  { original := ⟨67860, by norm_num⟩, p := 855731, hp := Block67840.hp855731, r := 362529, t := 339511, hrt := by decide, hc1 := Block67840.hc1855731, hpExp := Block67840.hpExp855731, ht := by decide },
  { original := ⟨67861, by norm_num⟩, p := 855733, hp := Block67840.hp855733, r := 45648, t := 239710, hrt := by decide, hc1 := Block67840.hc1855733, hpExp := Block67840.hpExp855733, ht := by decide },
  { original := ⟨67862, by norm_num⟩, p := 855737, hp := Block67840.hp855737, r := 192999, t := 109731, hrt := by decide, hc1 := Block67840.hc1855737, hpExp := Block67840.hpExp855737, ht := by decide },
  { original := ⟨67863, by norm_num⟩, p := 855737, hp := Block67840.hp855737, r := 470731, t := 683408, hrt := by decide, hc1 := Block67840.hc1855737, hpExp := Block67840.hpExp855737, ht := by decide },
  { original := ⟨67864, by norm_num⟩, p := 855737, hp := Block67840.hp855737, r := 702173, t := 62598, hrt := by decide, hc1 := Block67840.hc1855737, hpExp := Block67840.hpExp855737, ht := by decide },
  { original := ⟨67865, by norm_num⟩, p := 855739, hp := Block67840.hp855739, r := 13465, t := 656221, hrt := by decide, hc1 := Block67840.hc1855739, hpExp := Block67840.hpExp855739, ht := by decide },
  { original := ⟨67866, by norm_num⟩, p := 855739, hp := Block67840.hp855739, r := 349166, t := 257670, hrt := by decide, hc1 := Block67840.hc1855739, hpExp := Block67840.hpExp855739, ht := by decide },
  { original := ⟨67867, by norm_num⟩, p := 855739, hp := Block67840.hp855739, r := 702542, t := 797587, hrt := by decide, hc1 := Block67840.hc1855739, hpExp := Block67840.hpExp855739, ht := by decide },
  { original := ⟨67868, by norm_num⟩, p := 855781, hp := Block67840.hp855781, r := 196774, t := 130387, hrt := by decide, hc1 := Block67840.hc1855781, hpExp := Block67840.hpExp855781, ht := by decide },
  { original := ⟨67869, by norm_num⟩, p := 855781, hp := Block67840.hp855781, r := 329110, t := 211336, hrt := by decide, hc1 := Block67840.hc1855781, hpExp := Block67840.hpExp855781, ht := by decide },
  { original := ⟨67870, by norm_num⟩, p := 855781, hp := Block67840.hp855781, r := 641035, t := 514058, hrt := by decide, hc1 := Block67840.hc1855781, hpExp := Block67840.hpExp855781, ht := by decide },
  { original := ⟨67871, by norm_num⟩, p := 855787, hp := Block67840.hp855787, r := 15483, t := 205750, hrt := by decide, hc1 := Block67840.hc1855787, hpExp := Block67840.hpExp855787, ht := by decide },
  { original := ⟨67872, by norm_num⟩, p := 855821, hp := Block67840.hp855821, r := 506788, t := 655476, hrt := by decide, hc1 := Block67840.hc1855821, hpExp := Block67840.hpExp855821, ht := by decide },
  { original := ⟨67873, by norm_num⟩, p := 855857, hp := Block67840.hp855857, r := 750884, t := 751368, hrt := by decide, hc1 := Block67840.hc1855857, hpExp := Block67840.hpExp855857, ht := by decide },
  { original := ⟨67874, by norm_num⟩, p := 855863, hp := Block67840.hp855863, r := 30621, t := 218942, hrt := by decide, hc1 := Block67840.hc1855863, hpExp := Block67840.hpExp855863, ht := by decide },
  { original := ⟨67875, by norm_num⟩, p := 855901, hp := Block67840.hp855901, r := 46300, t := 384905, hrt := by decide, hc1 := Block67840.hc1855901, hpExp := Block67840.hpExp855901, ht := by decide },
  { original := ⟨67876, by norm_num⟩, p := 855901, hp := Block67840.hp855901, r := 124544, t := 56589, hrt := by decide, hc1 := Block67840.hc1855901, hpExp := Block67840.hpExp855901, ht := by decide },
  { original := ⟨67877, by norm_num⟩, p := 855901, hp := Block67840.hp855901, r := 615612, t := 414407, hrt := by decide, hc1 := Block67840.hc1855901, hpExp := Block67840.hpExp855901, ht := by decide },
  { original := ⟨67878, by norm_num⟩, p := 855919, hp := Block67840.hp855919, r := 816756, t := 787240, hrt := by decide, hc1 := Block67840.hc1855919, hpExp := Block67840.hpExp855919, ht := by decide },
  { original := ⟨67879, by norm_num⟩, p := 855923, hp := Block67840.hp855923, r := 69592, t := 260768, hrt := by decide, hc1 := Block67840.hc1855923, hpExp := Block67840.hpExp855923, ht := by decide },
  { original := ⟨67880, by norm_num⟩, p := 855937, hp := Block67840.hp855937, r := 69011, t := 430795, hrt := by decide, hc1 := Block67840.hc1855937, hpExp := Block67840.hpExp855937, ht := by decide },
  { original := ⟨67881, by norm_num⟩, p := 855983, hp := Block67840.hp855983, r := 547845, t := 455822, hrt := by decide, hc1 := Block67840.hc1855983, hpExp := Block67840.hpExp855983, ht := by decide },
  { original := ⟨67882, by norm_num⟩, p := 855989, hp := Block67840.hp855989, r := 746066, t := 711192, hrt := by decide, hc1 := Block67840.hc1855989, hpExp := Block67840.hpExp855989, ht := by decide },
  { original := ⟨67883, by norm_num⟩, p := 855997, hp := Block67840.hp855997, r := 600615, t := 158649, hrt := by decide, hc1 := Block67840.hc1855997, hpExp := Block67840.hpExp855997, ht := by decide },
  { original := ⟨67884, by norm_num⟩, p := 856021, hp := Block67840.hp856021, r := 450173, t := 800021, hrt := by decide, hc1 := Block67840.hc1856021, hpExp := Block67840.hpExp856021, ht := by decide },
  { original := ⟨67885, by norm_num⟩, p := 856061, hp := Block67840.hp856061, r := 601102, t := 700790, hrt := by decide, hc1 := Block67840.hc1856061, hpExp := Block67840.hpExp856061, ht := by decide },
  { original := ⟨67886, by norm_num⟩, p := 856111, hp := Block67840.hp856111, r := 382577, t := 408860, hrt := by decide, hc1 := Block67840.hc1856111, hpExp := Block67840.hpExp856111, ht := by decide },
  { original := ⟨67887, by norm_num⟩, p := 856117, hp := Block67840.hp856117, r := 3238, t := 540867, hrt := by decide, hc1 := Block67840.hc1856117, hpExp := Block67840.hpExp856117, ht := by decide },
  { original := ⟨67888, by norm_num⟩, p := 856117, hp := Block67840.hp856117, r := 136543, t := 148991, hrt := by decide, hc1 := Block67840.hc1856117, hpExp := Block67840.hpExp856117, ht := by decide },
  { original := ⟨67889, by norm_num⟩, p := 856117, hp := Block67840.hp856117, r := 441328, t := 166259, hrt := by decide, hc1 := Block67840.hc1856117, hpExp := Block67840.hpExp856117, ht := by decide },
  { original := ⟨67890, by norm_num⟩, p := 856133, hp := Block67840.hp856133, r := 109858, t := 167078, hrt := by decide, hc1 := Block67840.hc1856133, hpExp := Block67840.hpExp856133, ht := by decide },
  { original := ⟨67891, by norm_num⟩, p := 856133, hp := Block67840.hp856133, r := 600969, t := 186555, hrt := by decide, hc1 := Block67840.hc1856133, hpExp := Block67840.hpExp856133, ht := by decide },
  { original := ⟨67892, by norm_num⟩, p := 856133, hp := Block67840.hp856133, r := 725069, t := 502500, hrt := by decide, hc1 := Block67840.hc1856133, hpExp := Block67840.hpExp856133, ht := by decide },
  { original := ⟨67893, by norm_num⟩, p := 856139, hp := Block67840.hp856139, r := 432251, t := 366751, hrt := by decide, hc1 := Block67840.hc1856139, hpExp := Block67840.hpExp856139, ht := by decide },
  { original := ⟨67894, by norm_num⟩, p := 856147, hp := Block67840.hp856147, r := 656019, t := 239652, hrt := by decide, hc1 := Block67840.hc1856147, hpExp := Block67840.hpExp856147, ht := by decide },
  { original := ⟨67895, by norm_num⟩, p := 856153, hp := Block67840.hp856153, r := 531116, t := 456306, hrt := by decide, hc1 := Block67840.hc1856153, hpExp := Block67840.hpExp856153, ht := by decide },
  { original := ⟨67896, by norm_num⟩, p := 856169, hp := Block67840.hp856169, r := 184612, t := 123745, hrt := by decide, hc1 := Block67840.hc1856169, hpExp := Block67840.hpExp856169, ht := by decide },
  { original := ⟨67897, by norm_num⟩, p := 856169, hp := Block67840.hp856169, r := 336357, t := 824306, hrt := by decide, hc1 := Block67840.hc1856169, hpExp := Block67840.hpExp856169, ht := by decide },
  { original := ⟨67898, by norm_num⟩, p := 856169, hp := Block67840.hp856169, r := 838734, t := 764287, hrt := by decide, hc1 := Block67840.hc1856169, hpExp := Block67840.hpExp856169, ht := by decide },
  { original := ⟨67899, by norm_num⟩, p := 856181, hp := Block67840.hp856181, r := 477064, t := 163244, hrt := by decide, hc1 := Block67840.hc1856181, hpExp := Block67840.hpExp856181, ht := by decide },
  { original := ⟨67900, by norm_num⟩, p := 856187, hp := Block67840.hp856187, r := 215498, t := 603832, hrt := by decide, hc1 := Block67840.hc1856187, hpExp := Block67840.hpExp856187, ht := by decide },
  { original := ⟨67901, by norm_num⟩, p := 856213, hp := Block67840.hp856213, r := 326719, t := 692863, hrt := by decide, hc1 := Block67840.hc1856213, hpExp := Block67840.hpExp856213, ht := by decide },
  { original := ⟨67902, by norm_num⟩, p := 856237, hp := Block67840.hp856237, r := 437049, t := 755436, hrt := by decide, hc1 := Block67840.hc1856237, hpExp := Block67840.hpExp856237, ht := by decide },
  { original := ⟨67903, by norm_num⟩, p := 856249, hp := Block67840.hp856249, r := 315313, t := 535164, hrt := by decide, hc1 := Block67840.hc1856249, hpExp := Block67840.hpExp856249, ht := by decide },
  { original := ⟨67904, by norm_num⟩, p := 856249, hp := Block67840.hp856249, r := 607783, t := 76907, hrt := by decide, hc1 := Block67840.hc1856249, hpExp := Block67840.hpExp856249, ht := by decide },
  { original := ⟨67905, by norm_num⟩, p := 856249, hp := Block67840.hp856249, r := 838168, t := 244178, hrt := by decide, hc1 := Block67840.hc1856249, hpExp := Block67840.hpExp856249, ht := by decide },
  { original := ⟨67906, by norm_num⟩, p := 856279, hp := Block67840.hp856279, r := 80299, t := 121943, hrt := by decide, hc1 := Block67840.hc1856279, hpExp := Block67840.hpExp856279, ht := by decide },
  { original := ⟨67907, by norm_num⟩, p := 856301, hp := Block67840.hp856301, r := 307997, t := 106277, hrt := by decide, hc1 := Block67840.hc1856301, hpExp := Block67840.hpExp856301, ht := by decide },
  { original := ⟨67908, by norm_num⟩, p := 856309, hp := Block67840.hp856309, r := 383803, t := 541133, hrt := by decide, hc1 := Block67840.hc1856309, hpExp := Block67840.hpExp856309, ht := by decide },
  { original := ⟨67909, by norm_num⟩, p := 856333, hp := Block67840.hp856333, r := 130854, t := 588204, hrt := by decide, hc1 := Block67840.hc1856333, hpExp := Block67840.hpExp856333, ht := by decide },
  { original := ⟨67910, by norm_num⟩, p := 856333, hp := Block67840.hp856333, r := 225518, t := 26926, hrt := by decide, hc1 := Block67840.hc1856333, hpExp := Block67840.hpExp856333, ht := by decide },
  { original := ⟨67911, by norm_num⟩, p := 856333, hp := Block67840.hp856333, r := 348071, t := 241203, hrt := by decide, hc1 := Block67840.hc1856333, hpExp := Block67840.hpExp856333, ht := by decide },
  { original := ⟨67912, by norm_num⟩, p := 856351, hp := Block67840.hp856351, r := 732598, t := 186999, hrt := by decide, hc1 := Block67840.hc1856351, hpExp := Block67840.hpExp856351, ht := by decide },
  { original := ⟨67913, by norm_num⟩, p := 856369, hp := Block67840.hp856369, r := 479592, t := 775666, hrt := by decide, hc1 := Block67840.hc1856369, hpExp := Block67840.hpExp856369, ht := by decide },
  { original := ⟨67914, by norm_num⟩, p := 856381, hp := Block67840.hp856381, r := 601629, t := 808411, hrt := by decide, hc1 := Block67840.hc1856381, hpExp := Block67840.hpExp856381, ht := by decide },
  { original := ⟨67915, by norm_num⟩, p := 856381, hp := Block67840.hp856381, r := 608008, t := 622829, hrt := by decide, hc1 := Block67840.hc1856381, hpExp := Block67840.hpExp856381, ht := by decide },
  { original := ⟨67916, by norm_num⟩, p := 856381, hp := Block67840.hp856381, r := 745759, t := 281522, hrt := by decide, hc1 := Block67840.hc1856381, hpExp := Block67840.hpExp856381, ht := by decide },
  { original := ⟨67917, by norm_num⟩, p := 856391, hp := Block67840.hp856391, r := 407345, t := 568458, hrt := by decide, hc1 := Block67840.hc1856391, hpExp := Block67840.hpExp856391, ht := by decide },
  { original := ⟨67918, by norm_num⟩, p := 856393, hp := Block67840.hp856393, r := 637931, t := 271053, hrt := by decide, hc1 := Block67840.hc1856393, hpExp := Block67840.hpExp856393, ht := by decide },
  { original := ⟨67919, by norm_num⟩, p := 856417, hp := Block67840.hp856417, r := 523684, t := 546241, hrt := by decide, hc1 := Block67840.hc1856417, hpExp := Block67840.hpExp856417, ht := by decide },
  { original := ⟨67920, by norm_num⟩, p := 856421, hp := Block67840.hp856421, r := 733223, t := 556130, hrt := by decide, hc1 := Block67840.hc1856421, hpExp := Block67840.hpExp856421, ht := by decide },
  { original := ⟨67921, by norm_num⟩, p := 856441, hp := Block67840.hp856441, r := 144139, t := 469476, hrt := by decide, hc1 := Block67840.hc1856441, hpExp := Block67840.hpExp856441, ht := by decide },
  { original := ⟨67922, by norm_num⟩, p := 856459, hp := Block67840.hp856459, r := 589080, t := 594947, hrt := by decide, hc1 := Block67840.hc1856459, hpExp := Block67840.hpExp856459, ht := by decide },
  { original := ⟨67923, by norm_num⟩, p := 856469, hp := Block67840.hp856469, r := 305865, t := 118195, hrt := by decide, hc1 := Block67840.hc1856469, hpExp := Block67840.hpExp856469, ht := by decide },
  { original := ⟨67924, by norm_num⟩, p := 856483, hp := Block67840.hp856483, r := 170777, t := 235550, hrt := by decide, hc1 := Block67840.hc1856483, hpExp := Block67840.hpExp856483, ht := by decide },
  { original := ⟨67925, by norm_num⟩, p := 856487, hp := Block67840.hp856487, r := 13869, t := 619234, hrt := by decide, hc1 := Block67840.hc1856487, hpExp := Block67840.hpExp856487, ht := by decide },
  { original := ⟨67926, by norm_num⟩, p := 856529, hp := Block67840.hp856529, r := 741602, t := 462590, hrt := by decide, hc1 := Block67840.hc1856529, hpExp := Block67840.hpExp856529, ht := by decide },
  { original := ⟨67927, by norm_num⟩, p := 856547, hp := Block67840.hp856547, r := 296182, t := 247720, hrt := by decide, hc1 := Block67840.hc1856547, hpExp := Block67840.hpExp856547, ht := by decide },
  { original := ⟨67928, by norm_num⟩, p := 856549, hp := Block67840.hp856549, r := 198464, t := 280265, hrt := by decide, hc1 := Block67840.hc1856549, hpExp := Block67840.hpExp856549, ht := by decide },
  { original := ⟨67929, by norm_num⟩, p := 856549, hp := Block67840.hp856549, r := 491548, t := 383747, hrt := by decide, hc1 := Block67840.hc1856549, hpExp := Block67840.hpExp856549, ht := by decide },
  { original := ⟨67930, by norm_num⟩, p := 856549, hp := Block67840.hp856549, r := 574900, t := 192537, hrt := by decide, hc1 := Block67840.hc1856549, hpExp := Block67840.hpExp856549, ht := by decide },
  { original := ⟨67931, by norm_num⟩, p := 856553, hp := Block67840.hp856553, r := 270197, t := 633526, hrt := by decide, hc1 := Block67840.hc1856553, hpExp := Block67840.hpExp856553, ht := by decide },
  { original := ⟨67932, by norm_num⟩, p := 856571, hp := Block67840.hp856571, r := 39591, t := 507295, hrt := by decide, hc1 := Block67840.hc1856571, hpExp := Block67840.hpExp856571, ht := by decide },
  { original := ⟨67933, by norm_num⟩, p := 856649, hp := Block67840.hp856649, r := 275996, t := 401688, hrt := by decide, hc1 := Block67840.hc1856649, hpExp := Block67840.hpExp856649, ht := by decide },
  { original := ⟨67934, by norm_num⟩, p := 856697, hp := Block67840.hp856697, r := 234394, t := 445478, hrt := by decide, hc1 := Block67840.hc1856697, hpExp := Block67840.hpExp856697, ht := by decide },
  { original := ⟨67935, by norm_num⟩, p := 856699, hp := Block67840.hp856699, r := 371942, t := 771663, hrt := by decide, hc1 := Block67840.hc1856699, hpExp := Block67840.hpExp856699, ht := by decide },
  { original := ⟨67936, by norm_num⟩, p := 856699, hp := Block67840.hp856699, r := 626903, t := 798501, hrt := by decide, hc1 := Block67840.hc1856699, hpExp := Block67840.hpExp856699, ht := by decide },
  { original := ⟨67937, by norm_num⟩, p := 856699, hp := Block67840.hp856699, r := 827109, t := 143234, hrt := by decide, hc1 := Block67840.hc1856699, hpExp := Block67840.hpExp856699, ht := by decide },
  { original := ⟨67938, by norm_num⟩, p := 856711, hp := Block67840.hp856711, r := 360860, t := 221789, hrt := by decide, hc1 := Block67840.hc1856711, hpExp := Block67840.hpExp856711, ht := by decide },
  { original := ⟨67939, by norm_num⟩, p := 856717, hp := Block67840.hp856717, r := 81627, t := 358161, hrt := by decide, hc1 := Block67840.hc1856717, hpExp := Block67840.hpExp856717, ht := by decide },
  { original := ⟨67940, by norm_num⟩, p := 856717, hp := Block67840.hp856717, r := 185810, t := 537878, hrt := by decide, hc1 := Block67840.hc1856717, hpExp := Block67840.hpExp856717, ht := by decide },
  { original := ⟨67941, by norm_num⟩, p := 856717, hp := Block67840.hp856717, r := 321710, t := 817395, hrt := by decide, hc1 := Block67840.hc1856717, hpExp := Block67840.hpExp856717, ht := by decide },
  { original := ⟨67942, by norm_num⟩, p := 856721, hp := Block67840.hp856721, r := 177038, t := 586696, hrt := by decide, hc1 := Block67840.hc1856721, hpExp := Block67840.hpExp856721, ht := by decide },
  { original := ⟨67943, by norm_num⟩, p := 856759, hp := Block67840.hp856759, r := 787702, t := 365644, hrt := by decide, hc1 := Block67840.hc1856759, hpExp := Block67840.hpExp856759, ht := by decide },
  { original := ⟨67944, by norm_num⟩, p := 856787, hp := Block67840.hp856787, r := 265671, t := 84897, hrt := by decide, hc1 := Block67840.hc1856787, hpExp := Block67840.hpExp856787, ht := by decide },
  { original := ⟨67945, by norm_num⟩, p := 856787, hp := Block67840.hp856787, r := 484350, t := 492857, hrt := by decide, hc1 := Block67840.hc1856787, hpExp := Block67840.hpExp856787, ht := by decide },
  { original := ⟨67946, by norm_num⟩, p := 856787, hp := Block67840.hp856787, r := 579516, t := 279033, hrt := by decide, hc1 := Block67840.hc1856787, hpExp := Block67840.hpExp856787, ht := by decide },
  { original := ⟨67947, by norm_num⟩, p := 856789, hp := Block67840.hp856789, r := 281851, t := 514747, hrt := by decide, hc1 := Block67840.hc1856789, hpExp := Block67840.hpExp856789, ht := by decide },
  { original := ⟨67948, by norm_num⟩, p := 856799, hp := Block67840.hp856799, r := 304411, t := 684944, hrt := by decide, hc1 := Block67840.hc1856799, hpExp := Block67840.hpExp856799, ht := by decide },
  { original := ⟨67949, by norm_num⟩, p := 856811, hp := Block67840.hp856811, r := 675529, t := 414398, hrt := by decide, hc1 := Block67840.hc1856811, hpExp := Block67840.hpExp856811, ht := by decide },
  { original := ⟨67950, by norm_num⟩, p := 856831, hp := Block67840.hp856831, r := 194171, t := 400928, hrt := by decide, hc1 := Block67840.hc1856831, hpExp := Block67840.hpExp856831, ht := by decide },
  { original := ⟨67951, by norm_num⟩, p := 856841, hp := Block67840.hp856841, r := 402993, t := 188170, hrt := by decide, hc1 := Block67840.hc1856841, hpExp := Block67840.hpExp856841, ht := by decide },
  { original := ⟨67952, by norm_num⟩, p := 856847, hp := Block67840.hp856847, r := 626761, t := 632525, hrt := by decide, hc1 := Block67840.hc1856847, hpExp := Block67840.hpExp856847, ht := by decide },
  { original := ⟨67953, by norm_num⟩, p := 856897, hp := Block67840.hp856897, r := 289085, t := 689082, hrt := by decide, hc1 := Block67840.hc1856897, hpExp := Block67840.hpExp856897, ht := by decide },
  { original := ⟨67954, by norm_num⟩, p := 856897, hp := Block67840.hp856897, r := 522475, t := 212524, hrt := by decide, hc1 := Block67840.hc1856897, hpExp := Block67840.hpExp856897, ht := by decide },
  { original := ⟨67955, by norm_num⟩, p := 856897, hp := Block67840.hp856897, r := 656339, t := 812188, hrt := by decide, hc1 := Block67840.hc1856897, hpExp := Block67840.hpExp856897, ht := by decide },
  { original := ⟨67956, by norm_num⟩, p := 856901, hp := Block67840.hp856901, r := 712518, t := 46376, hrt := by decide, hc1 := Block67840.hc1856901, hpExp := Block67840.hpExp856901, ht := by decide },
  { original := ⟨67957, by norm_num⟩, p := 856909, hp := Block67840.hp856909, r := 168564, t := 602235, hrt := by decide, hc1 := Block67840.hc1856909, hpExp := Block67840.hpExp856909, ht := by decide },
  { original := ⟨67958, by norm_num⟩, p := 856943, hp := Block67840.hp856943, r := 807040, t := 808915, hrt := by decide, hc1 := Block67840.hc1856943, hpExp := Block67840.hpExp856943, ht := by decide },
  { original := ⟨67959, by norm_num⟩, p := 856949, hp := Block67840.hp856949, r := 551660, t := 40048, hrt := by decide, hc1 := Block67840.hc1856949, hpExp := Block67840.hpExp856949, ht := by decide },
  { original := ⟨67960, by norm_num⟩, p := 856969, hp := Block67840.hp856969, r := 325603, t := 305534, hrt := by decide, hc1 := Block67840.hc1856969, hpExp := Block67840.hpExp856969, ht := by decide },
  { original := ⟨67961, by norm_num⟩, p := 856993, hp := Block67840.hp856993, r := 452298, t := 83294, hrt := by decide, hc1 := Block67840.hc1856993, hpExp := Block67840.hpExp856993, ht := by decide },
  { original := ⟨67962, by norm_num⟩, p := 857009, hp := Block67840.hp857009, r := 575065, t := 424548, hrt := by decide, hc1 := Block67840.hc1857009, hpExp := Block67840.hpExp857009, ht := by decide },
  { original := ⟨67963, by norm_num⟩, p := 857027, hp := Block67840.hp857027, r := 609469, t := 684208, hrt := by decide, hc1 := Block67840.hc1857027, hpExp := Block67840.hpExp857027, ht := by decide },
  { original := ⟨67964, by norm_num⟩, p := 857039, hp := Block67840.hp857039, r := 88430, t := 494807, hrt := by decide, hc1 := Block67840.hc1857039, hpExp := Block67840.hpExp857039, ht := by decide },
  { original := ⟨67965, by norm_num⟩, p := 857039, hp := Block67840.hp857039, r := 518617, t := 613144, hrt := by decide, hc1 := Block67840.hc1857039, hpExp := Block67840.hpExp857039, ht := by decide },
  { original := ⟨67966, by norm_num⟩, p := 857039, hp := Block67840.hp857039, r := 734612, t := 606127, hrt := by decide, hc1 := Block67840.hc1857039, hpExp := Block67840.hpExp857039, ht := by decide },
  { original := ⟨67967, by norm_num⟩, p := 857047, hp := Block67840.hp857047, r := 213384, t := 677641, hrt := by decide, hc1 := Block67840.hc1857047, hpExp := Block67840.hpExp857047, ht := by decide },
  { original := ⟨67968, by norm_num⟩, p := 857069, hp := Block67840.hp857069, r := 185129, t := 45540, hrt := by decide, hc1 := Block67840.hc1857069, hpExp := Block67840.hpExp857069, ht := by decide },
  { original := ⟨67969, by norm_num⟩, p := 857083, hp := Block67840.hp857083, r := 696404, t := 101080, hrt := by decide, hc1 := Block67840.hc1857083, hpExp := Block67840.hpExp857083, ht := by decide },
  { original := ⟨67970, by norm_num⟩, p := 857099, hp := Block67840.hp857099, r := 32924, t := 197498, hrt := by decide, hc1 := Block67840.hc1857099, hpExp := Block67840.hpExp857099, ht := by decide },
  { original := ⟨67971, by norm_num⟩, p := 857107, hp := Block67840.hp857107, r := 322579, t := 312994, hrt := by decide, hc1 := Block67840.hc1857107, hpExp := Block67840.hpExp857107, ht := by decide },
  { original := ⟨67972, by norm_num⟩, p := 857137, hp := Block67840.hp857137, r := 173423, t := 143543, hrt := by decide, hc1 := Block67840.hc1857137, hpExp := Block67840.hpExp857137, ht := by decide },
  { original := ⟨67973, by norm_num⟩, p := 857161, hp := Block67840.hp857161, r := 409827, t := 259228, hrt := by decide, hc1 := Block67840.hc1857161, hpExp := Block67840.hpExp857161, ht := by decide },
  { original := ⟨67974, by norm_num⟩, p := 857167, hp := Block67840.hp857167, r := 117492, t := 803725, hrt := by decide, hc1 := Block67840.hc1857167, hpExp := Block67840.hpExp857167, ht := by decide },
  { original := ⟨67975, by norm_num⟩, p := 857201, hp := Block67840.hp857201, r := 123399, t := 42681, hrt := by decide, hc1 := Block67840.hc1857201, hpExp := Block67840.hpExp857201, ht := by decide },
  { original := ⟨67976, by norm_num⟩, p := 857249, hp := Block67840.hp857249, r := 655394, t := 164916, hrt := by decide, hc1 := Block67840.hc1857249, hpExp := Block67840.hpExp857249, ht := by decide },
  { original := ⟨67977, by norm_num⟩, p := 857273, hp := Block67840.hp857273, r := 835278, t := 66752, hrt := by decide, hc1 := Block67840.hc1857273, hpExp := Block67840.hpExp857273, ht := by decide },
  { original := ⟨67978, by norm_num⟩, p := 857281, hp := Block67840.hp857281, r := 776447, t := 553328, hrt := by decide, hc1 := Block67840.hc1857281, hpExp := Block67840.hpExp857281, ht := by decide },
  { original := ⟨67979, by norm_num⟩, p := 857287, hp := Block67840.hp857287, r := 575268, t := 424873, hrt := by decide, hc1 := Block67840.hc1857287, hpExp := Block67840.hpExp857287, ht := by decide },
  { original := ⟨67980, by norm_num⟩, p := 857309, hp := Block67840.hp857309, r := 724256, t := 3930, hrt := by decide, hc1 := Block67840.hc1857309, hpExp := Block67840.hpExp857309, ht := by decide },
  { original := ⟨67981, by norm_num⟩, p := 857333, hp := Block67840.hp857333, r := 408738, t := 643197, hrt := by decide, hc1 := Block67840.hc1857333, hpExp := Block67840.hpExp857333, ht := by decide },
  { original := ⟨67982, by norm_num⟩, p := 857333, hp := Block67840.hp857333, r := 443308, t := 522562, hrt := by decide, hc1 := Block67840.hc1857333, hpExp := Block67840.hpExp857333, ht := by decide },
  { original := ⟨67983, by norm_num⟩, p := 857333, hp := Block67840.hp857333, r := 780049, t := 548907, hrt := by decide, hc1 := Block67840.hc1857333, hpExp := Block67840.hpExp857333, ht := by decide },
  { original := ⟨67984, by norm_num⟩, p := 857341, hp := Block67840.hp857341, r := 93565, t := 50500, hrt := by decide, hc1 := Block67840.hc1857341, hpExp := Block67840.hpExp857341, ht := by decide },
  { original := ⟨67985, by norm_num⟩, p := 857357, hp := Block67840.hp857357, r := 281869, t := 565750, hrt := by decide, hc1 := Block67840.hc1857357, hpExp := Block67840.hpExp857357, ht := by decide },
  { original := ⟨67986, by norm_num⟩, p := 857407, hp := Block67840.hp857407, r := 521407, t := 832315, hrt := by decide, hc1 := Block67840.hc1857407, hpExp := Block67840.hpExp857407, ht := by decide },
  { original := ⟨67987, by norm_num⟩, p := 857411, hp := Block67840.hp857411, r := 554338, t := 778817, hrt := by decide, hc1 := Block67840.hc1857411, hpExp := Block67840.hpExp857411, ht := by decide },
  { original := ⟨67988, by norm_num⟩, p := 857459, hp := Block67840.hp857459, r := 52583, t := 650304, hrt := by decide, hc1 := Block67840.hc1857459, hpExp := Block67840.hpExp857459, ht := by decide },
  { original := ⟨67989, by norm_num⟩, p := 857459, hp := Block67840.hp857459, r := 544557, t := 176985, hrt := by decide, hc1 := Block67840.hc1857459, hpExp := Block67840.hpExp857459, ht := by decide },
  { original := ⟨67990, by norm_num⟩, p := 857459, hp := Block67840.hp857459, r := 821687, t := 30170, hrt := by decide, hc1 := Block67840.hc1857459, hpExp := Block67840.hpExp857459, ht := by decide },
  { original := ⟨67991, by norm_num⟩, p := 857471, hp := Block67840.hp857471, r := 533861, t := 788801, hrt := by decide, hc1 := Block67840.hc1857471, hpExp := Block67840.hpExp857471, ht := by decide },
  { original := ⟨67992, by norm_num⟩, p := 857513, hp := Block67840.hp857513, r := 791678, t := 474536, hrt := by decide, hc1 := Block67840.hc1857513, hpExp := Block67840.hpExp857513, ht := by decide },
  { original := ⟨67993, by norm_num⟩, p := 857539, hp := Block67840.hp857539, r := 627473, t := 516836, hrt := by decide, hc1 := Block67840.hc1857539, hpExp := Block67840.hpExp857539, ht := by decide },
  { original := ⟨67994, by norm_num⟩, p := 857551, hp := Block67840.hp857551, r := 695848, t := 786208, hrt := by decide, hc1 := Block67840.hc1857551, hpExp := Block67840.hpExp857551, ht := by decide },
  { original := ⟨67995, by norm_num⟩, p := 857569, hp := Block67840.hp857569, r := 175282, t := 622228, hrt := by decide, hc1 := Block67840.hc1857569, hpExp := Block67840.hpExp857569, ht := by decide },
  { original := ⟨67996, by norm_num⟩, p := 857573, hp := Block67840.hp857573, r := 691708, t := 154298, hrt := by decide, hc1 := Block67840.hc1857573, hpExp := Block67840.hpExp857573, ht := by decide },
  { original := ⟨67997, by norm_num⟩, p := 857581, hp := Block67840.hp857581, r := 72377, t := 814134, hrt := by decide, hc1 := Block67840.hc1857581, hpExp := Block67840.hpExp857581, ht := by decide },
  { original := ⟨67998, by norm_num⟩, p := 857653, hp := Block67840.hp857653, r := 74601, t := 187613, hrt := by decide, hc1 := Block67840.hc1857653, hpExp := Block67840.hpExp857653, ht := by decide },
  { original := ⟨67999, by norm_num⟩, p := 857653, hp := Block67840.hp857653, r := 98048, t := 766442, hrt := by decide, hc1 := Block67840.hc1857653, hpExp := Block67840.hpExp857653, ht := by decide },
  { original := ⟨68000, by norm_num⟩, p := 857653, hp := Block67840.hp857653, r := 621777, t := 761251, hrt := by decide, hc1 := Block67840.hc1857653, hpExp := Block67840.hpExp857653, ht := by decide },
  { original := ⟨68001, by norm_num⟩, p := 857671, hp := Block67840.hp857671, r := 267198, t := 372996, hrt := by decide, hc1 := Block67840.hc1857671, hpExp := Block67840.hpExp857671, ht := by decide },
  { original := ⟨68002, by norm_num⟩, p := 857671, hp := Block67840.hp857671, r := 405185, t := 393576, hrt := by decide, hc1 := Block67840.hc1857671, hpExp := Block67840.hpExp857671, ht := by decide },
  { original := ⟨68003, by norm_num⟩, p := 857671, hp := Block67840.hp857671, r := 462062, t := 91099, hrt := by decide, hc1 := Block67840.hc1857671, hpExp := Block67840.hpExp857671, ht := by decide },
  { original := ⟨68004, by norm_num⟩, p := 857687, hp := Block67840.hp857687, r := 136178, t := 765796, hrt := by decide, hc1 := Block67840.hc1857687, hpExp := Block67840.hpExp857687, ht := by decide },
  { original := ⟨68005, by norm_num⟩, p := 857687, hp := Block67840.hp857687, r := 650517, t := 784633, hrt := by decide, hc1 := Block67840.hc1857687, hpExp := Block67840.hpExp857687, ht := by decide },
  { original := ⟨68006, by norm_num⟩, p := 857687, hp := Block67840.hp857687, r := 741699, t := 164945, hrt := by decide, hc1 := Block67840.hc1857687, hpExp := Block67840.hpExp857687, ht := by decide },
  { original := ⟨68007, by norm_num⟩, p := 857711, hp := Block67840.hp857711, r := 809893, t := 296577, hrt := by decide, hc1 := Block67840.hc1857711, hpExp := Block67840.hpExp857711, ht := by decide },
  { original := ⟨68008, by norm_num⟩, p := 857713, hp := Block67840.hp857713, r := 243290, t := 175006, hrt := by decide, hc1 := Block67840.hc1857713, hpExp := Block67840.hpExp857713, ht := by decide },
  { original := ⟨68009, by norm_num⟩, p := 857713, hp := Block67840.hp857713, r := 734104, t := 471126, hrt := by decide, hc1 := Block67840.hc1857713, hpExp := Block67840.hpExp857713, ht := by decide },
  { original := ⟨68010, by norm_num⟩, p := 857713, hp := Block67840.hp857713, r := 828035, t := 211581, hrt := by decide, hc1 := Block67840.hc1857713, hpExp := Block67840.hpExp857713, ht := by decide },
  { original := ⟨68011, by norm_num⟩, p := 857723, hp := Block67840.hp857723, r := 241430, t := 190937, hrt := by decide, hc1 := Block67840.hc1857723, hpExp := Block67840.hpExp857723, ht := by decide },
  { original := ⟨68012, by norm_num⟩, p := 857741, hp := Block67840.hp857741, r := 492037, t := 462975, hrt := by decide, hc1 := Block67840.hc1857741, hpExp := Block67840.hpExp857741, ht := by decide },
  { original := ⟨68013, by norm_num⟩, p := 857743, hp := Block67840.hp857743, r := 50597, t := 141730, hrt := by decide, hc1 := Block67840.hc1857743, hpExp := Block67840.hpExp857743, ht := by decide },
  { original := ⟨68014, by norm_num⟩, p := 857749, hp := Block67840.hp857749, r := 780473, t := 741348, hrt := by decide, hc1 := Block67840.hc1857749, hpExp := Block67840.hpExp857749, ht := by decide },
  { original := ⟨68015, by norm_num⟩, p := 857827, hp := Block67840.hp857827, r := 743445, t := 672816, hrt := by decide, hc1 := Block67840.hc1857827, hpExp := Block67840.hpExp857827, ht := by decide },
  { original := ⟨68016, by norm_num⟩, p := 857839, hp := Block67840.hp857839, r := 86432, t := 243589, hrt := by decide, hc1 := Block67840.hc1857839, hpExp := Block67840.hpExp857839, ht := by decide },
  { original := ⟨68017, by norm_num⟩, p := 857851, hp := Block67840.hp857851, r := 662228, t := 692441, hrt := by decide, hc1 := Block67840.hc1857851, hpExp := Block67840.hpExp857851, ht := by decide },
  { original := ⟨68018, by norm_num⟩, p := 857867, hp := Block67840.hp857867, r := 42931, t := 615219, hrt := by decide, hc1 := Block67840.hc1857867, hpExp := Block67840.hpExp857867, ht := by decide },
  { original := ⟨68019, by norm_num⟩, p := 857873, hp := Block67840.hp857873, r := 181304, t := 285615, hrt := by decide, hc1 := Block67840.hc1857873, hpExp := Block67840.hpExp857873, ht := by decide },
  { original := ⟨68020, by norm_num⟩, p := 857873, hp := Block67840.hp857873, r := 356132, t := 86428, hrt := by decide, hc1 := Block67840.hc1857873, hpExp := Block67840.hpExp857873, ht := by decide },
  { original := ⟨68021, by norm_num⟩, p := 857873, hp := Block67840.hp857873, r := 779523, t := 485830, hrt := by decide, hc1 := Block67840.hc1857873, hpExp := Block67840.hpExp857873, ht := by decide },
  { original := ⟨68022, by norm_num⟩, p := 857897, hp := Block67840.hp857897, r := 683203, t := 54140, hrt := by decide, hc1 := Block67840.hc1857897, hpExp := Block67840.hpExp857897, ht := by decide },
  { original := ⟨68023, by norm_num⟩, p := 857897, hp := Block67840.hp857897, r := 732341, t := 704787, hrt := by decide, hc1 := Block67840.hc1857897, hpExp := Block67840.hpExp857897, ht := by decide },
  { original := ⟨68024, by norm_num⟩, p := 857897, hp := Block67840.hp857897, r := 831197, t := 98970, hrt := by decide, hc1 := Block67840.hc1857897, hpExp := Block67840.hpExp857897, ht := by decide },
  { original := ⟨68025, by norm_num⟩, p := 857903, hp := Block67840.hp857903, r := 762931, t := 457816, hrt := by decide, hc1 := Block67840.hc1857903, hpExp := Block67840.hpExp857903, ht := by decide },
  { original := ⟨68026, by norm_num⟩, p := 857953, hp := Block67840.hp857953, r := 577664, t := 718645, hrt := by decide, hc1 := Block67840.hc1857953, hpExp := Block67840.hpExp857953, ht := by decide },
  { original := ⟨68027, by norm_num⟩, p := 857957, hp := Block67840.hp857957, r := 724547, t := 196977, hrt := by decide, hc1 := Block67840.hc1857957, hpExp := Block67840.hpExp857957, ht := by decide },
  { original := ⟨68028, by norm_num⟩, p := 857959, hp := Block67840.hp857959, r := 67764, t := 562726, hrt := by decide, hc1 := Block67840.hc1857959, hpExp := Block67840.hpExp857959, ht := by decide },
  { original := ⟨68029, by norm_num⟩, p := 857959, hp := Block67840.hp857959, r := 663335, t := 716099, hrt := by decide, hc1 := Block67840.hc1857959, hpExp := Block67840.hpExp857959, ht := by decide },
  { original := ⟨68030, by norm_num⟩, p := 857959, hp := Block67840.hp857959, r := 843778, t := 437093, hrt := by decide, hc1 := Block67840.hc1857959, hpExp := Block67840.hpExp857959, ht := by decide },
  { original := ⟨68031, by norm_num⟩, p := 857963, hp := Block67840.hp857963, r := 73583, t := 788989, hrt := by decide, hc1 := Block67840.hc1857963, hpExp := Block67840.hpExp857963, ht := by decide },
  { original := ⟨68032, by norm_num⟩, p := 858001, hp := Block67840.hp858001, r := 180737, t := 691092, hrt := by decide, hc1 := Block67840.hc1858001, hpExp := Block67840.hpExp858001, ht := by decide },
  { original := ⟨68033, by norm_num⟩, p := 858001, hp := Block67840.hp858001, r := 241512, t := 763317, hrt := by decide, hc1 := Block67840.hc1858001, hpExp := Block67840.hpExp858001, ht := by decide },
  { original := ⟨68034, by norm_num⟩, p := 858001, hp := Block67840.hp858001, r := 556454, t := 261593, hrt := by decide, hc1 := Block67840.hc1858001, hpExp := Block67840.hpExp858001, ht := by decide },
  { original := ⟨68035, by norm_num⟩, p := 858043, hp := Block67840.hp858043, r := 696083, t := 193319, hrt := by decide, hc1 := Block67840.hc1858043, hpExp := Block67840.hpExp858043, ht := by decide },
  { original := ⟨68036, by norm_num⟩, p := 858083, hp := Block67840.hp858083, r := 628653, t := 258300, hrt := by decide, hc1 := Block67840.hc1858083, hpExp := Block67840.hpExp858083, ht := by decide },
  { original := ⟨68037, by norm_num⟩, p := 858103, hp := Block67840.hp858103, r := 268879, t := 600893, hrt := by decide, hc1 := Block67840.hc1858103, hpExp := Block67840.hpExp858103, ht := by decide },
  { original := ⟨68038, by norm_num⟩, p := 858103, hp := Block67840.hp858103, r := 401672, t := 701550, hrt := by decide, hc1 := Block67840.hc1858103, hpExp := Block67840.hpExp858103, ht := by decide },
  { original := ⟨68039, by norm_num⟩, p := 858103, hp := Block67840.hp858103, r := 603642, t := 413763, hrt := by decide, hc1 := Block67840.hc1858103, hpExp := Block67840.hpExp858103, ht := by decide },
  { original := ⟨68040, by norm_num⟩, p := 858113, hp := Block67840.hp858113, r := 7833, t := 286768, hrt := by decide, hc1 := Block67840.hc1858113, hpExp := Block67840.hpExp858113, ht := by decide },
  { original := ⟨68041, by norm_num⟩, p := 858127, hp := Block67840.hp858127, r := 662175, t := 184153, hrt := by decide, hc1 := Block67840.hc1858127, hpExp := Block67840.hpExp858127, ht := by decide },
  { original := ⟨68042, by norm_num⟩, p := 858149, hp := Block67840.hp858149, r := 242812, t := 498665, hrt := by decide, hc1 := Block67840.hc1858149, hpExp := Block67840.hpExp858149, ht := by decide },
  { original := ⟨68043, by norm_num⟩, p := 858161, hp := Block67840.hp858161, r := 561903, t := 599647, hrt := by decide, hc1 := Block67840.hc1858161, hpExp := Block67840.hpExp858161, ht := by decide },
  { original := ⟨68044, by norm_num⟩, p := 858167, hp := Block67840.hp858167, r := 427475, t := 694791, hrt := by decide, hc1 := Block67840.hc1858167, hpExp := Block67840.hpExp858167, ht := by decide },
  { original := ⟨68045, by norm_num⟩, p := 858217, hp := Block67840.hp858217, r := 595770, t := 344502, hrt := by decide, hc1 := Block67840.hc1858217, hpExp := Block67840.hpExp858217, ht := by decide },
  { original := ⟨68046, by norm_num⟩, p := 858233, hp := Block67840.hp858233, r := 80633, t := 801130, hrt := by decide, hc1 := Block67840.hc1858233, hpExp := Block67840.hpExp858233, ht := by decide },
  { original := ⟨68047, by norm_num⟩, p := 858233, hp := Block67840.hp858233, r := 115095, t := 491871, hrt := by decide, hc1 := Block67840.hc1858233, hpExp := Block67840.hpExp858233, ht := by decide },
  { original := ⟨68048, by norm_num⟩, p := 858233, hp := Block67840.hp858233, r := 153061, t := 423465, hrt := by decide, hc1 := Block67840.hc1858233, hpExp := Block67840.hpExp858233, ht := by decide },
  { original := ⟨68049, by norm_num⟩, p := 858239, hp := Block67840.hp858239, r := 823398, t := 180783, hrt := by decide, hc1 := Block67840.hc1858239, hpExp := Block67840.hpExp858239, ht := by decide },
  { original := ⟨68050, by norm_num⟩, p := 858251, hp := Block67840.hp858251, r := 682391, t := 515868, hrt := by decide, hc1 := Block67840.hc1858251, hpExp := Block67840.hpExp858251, ht := by decide },
  { original := ⟨68051, by norm_num⟩, p := 858259, hp := Block67840.hp858259, r := 55500, t := 9146, hrt := by decide, hc1 := Block67840.hc1858259, hpExp := Block67840.hpExp858259, ht := by decide },
  { original := ⟨68052, by norm_num⟩, p := 858259, hp := Block67840.hp858259, r := 115733, t := 239545, hrt := by decide, hc1 := Block67840.hc1858259, hpExp := Block67840.hpExp858259, ht := by decide },
  { original := ⟨68053, by norm_num⟩, p := 858259, hp := Block67840.hp858259, r := 725168, t := 609568, hrt := by decide, hc1 := Block67840.hc1858259, hpExp := Block67840.hpExp858259, ht := by decide },
  { original := ⟨68054, by norm_num⟩, p := 858269, hp := Block67840.hp858269, r := 836067, t := 268438, hrt := by decide, hc1 := Block67840.hc1858269, hpExp := Block67840.hpExp858269, ht := by decide },
  { original := ⟨68055, by norm_num⟩, p := 858281, hp := Block67840.hp858281, r := 390757, t := 716589, hrt := by decide, hc1 := Block67840.hc1858281, hpExp := Block67840.hpExp858281, ht := by decide },
  { original := ⟨68056, by norm_num⟩, p := 858281, hp := Block67840.hp858281, r := 630089, t := 283762, hrt := by decide, hc1 := Block67840.hc1858281, hpExp := Block67840.hpExp858281, ht := by decide },
  { original := ⟨68057, by norm_num⟩, p := 858281, hp := Block67840.hp858281, r := 713769, t := 716211, hrt := by decide, hc1 := Block67840.hc1858281, hpExp := Block67840.hpExp858281, ht := by decide },
  { original := ⟨68058, by norm_num⟩, p := 858293, hp := Block67840.hp858293, r := 243391, t := 349995, hrt := by decide, hc1 := Block67840.hc1858293, hpExp := Block67840.hpExp858293, ht := by decide },
  { original := ⟨68059, by norm_num⟩, p := 858307, hp := Block67840.hp858307, r := 474236, t := 816375, hrt := by decide, hc1 := Block67840.hc1858307, hpExp := Block67840.hpExp858307, ht := by decide },
  { original := ⟨68060, by norm_num⟩, p := 858311, hp := Block67840.hp858311, r := 577890, t := 533971, hrt := by decide, hc1 := Block67840.hc1858311, hpExp := Block67840.hpExp858311, ht := by decide },
  { original := ⟨68061, by norm_num⟩, p := 858311, hp := Block67840.hp858311, r := 628998, t := 53691, hrt := by decide, hc1 := Block67840.hc1858311, hpExp := Block67840.hpExp858311, ht := by decide },
  { original := ⟨68062, by norm_num⟩, p := 858311, hp := Block67840.hp858311, r := 742989, t := 270649, hrt := by decide, hc1 := Block67840.hc1858311, hpExp := Block67840.hpExp858311, ht := by decide },
  { original := ⟨68063, by norm_num⟩, p := 858317, hp := Block67840.hp858317, r := 578484, t := 507396, hrt := by decide, hc1 := Block67840.hc1858317, hpExp := Block67840.hpExp858317, ht := by decide },
  { original := ⟨68064, by norm_num⟩, p := 858373, hp := Block67840.hp858373, r := 644682, t := 107723, hrt := by decide, hc1 := Block67840.hc1858373, hpExp := Block67840.hpExp858373, ht := by decide },
  { original := ⟨68065, by norm_num⟩, p := 858427, hp := Block67840.hp858427, r := 475396, t := 160716, hrt := by decide, hc1 := Block67840.hc1858427, hpExp := Block67840.hpExp858427, ht := by decide },
  { original := ⟨68066, by norm_num⟩, p := 858427, hp := Block67840.hp858427, r := 514096, t := 120375, hrt := by decide, hc1 := Block67840.hc1858427, hpExp := Block67840.hpExp858427, ht := by decide },
  { original := ⟨68067, by norm_num⟩, p := 858427, hp := Block67840.hp858427, r := 779216, t := 577336, hrt := by decide, hc1 := Block67840.hc1858427, hpExp := Block67840.hpExp858427, ht := by decide },
  { original := ⟨68068, by norm_num⟩, p := 858433, hp := Block67840.hp858433, r := 559211, t := 421411, hrt := by decide, hc1 := Block67840.hc1858433, hpExp := Block67840.hpExp858433, ht := by decide },
  { original := ⟨68069, by norm_num⟩, p := 858457, hp := Block67840.hp858457, r := 368210, t := 405262, hrt := by decide, hc1 := Block67840.hc1858457, hpExp := Block67840.hpExp858457, ht := by decide },
  { original := ⟨68070, by norm_num⟩, p := 858457, hp := Block67840.hp858457, r := 664427, t := 18660, hrt := by decide, hc1 := Block67840.hc1858457, hpExp := Block67840.hpExp858457, ht := by decide },
  { original := ⟨68071, by norm_num⟩, p := 858457, hp := Block67840.hp858457, r := 822373, t := 434535, hrt := by decide, hc1 := Block67840.hc1858457, hpExp := Block67840.hpExp858457, ht := by decide },
  { original := ⟨68072, by norm_num⟩, p := 858467, hp := Block67840.hp858467, r := 324483, t := 153116, hrt := by decide, hc1 := Block67840.hc1858467, hpExp := Block67840.hpExp858467, ht := by decide },
  { original := ⟨68073, by norm_num⟩, p := 858479, hp := Block67840.hp858479, r := 65664, t := 191872, hrt := by decide, hc1 := Block67840.hc1858479, hpExp := Block67840.hpExp858479, ht := by decide },
  { original := ⟨68074, by norm_num⟩, p := 858497, hp := Block67840.hp858497, r := 615934, t := 624049, hrt := by decide, hc1 := Block67840.hc1858497, hpExp := Block67840.hpExp858497, ht := by decide },
  { original := ⟨68075, by norm_num⟩, p := 858503, hp := Block67840.hp858503, r := 559871, t := 164164, hrt := by decide, hc1 := Block67840.hc1858503, hpExp := Block67840.hpExp858503, ht := by decide },
  { original := ⟨68076, by norm_num⟩, p := 858563, hp := Block67840.hp858563, r := 343757, t := 74558, hrt := by decide, hc1 := Block67840.hc1858563, hpExp := Block67840.hpExp858563, ht := by decide },
  { original := ⟨68077, by norm_num⟩, p := 858589, hp := Block67840.hp858589, r := 550664, t := 65377, hrt := by decide, hc1 := Block67840.hc1858589, hpExp := Block67840.hpExp858589, ht := by decide },
  { original := ⟨68078, by norm_num⟩, p := 858589, hp := Block67840.hp858589, r := 606279, t := 239529, hrt := by decide, hc1 := Block67840.hc1858589, hpExp := Block67840.hpExp858589, ht := by decide },
  { original := ⟨68079, by norm_num⟩, p := 858589, hp := Block67840.hp858589, r := 621618, t := 553683, hrt := by decide, hc1 := Block67840.hc1858589, hpExp := Block67840.hpExp858589, ht := by decide },
  { original := ⟨68080, by norm_num⟩, p := 858623, hp := Block67840.hp858623, r := 581468, t := 824228, hrt := by decide, hc1 := Block67840.hc1858623, hpExp := Block67840.hpExp858623, ht := by decide },
  { original := ⟨68081, by norm_num⟩, p := 858631, hp := Block67840.hp858631, r := 591131, t := 130264, hrt := by decide, hc1 := Block67840.hc1858631, hpExp := Block67840.hpExp858631, ht := by decide },
  { original := ⟨68082, by norm_num⟩, p := 858673, hp := Block67840.hp858673, r := 340897, t := 296051, hrt := by decide, hc1 := Block67840.hc1858673, hpExp := Block67840.hpExp858673, ht := by decide },
  { original := ⟨68083, by norm_num⟩, p := 858691, hp := Block67840.hp858691, r := 188575, t := 826347, hrt := by decide, hc1 := Block67840.hc1858691, hpExp := Block67840.hpExp858691, ht := by decide },
  { original := ⟨68084, by norm_num⟩, p := 858691, hp := Block67840.hp858691, r := 503122, t := 437961, hrt := by decide, hc1 := Block67840.hc1858691, hpExp := Block67840.hpExp858691, ht := by decide },
  { original := ⟨68085, by norm_num⟩, p := 858691, hp := Block67840.hp858691, r := 582819, t := 453074, hrt := by decide, hc1 := Block67840.hc1858691, hpExp := Block67840.hpExp858691, ht := by decide },
  { original := ⟨68086, by norm_num⟩, p := 858709, hp := Block67840.hp858709, r := 140644, t := 324398, hrt := by decide, hc1 := Block67840.hc1858709, hpExp := Block67840.hpExp858709, ht := by decide },
  { original := ⟨68087, by norm_num⟩, p := 858713, hp := Block67840.hp858713, r := 254063, t := 777971, hrt := by decide, hc1 := Block67840.hc1858713, hpExp := Block67840.hpExp858713, ht := by decide },
  { original := ⟨68088, by norm_num⟩, p := 858769, hp := Block67840.hp858769, r := 434097, t := 435738, hrt := by decide, hc1 := Block67840.hc1858769, hpExp := Block67840.hpExp858769, ht := by decide },
  { original := ⟨68089, by norm_num⟩, p := 858821, hp := Block67840.hp858821, r := 604670, t := 324323, hrt := by decide, hc1 := Block67840.hc1858821, hpExp := Block67840.hpExp858821, ht := by decide },
  { original := ⟨68090, by norm_num⟩, p := 858833, hp := Block67840.hp858833, r := 408798, t := 105134, hrt := by decide, hc1 := Block67840.hc1858833, hpExp := Block67840.hpExp858833, ht := by decide },
  { original := ⟨68091, by norm_num⟩, p := 858859, hp := Block67840.hp858859, r := 486860, t := 752628, hrt := by decide, hc1 := Block67840.hc1858859, hpExp := Block67840.hpExp858859, ht := by decide },
  { original := ⟨68092, by norm_num⟩, p := 858899, hp := Block67840.hp858899, r := 122080, t := 414839, hrt := by decide, hc1 := Block67840.hc1858899, hpExp := Block67840.hpExp858899, ht := by decide },
  { original := ⟨68093, by norm_num⟩, p := 858899, hp := Block67840.hp858899, r := 127197, t := 773107, hrt := by decide, hc1 := Block67840.hc1858899, hpExp := Block67840.hpExp858899, ht := by decide },
  { original := ⟨68094, by norm_num⟩, p := 858899, hp := Block67840.hp858899, r := 421986, t := 529852, hrt := by decide, hc1 := Block67840.hc1858899, hpExp := Block67840.hpExp858899, ht := by decide },
  { original := ⟨68095, by norm_num⟩, p := 858911, hp := Block67840.hp858911, r := 196578, t := 483998, hrt := by decide, hc1 := Block67840.hc1858911, hpExp := Block67840.hpExp858911, ht := by decide },
  { original := ⟨68096, by norm_num⟩, p := 858919, hp := Block67840.hp858919, r := 95219, t := 691754, hrt := by decide, hc1 := Block67840.hc1858919, hpExp := Block67840.hpExp858919, ht := by decide },
  { original := ⟨68097, by norm_num⟩, p := 858943, hp := Block67840.hp858943, r := 136909, t := 526986, hrt := by decide, hc1 := Block67840.hc1858943, hpExp := Block67840.hpExp858943, ht := by decide },
  { original := ⟨68098, by norm_num⟩, p := 858943, hp := Block67840.hp858943, r := 228318, t := 333523, hrt := by decide, hc1 := Block67840.hc1858943, hpExp := Block67840.hpExp858943, ht := by decide },
  { original := ⟨68099, by norm_num⟩, p := 858943, hp := Block67840.hp858943, r := 577361, t := 857377, hrt := by decide, hc1 := Block67840.hc1858943, hpExp := Block67840.hpExp858943, ht := by decide },
  { original := ⟨68100, by norm_num⟩, p := 858989, hp := Block67840.hp858989, r := 57471, t := 505946, hrt := by decide, hc1 := Block67840.hc1858989, hpExp := Block67840.hpExp858989, ht := by decide },
  { original := ⟨68101, by norm_num⟩, p := 858997, hp := Block67840.hp858997, r := 280805, t := 140366, hrt := by decide, hc1 := Block67840.hc1858997, hpExp := Block67840.hpExp858997, ht := by decide },
  { original := ⟨68102, by norm_num⟩, p := 859003, hp := Block67840.hp859003, r := 174508, t := 6278, hrt := by decide, hc1 := Block67840.hc1859003, hpExp := Block67840.hpExp859003, ht := by decide },
  { original := ⟨68103, by norm_num⟩, p := 859031, hp := Block67840.hp859031, r := 108907, t := 735534, hrt := by decide, hc1 := Block67840.hc1859031, hpExp := Block67840.hpExp859031, ht := by decide },
  { original := ⟨68104, by norm_num⟩, p := 859031, hp := Block67840.hp859031, r := 192532, t := 452078, hrt := by decide, hc1 := Block67840.hc1859031, hpExp := Block67840.hpExp859031, ht := by decide },
  { original := ⟨68105, by norm_num⟩, p := 859031, hp := Block67840.hp859031, r := 810908, t := 530450, hrt := by decide, hc1 := Block67840.hc1859031, hpExp := Block67840.hpExp859031, ht := by decide },
  { original := ⟨68106, by norm_num⟩, p := 859049, hp := Block67840.hp859049, r := 173602, t := 372217, hrt := by decide, hc1 := Block67840.hc1859049, hpExp := Block67840.hpExp859049, ht := by decide },
  { original := ⟨68107, by norm_num⟩, p := 859049, hp := Block67840.hp859049, r := 419637, t := 530243, hrt := by decide, hc1 := Block67840.hc1859049, hpExp := Block67840.hpExp859049, ht := by decide },
  { original := ⟨68108, by norm_num⟩, p := 859049, hp := Block67840.hp859049, r := 506687, t := 815638, hrt := by decide, hc1 := Block67840.hc1859049, hpExp := Block67840.hpExp859049, ht := by decide },
  { original := ⟨68109, by norm_num⟩, p := 859051, hp := Block67840.hp859051, r := 85839, t := 592133, hrt := by decide, hc1 := Block67840.hc1859051, hpExp := Block67840.hpExp859051, ht := by decide },
  { original := ⟨68110, by norm_num⟩, p := 859051, hp := Block67840.hp859051, r := 680412, t := 111781, hrt := by decide, hc1 := Block67840.hc1859051, hpExp := Block67840.hpExp859051, ht := by decide },
  { original := ⟨68111, by norm_num⟩, p := 859051, hp := Block67840.hp859051, r := 763815, t := 155137, hrt := by decide, hc1 := Block67840.hc1859051, hpExp := Block67840.hpExp859051, ht := by decide },
  { original := ⟨68112, by norm_num⟩, p := 859057, hp := Block67840.hp859057, r := 49916, t := 339263, hrt := by decide, hc1 := Block67840.hc1859057, hpExp := Block67840.hpExp859057, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime67840 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert67840 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert67840_original : CertSeq 67840 cert67840 := by intro i; fin_cases i <;> rfl

theorem cert67840_rawRoot (i : Fin 256) : rawEval (cert67840 i).p (cert67840 i).r = 0 := by
  exact cert_rawRoot (cert67840 i)

@[simp] theorem prime67840_absNorm (i : Fin 256) :
    (prime67840 i).asIdeal.absNorm = (cert67840 i).p := by
  simp [prime67840]

@[simp] theorem prime67840_inertiaDeg (i : Fin 256) :
    (prime67840 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime67840]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert67840_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert67840_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime67840_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime67840_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
