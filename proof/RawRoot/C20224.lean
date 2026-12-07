import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block20224
theorem hp227629 : Nat.Prime 227629 := by norm_num
theorem hc1227629 : (K28Cubic.c1 : ZMod 227629) ≠ 0 := by decide
theorem hpExp227629 : ¬ 227629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 227629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp227651 : Nat.Prime 227651 := by norm_num
theorem hc1227651 : (K28Cubic.c1 : ZMod 227651) ≠ 0 := by decide
theorem hpExp227651 : ¬ 227651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 227651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp227653 : Nat.Prime 227653 := by norm_num
theorem hc1227653 : (K28Cubic.c1 : ZMod 227653) ≠ 0 := by decide
theorem hpExp227653 : ¬ 227653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 227653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp227663 : Nat.Prime 227663 := by norm_num
theorem hc1227663 : (K28Cubic.c1 : ZMod 227663) ≠ 0 := by decide
theorem hpExp227663 : ¬ 227663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 227663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp227693 : Nat.Prime 227693 := by norm_num
theorem hc1227693 : (K28Cubic.c1 : ZMod 227693) ≠ 0 := by decide
theorem hpExp227693 : ¬ 227693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 227693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp227699 : Nat.Prime 227699 := by norm_num
theorem hc1227699 : (K28Cubic.c1 : ZMod 227699) ≠ 0 := by decide
theorem hpExp227699 : ¬ 227699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 227699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp227707 : Nat.Prime 227707 := by norm_num
theorem hc1227707 : (K28Cubic.c1 : ZMod 227707) ≠ 0 := by decide
theorem hpExp227707 : ¬ 227707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 227707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp227719 : Nat.Prime 227719 := by norm_num
theorem hc1227719 : (K28Cubic.c1 : ZMod 227719) ≠ 0 := by decide
theorem hpExp227719 : ¬ 227719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 227719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp227789 : Nat.Prime 227789 := by norm_num
theorem hc1227789 : (K28Cubic.c1 : ZMod 227789) ≠ 0 := by decide
theorem hpExp227789 : ¬ 227789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 227789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp227797 : Nat.Prime 227797 := by norm_num
theorem hc1227797 : (K28Cubic.c1 : ZMod 227797) ≠ 0 := by decide
theorem hpExp227797 : ¬ 227797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 227797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp227827 : Nat.Prime 227827 := by norm_num
theorem hc1227827 : (K28Cubic.c1 : ZMod 227827) ≠ 0 := by decide
theorem hpExp227827 : ¬ 227827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 227827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp227849 : Nat.Prime 227849 := by norm_num
theorem hc1227849 : (K28Cubic.c1 : ZMod 227849) ≠ 0 := by decide
theorem hpExp227849 : ¬ 227849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 227849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp227869 : Nat.Prime 227869 := by norm_num
theorem hc1227869 : (K28Cubic.c1 : ZMod 227869) ≠ 0 := by decide
theorem hpExp227869 : ¬ 227869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 227869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp227893 : Nat.Prime 227893 := by norm_num
theorem hc1227893 : (K28Cubic.c1 : ZMod 227893) ≠ 0 := by decide
theorem hpExp227893 : ¬ 227893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 227893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp227947 : Nat.Prime 227947 := by norm_num
theorem hc1227947 : (K28Cubic.c1 : ZMod 227947) ≠ 0 := by decide
theorem hpExp227947 : ¬ 227947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 227947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp227951 : Nat.Prime 227951 := by norm_num
theorem hc1227951 : (K28Cubic.c1 : ZMod 227951) ≠ 0 := by decide
theorem hpExp227951 : ¬ 227951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 227951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp227977 : Nat.Prime 227977 := by norm_num
theorem hc1227977 : (K28Cubic.c1 : ZMod 227977) ≠ 0 := by decide
theorem hpExp227977 : ¬ 227977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 227977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp227989 : Nat.Prime 227989 := by norm_num
theorem hc1227989 : (K28Cubic.c1 : ZMod 227989) ≠ 0 := by decide
theorem hpExp227989 : ¬ 227989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 227989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp227993 : Nat.Prime 227993 := by norm_num
theorem hc1227993 : (K28Cubic.c1 : ZMod 227993) ≠ 0 := by decide
theorem hpExp227993 : ¬ 227993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 227993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp228013 : Nat.Prime 228013 := by norm_num
theorem hc1228013 : (K28Cubic.c1 : ZMod 228013) ≠ 0 := by decide
theorem hpExp228013 : ¬ 228013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 228013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp228023 : Nat.Prime 228023 := by norm_num
theorem hc1228023 : (K28Cubic.c1 : ZMod 228023) ≠ 0 := by decide
theorem hpExp228023 : ¬ 228023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 228023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp228049 : Nat.Prime 228049 := by norm_num
theorem hc1228049 : (K28Cubic.c1 : ZMod 228049) ≠ 0 := by decide
theorem hpExp228049 : ¬ 228049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 228049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp228061 : Nat.Prime 228061 := by norm_num
theorem hc1228061 : (K28Cubic.c1 : ZMod 228061) ≠ 0 := by decide
theorem hpExp228061 : ¬ 228061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 228061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp228077 : Nat.Prime 228077 := by norm_num
theorem hc1228077 : (K28Cubic.c1 : ZMod 228077) ≠ 0 := by decide
theorem hpExp228077 : ¬ 228077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 228077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp228103 : Nat.Prime 228103 := by norm_num
theorem hc1228103 : (K28Cubic.c1 : ZMod 228103) ≠ 0 := by decide
theorem hpExp228103 : ¬ 228103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 228103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp228113 : Nat.Prime 228113 := by norm_num
theorem hc1228113 : (K28Cubic.c1 : ZMod 228113) ≠ 0 := by decide
theorem hpExp228113 : ¬ 228113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 228113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp228127 : Nat.Prime 228127 := by norm_num
theorem hc1228127 : (K28Cubic.c1 : ZMod 228127) ≠ 0 := by decide
theorem hpExp228127 : ¬ 228127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 228127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp228131 : Nat.Prime 228131 := by norm_num
theorem hc1228131 : (K28Cubic.c1 : ZMod 228131) ≠ 0 := by decide
theorem hpExp228131 : ¬ 228131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 228131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp228139 : Nat.Prime 228139 := by norm_num
theorem hc1228139 : (K28Cubic.c1 : ZMod 228139) ≠ 0 := by decide
theorem hpExp228139 : ¬ 228139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 228139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp228181 : Nat.Prime 228181 := by norm_num
theorem hc1228181 : (K28Cubic.c1 : ZMod 228181) ≠ 0 := by decide
theorem hpExp228181 : ¬ 228181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 228181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp228197 : Nat.Prime 228197 := by norm_num
theorem hc1228197 : (K28Cubic.c1 : ZMod 228197) ≠ 0 := by decide
theorem hpExp228197 : ¬ 228197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 228197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp228199 : Nat.Prime 228199 := by norm_num
theorem hc1228199 : (K28Cubic.c1 : ZMod 228199) ≠ 0 := by decide
theorem hpExp228199 : ¬ 228199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 228199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp228203 : Nat.Prime 228203 := by norm_num
theorem hc1228203 : (K28Cubic.c1 : ZMod 228203) ≠ 0 := by decide
theorem hpExp228203 : ¬ 228203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 228203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp228223 : Nat.Prime 228223 := by norm_num
theorem hc1228223 : (K28Cubic.c1 : ZMod 228223) ≠ 0 := by decide
theorem hpExp228223 : ¬ 228223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 228223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp228251 : Nat.Prime 228251 := by norm_num
theorem hc1228251 : (K28Cubic.c1 : ZMod 228251) ≠ 0 := by decide
theorem hpExp228251 : ¬ 228251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 228251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp228257 : Nat.Prime 228257 := by norm_num
theorem hc1228257 : (K28Cubic.c1 : ZMod 228257) ≠ 0 := by decide
theorem hpExp228257 : ¬ 228257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 228257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp228281 : Nat.Prime 228281 := by norm_num
theorem hc1228281 : (K28Cubic.c1 : ZMod 228281) ≠ 0 := by decide
theorem hpExp228281 : ¬ 228281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 228281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp228307 : Nat.Prime 228307 := by norm_num
theorem hc1228307 : (K28Cubic.c1 : ZMod 228307) ≠ 0 := by decide
theorem hpExp228307 : ¬ 228307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 228307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp228311 : Nat.Prime 228311 := by norm_num
theorem hc1228311 : (K28Cubic.c1 : ZMod 228311) ≠ 0 := by decide
theorem hpExp228311 : ¬ 228311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 228311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp228341 : Nat.Prime 228341 := by norm_num
theorem hc1228341 : (K28Cubic.c1 : ZMod 228341) ≠ 0 := by decide
theorem hpExp228341 : ¬ 228341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 228341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp228353 : Nat.Prime 228353 := by norm_num
theorem hc1228353 : (K28Cubic.c1 : ZMod 228353) ≠ 0 := by decide
theorem hpExp228353 : ¬ 228353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 228353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp228359 : Nat.Prime 228359 := by norm_num
theorem hc1228359 : (K28Cubic.c1 : ZMod 228359) ≠ 0 := by decide
theorem hpExp228359 : ¬ 228359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 228359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp228383 : Nat.Prime 228383 := by norm_num
theorem hc1228383 : (K28Cubic.c1 : ZMod 228383) ≠ 0 := by decide
theorem hpExp228383 : ¬ 228383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 228383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp228409 : Nat.Prime 228409 := by norm_num
theorem hc1228409 : (K28Cubic.c1 : ZMod 228409) ≠ 0 := by decide
theorem hpExp228409 : ¬ 228409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 228409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp228443 : Nat.Prime 228443 := by norm_num
theorem hc1228443 : (K28Cubic.c1 : ZMod 228443) ≠ 0 := by decide
theorem hpExp228443 : ¬ 228443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 228443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp228451 : Nat.Prime 228451 := by norm_num
theorem hc1228451 : (K28Cubic.c1 : ZMod 228451) ≠ 0 := by decide
theorem hpExp228451 : ¬ 228451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 228451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp228457 : Nat.Prime 228457 := by norm_num
theorem hc1228457 : (K28Cubic.c1 : ZMod 228457) ≠ 0 := by decide
theorem hpExp228457 : ¬ 228457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 228457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp228517 : Nat.Prime 228517 := by norm_num
theorem hc1228517 : (K28Cubic.c1 : ZMod 228517) ≠ 0 := by decide
theorem hpExp228517 : ¬ 228517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 228517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp228521 : Nat.Prime 228521 := by norm_num
theorem hc1228521 : (K28Cubic.c1 : ZMod 228521) ≠ 0 := by decide
theorem hpExp228521 : ¬ 228521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 228521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp228523 : Nat.Prime 228523 := by norm_num
theorem hc1228523 : (K28Cubic.c1 : ZMod 228523) ≠ 0 := by decide
theorem hpExp228523 : ¬ 228523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 228523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp228539 : Nat.Prime 228539 := by norm_num
theorem hc1228539 : (K28Cubic.c1 : ZMod 228539) ≠ 0 := by decide
theorem hpExp228539 : ¬ 228539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 228539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp228577 : Nat.Prime 228577 := by norm_num
theorem hc1228577 : (K28Cubic.c1 : ZMod 228577) ≠ 0 := by decide
theorem hpExp228577 : ¬ 228577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 228577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp228581 : Nat.Prime 228581 := by norm_num
theorem hc1228581 : (K28Cubic.c1 : ZMod 228581) ≠ 0 := by decide
theorem hpExp228581 : ¬ 228581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 228581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp228587 : Nat.Prime 228587 := by norm_num
theorem hc1228587 : (K28Cubic.c1 : ZMod 228587) ≠ 0 := by decide
theorem hpExp228587 : ¬ 228587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 228587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp228611 : Nat.Prime 228611 := by norm_num
theorem hc1228611 : (K28Cubic.c1 : ZMod 228611) ≠ 0 := by decide
theorem hpExp228611 : ¬ 228611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 228611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp228619 : Nat.Prime 228619 := by norm_num
theorem hc1228619 : (K28Cubic.c1 : ZMod 228619) ≠ 0 := by decide
theorem hpExp228619 : ¬ 228619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 228619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp228677 : Nat.Prime 228677 := by norm_num
theorem hc1228677 : (K28Cubic.c1 : ZMod 228677) ≠ 0 := by decide
theorem hpExp228677 : ¬ 228677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 228677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp228713 : Nat.Prime 228713 := by norm_num
theorem hc1228713 : (K28Cubic.c1 : ZMod 228713) ≠ 0 := by decide
theorem hpExp228713 : ¬ 228713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 228713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp228731 : Nat.Prime 228731 := by norm_num
theorem hc1228731 : (K28Cubic.c1 : ZMod 228731) ≠ 0 := by decide
theorem hpExp228731 : ¬ 228731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 228731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp228733 : Nat.Prime 228733 := by norm_num
theorem hc1228733 : (K28Cubic.c1 : ZMod 228733) ≠ 0 := by decide
theorem hpExp228733 : ¬ 228733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 228733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp228751 : Nat.Prime 228751 := by norm_num
theorem hc1228751 : (K28Cubic.c1 : ZMod 228751) ≠ 0 := by decide
theorem hpExp228751 : ¬ 228751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 228751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp228757 : Nat.Prime 228757 := by norm_num
theorem hc1228757 : (K28Cubic.c1 : ZMod 228757) ≠ 0 := by decide
theorem hpExp228757 : ¬ 228757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 228757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp228793 : Nat.Prime 228793 := by norm_num
theorem hc1228793 : (K28Cubic.c1 : ZMod 228793) ≠ 0 := by decide
theorem hpExp228793 : ¬ 228793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 228793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp228799 : Nat.Prime 228799 := by norm_num
theorem hc1228799 : (K28Cubic.c1 : ZMod 228799) ≠ 0 := by decide
theorem hpExp228799 : ¬ 228799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 228799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp228841 : Nat.Prime 228841 := by norm_num
theorem hc1228841 : (K28Cubic.c1 : ZMod 228841) ≠ 0 := by decide
theorem hpExp228841 : ¬ 228841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 228841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp228847 : Nat.Prime 228847 := by norm_num
theorem hc1228847 : (K28Cubic.c1 : ZMod 228847) ≠ 0 := by decide
theorem hpExp228847 : ¬ 228847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 228847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp228853 : Nat.Prime 228853 := by norm_num
theorem hc1228853 : (K28Cubic.c1 : ZMod 228853) ≠ 0 := by decide
theorem hpExp228853 : ¬ 228853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 228853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp228859 : Nat.Prime 228859 := by norm_num
theorem hc1228859 : (K28Cubic.c1 : ZMod 228859) ≠ 0 := by decide
theorem hpExp228859 : ¬ 228859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 228859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp228881 : Nat.Prime 228881 := by norm_num
theorem hc1228881 : (K28Cubic.c1 : ZMod 228881) ≠ 0 := by decide
theorem hpExp228881 : ¬ 228881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 228881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp228901 : Nat.Prime 228901 := by norm_num
theorem hc1228901 : (K28Cubic.c1 : ZMod 228901) ≠ 0 := by decide
theorem hpExp228901 : ¬ 228901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 228901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp228913 : Nat.Prime 228913 := by norm_num
theorem hc1228913 : (K28Cubic.c1 : ZMod 228913) ≠ 0 := by decide
theorem hpExp228913 : ¬ 228913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 228913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp228961 : Nat.Prime 228961 := by norm_num
theorem hc1228961 : (K28Cubic.c1 : ZMod 228961) ≠ 0 := by decide
theorem hpExp228961 : ¬ 228961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 228961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp228989 : Nat.Prime 228989 := by norm_num
theorem hc1228989 : (K28Cubic.c1 : ZMod 228989) ≠ 0 := by decide
theorem hpExp228989 : ¬ 228989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 228989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp229003 : Nat.Prime 229003 := by norm_num
theorem hc1229003 : (K28Cubic.c1 : ZMod 229003) ≠ 0 := by decide
theorem hpExp229003 : ¬ 229003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 229003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp229027 : Nat.Prime 229027 := by norm_num
theorem hc1229027 : (K28Cubic.c1 : ZMod 229027) ≠ 0 := by decide
theorem hpExp229027 : ¬ 229027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 229027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp229037 : Nat.Prime 229037 := by norm_num
theorem hc1229037 : (K28Cubic.c1 : ZMod 229037) ≠ 0 := by decide
theorem hpExp229037 : ¬ 229037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 229037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp229081 : Nat.Prime 229081 := by norm_num
theorem hc1229081 : (K28Cubic.c1 : ZMod 229081) ≠ 0 := by decide
theorem hpExp229081 : ¬ 229081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 229081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp229093 : Nat.Prime 229093 := by norm_num
theorem hc1229093 : (K28Cubic.c1 : ZMod 229093) ≠ 0 := by decide
theorem hpExp229093 : ¬ 229093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 229093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp229133 : Nat.Prime 229133 := by norm_num
theorem hc1229133 : (K28Cubic.c1 : ZMod 229133) ≠ 0 := by decide
theorem hpExp229133 : ¬ 229133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 229133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp229139 : Nat.Prime 229139 := by norm_num
theorem hc1229139 : (K28Cubic.c1 : ZMod 229139) ≠ 0 := by decide
theorem hpExp229139 : ¬ 229139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 229139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp229157 : Nat.Prime 229157 := by norm_num
theorem hc1229157 : (K28Cubic.c1 : ZMod 229157) ≠ 0 := by decide
theorem hpExp229157 : ¬ 229157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 229157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp229171 : Nat.Prime 229171 := by norm_num
theorem hc1229171 : (K28Cubic.c1 : ZMod 229171) ≠ 0 := by decide
theorem hpExp229171 : ¬ 229171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 229171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp229189 : Nat.Prime 229189 := by norm_num
theorem hc1229189 : (K28Cubic.c1 : ZMod 229189) ≠ 0 := by decide
theorem hpExp229189 : ¬ 229189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 229189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp229213 : Nat.Prime 229213 := by norm_num
theorem hc1229213 : (K28Cubic.c1 : ZMod 229213) ≠ 0 := by decide
theorem hpExp229213 : ¬ 229213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 229213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp229223 : Nat.Prime 229223 := by norm_num
theorem hc1229223 : (K28Cubic.c1 : ZMod 229223) ≠ 0 := by decide
theorem hpExp229223 : ¬ 229223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 229223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp229249 : Nat.Prime 229249 := by norm_num
theorem hc1229249 : (K28Cubic.c1 : ZMod 229249) ≠ 0 := by decide
theorem hpExp229249 : ¬ 229249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 229249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp229253 : Nat.Prime 229253 := by norm_num
theorem hc1229253 : (K28Cubic.c1 : ZMod 229253) ≠ 0 := by decide
theorem hpExp229253 : ¬ 229253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 229253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp229267 : Nat.Prime 229267 := by norm_num
theorem hc1229267 : (K28Cubic.c1 : ZMod 229267) ≠ 0 := by decide
theorem hpExp229267 : ¬ 229267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 229267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp229283 : Nat.Prime 229283 := by norm_num
theorem hc1229283 : (K28Cubic.c1 : ZMod 229283) ≠ 0 := by decide
theorem hpExp229283 : ¬ 229283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 229283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp229321 : Nat.Prime 229321 := by norm_num
theorem hc1229321 : (K28Cubic.c1 : ZMod 229321) ≠ 0 := by decide
theorem hpExp229321 : ¬ 229321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 229321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp229351 : Nat.Prime 229351 := by norm_num
theorem hc1229351 : (K28Cubic.c1 : ZMod 229351) ≠ 0 := by decide
theorem hpExp229351 : ¬ 229351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 229351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp229373 : Nat.Prime 229373 := by norm_num
theorem hc1229373 : (K28Cubic.c1 : ZMod 229373) ≠ 0 := by decide
theorem hpExp229373 : ¬ 229373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 229373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp229399 : Nat.Prime 229399 := by norm_num
theorem hc1229399 : (K28Cubic.c1 : ZMod 229399) ≠ 0 := by decide
theorem hpExp229399 : ¬ 229399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 229399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp229403 : Nat.Prime 229403 := by norm_num
theorem hc1229403 : (K28Cubic.c1 : ZMod 229403) ≠ 0 := by decide
theorem hpExp229403 : ¬ 229403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 229403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp229409 : Nat.Prime 229409 := by norm_num
theorem hc1229409 : (K28Cubic.c1 : ZMod 229409) ≠ 0 := by decide
theorem hpExp229409 : ¬ 229409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 229409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp229423 : Nat.Prime 229423 := by norm_num
theorem hc1229423 : (K28Cubic.c1 : ZMod 229423) ≠ 0 := by decide
theorem hpExp229423 : ¬ 229423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 229423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp229433 : Nat.Prime 229433 := by norm_num
theorem hc1229433 : (K28Cubic.c1 : ZMod 229433) ≠ 0 := by decide
theorem hpExp229433 : ¬ 229433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 229433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp229469 : Nat.Prime 229469 := by norm_num
theorem hc1229469 : (K28Cubic.c1 : ZMod 229469) ≠ 0 := by decide
theorem hpExp229469 : ¬ 229469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 229469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp229507 : Nat.Prime 229507 := by norm_num
theorem hc1229507 : (K28Cubic.c1 : ZMod 229507) ≠ 0 := by decide
theorem hpExp229507 : ¬ 229507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 229507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp229519 : Nat.Prime 229519 := by norm_num
theorem hc1229519 : (K28Cubic.c1 : ZMod 229519) ≠ 0 := by decide
theorem hpExp229519 : ¬ 229519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 229519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp229529 : Nat.Prime 229529 := by norm_num
theorem hc1229529 : (K28Cubic.c1 : ZMod 229529) ≠ 0 := by decide
theorem hpExp229529 : ¬ 229529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 229529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp229547 : Nat.Prime 229547 := by norm_num
theorem hc1229547 : (K28Cubic.c1 : ZMod 229547) ≠ 0 := by decide
theorem hpExp229547 : ¬ 229547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 229547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp229561 : Nat.Prime 229561 := by norm_num
theorem hc1229561 : (K28Cubic.c1 : ZMod 229561) ≠ 0 := by decide
theorem hpExp229561 : ¬ 229561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 229561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp229583 : Nat.Prime 229583 := by norm_num
theorem hc1229583 : (K28Cubic.c1 : ZMod 229583) ≠ 0 := by decide
theorem hpExp229583 : ¬ 229583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 229583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp229589 : Nat.Prime 229589 := by norm_num
theorem hc1229589 : (K28Cubic.c1 : ZMod 229589) ≠ 0 := by decide
theorem hpExp229589 : ¬ 229589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 229589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp229591 : Nat.Prime 229591 := by norm_num
theorem hc1229591 : (K28Cubic.c1 : ZMod 229591) ≠ 0 := by decide
theorem hpExp229591 : ¬ 229591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 229591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp229613 : Nat.Prime 229613 := by norm_num
theorem hc1229613 : (K28Cubic.c1 : ZMod 229613) ≠ 0 := by decide
theorem hpExp229613 : ¬ 229613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 229613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp229627 : Nat.Prime 229627 := by norm_num
theorem hc1229627 : (K28Cubic.c1 : ZMod 229627) ≠ 0 := by decide
theorem hpExp229627 : ¬ 229627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 229627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp229637 : Nat.Prime 229637 := by norm_num
theorem hc1229637 : (K28Cubic.c1 : ZMod 229637) ≠ 0 := by decide
theorem hpExp229637 : ¬ 229637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 229637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp229639 : Nat.Prime 229639 := by norm_num
theorem hc1229639 : (K28Cubic.c1 : ZMod 229639) ≠ 0 := by decide
theorem hpExp229639 : ¬ 229639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 229639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp229703 : Nat.Prime 229703 := by norm_num
theorem hc1229703 : (K28Cubic.c1 : ZMod 229703) ≠ 0 := by decide
theorem hpExp229703 : ¬ 229703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 229703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp229711 : Nat.Prime 229711 := by norm_num
theorem hc1229711 : (K28Cubic.c1 : ZMod 229711) ≠ 0 := by decide
theorem hpExp229711 : ¬ 229711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 229711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp229717 : Nat.Prime 229717 := by norm_num
theorem hc1229717 : (K28Cubic.c1 : ZMod 229717) ≠ 0 := by decide
theorem hpExp229717 : ¬ 229717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 229717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp229727 : Nat.Prime 229727 := by norm_num
theorem hc1229727 : (K28Cubic.c1 : ZMod 229727) ≠ 0 := by decide
theorem hpExp229727 : ¬ 229727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 229727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp229753 : Nat.Prime 229753 := by norm_num
theorem hc1229753 : (K28Cubic.c1 : ZMod 229753) ≠ 0 := by decide
theorem hpExp229753 : ¬ 229753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 229753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp229759 : Nat.Prime 229759 := by norm_num
theorem hc1229759 : (K28Cubic.c1 : ZMod 229759) ≠ 0 := by decide
theorem hpExp229759 : ¬ 229759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 229759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp229763 : Nat.Prime 229763 := by norm_num
theorem hc1229763 : (K28Cubic.c1 : ZMod 229763) ≠ 0 := by decide
theorem hpExp229763 : ¬ 229763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 229763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp229769 : Nat.Prime 229769 := by norm_num
theorem hc1229769 : (K28Cubic.c1 : ZMod 229769) ≠ 0 := by decide
theorem hpExp229769 : ¬ 229769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 229769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp229771 : Nat.Prime 229771 := by norm_num
theorem hc1229771 : (K28Cubic.c1 : ZMod 229771) ≠ 0 := by decide
theorem hpExp229771 : ¬ 229771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 229771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp229777 : Nat.Prime 229777 := by norm_num
theorem hc1229777 : (K28Cubic.c1 : ZMod 229777) ≠ 0 := by decide
theorem hpExp229777 : ¬ 229777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 229777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp229781 : Nat.Prime 229781 := by norm_num
theorem hc1229781 : (K28Cubic.c1 : ZMod 229781) ≠ 0 := by decide
theorem hpExp229781 : ¬ 229781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 229781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp229813 : Nat.Prime 229813 := by norm_num
theorem hc1229813 : (K28Cubic.c1 : ZMod 229813) ≠ 0 := by decide
theorem hpExp229813 : ¬ 229813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 229813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp229819 : Nat.Prime 229819 := by norm_num
theorem hc1229819 : (K28Cubic.c1 : ZMod 229819) ≠ 0 := by decide
theorem hpExp229819 : ¬ 229819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 229819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp229837 : Nat.Prime 229837 := by norm_num
theorem hc1229837 : (K28Cubic.c1 : ZMod 229837) ≠ 0 := by decide
theorem hpExp229837 : ¬ 229837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 229837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp229847 : Nat.Prime 229847 := by norm_num
theorem hc1229847 : (K28Cubic.c1 : ZMod 229847) ≠ 0 := by decide
theorem hpExp229847 : ¬ 229847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 229847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp229849 : Nat.Prime 229849 := by norm_num
theorem hc1229849 : (K28Cubic.c1 : ZMod 229849) ≠ 0 := by decide
theorem hpExp229849 : ¬ 229849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 229849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp229897 : Nat.Prime 229897 := by norm_num
theorem hc1229897 : (K28Cubic.c1 : ZMod 229897) ≠ 0 := by decide
theorem hpExp229897 : ¬ 229897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 229897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp229903 : Nat.Prime 229903 := by norm_num
theorem hc1229903 : (K28Cubic.c1 : ZMod 229903) ≠ 0 := by decide
theorem hpExp229903 : ¬ 229903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 229903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp229937 : Nat.Prime 229937 := by norm_num
theorem hc1229937 : (K28Cubic.c1 : ZMod 229937) ≠ 0 := by decide
theorem hpExp229937 : ¬ 229937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 229937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp229939 : Nat.Prime 229939 := by norm_num
theorem hc1229939 : (K28Cubic.c1 : ZMod 229939) ≠ 0 := by decide
theorem hpExp229939 : ¬ 229939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 229939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp229949 : Nat.Prime 229949 := by norm_num
theorem hc1229949 : (K28Cubic.c1 : ZMod 229949) ≠ 0 := by decide
theorem hpExp229949 : ¬ 229949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 229949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp229961 : Nat.Prime 229961 := by norm_num
theorem hc1229961 : (K28Cubic.c1 : ZMod 229961) ≠ 0 := by decide
theorem hpExp229961 : ¬ 229961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 229961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp229963 : Nat.Prime 229963 := by norm_num
theorem hc1229963 : (K28Cubic.c1 : ZMod 229963) ≠ 0 := by decide
theorem hpExp229963 : ¬ 229963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 229963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp230003 : Nat.Prime 230003 := by norm_num
theorem hc1230003 : (K28Cubic.c1 : ZMod 230003) ≠ 0 := by decide
theorem hpExp230003 : ¬ 230003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 230003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp230017 : Nat.Prime 230017 := by norm_num
theorem hc1230017 : (K28Cubic.c1 : ZMod 230017) ≠ 0 := by decide
theorem hpExp230017 : ¬ 230017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 230017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp230047 : Nat.Prime 230047 := by norm_num
theorem hc1230047 : (K28Cubic.c1 : ZMod 230047) ≠ 0 := by decide
theorem hpExp230047 : ¬ 230047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 230047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp230059 : Nat.Prime 230059 := by norm_num
theorem hc1230059 : (K28Cubic.c1 : ZMod 230059) ≠ 0 := by decide
theorem hpExp230059 : ¬ 230059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 230059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp230063 : Nat.Prime 230063 := by norm_num
theorem hc1230063 : (K28Cubic.c1 : ZMod 230063) ≠ 0 := by decide
theorem hpExp230063 : ¬ 230063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 230063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp230077 : Nat.Prime 230077 := by norm_num
theorem hc1230077 : (K28Cubic.c1 : ZMod 230077) ≠ 0 := by decide
theorem hpExp230077 : ¬ 230077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 230077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp230081 : Nat.Prime 230081 := by norm_num
theorem hc1230081 : (K28Cubic.c1 : ZMod 230081) ≠ 0 := by decide
theorem hpExp230081 : ¬ 230081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 230081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp230089 : Nat.Prime 230089 := by norm_num
theorem hc1230089 : (K28Cubic.c1 : ZMod 230089) ≠ 0 := by decide
theorem hpExp230089 : ¬ 230089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 230089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp230101 : Nat.Prime 230101 := by norm_num
theorem hc1230101 : (K28Cubic.c1 : ZMod 230101) ≠ 0 := by decide
theorem hpExp230101 : ¬ 230101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 230101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp230107 : Nat.Prime 230107 := by norm_num
theorem hc1230107 : (K28Cubic.c1 : ZMod 230107) ≠ 0 := by decide
theorem hpExp230107 : ¬ 230107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 230107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp230117 : Nat.Prime 230117 := by norm_num
theorem hc1230117 : (K28Cubic.c1 : ZMod 230117) ≠ 0 := by decide
theorem hpExp230117 : ¬ 230117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 230117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp230123 : Nat.Prime 230123 := by norm_num
theorem hc1230123 : (K28Cubic.c1 : ZMod 230123) ≠ 0 := by decide
theorem hpExp230123 : ¬ 230123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 230123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp230137 : Nat.Prime 230137 := by norm_num
theorem hc1230137 : (K28Cubic.c1 : ZMod 230137) ≠ 0 := by decide
theorem hpExp230137 : ¬ 230137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 230137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp230143 : Nat.Prime 230143 := by norm_num
theorem hc1230143 : (K28Cubic.c1 : ZMod 230143) ≠ 0 := by decide
theorem hpExp230143 : ¬ 230143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 230143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp230203 : Nat.Prime 230203 := by norm_num
theorem hc1230203 : (K28Cubic.c1 : ZMod 230203) ≠ 0 := by decide
theorem hpExp230203 : ¬ 230203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 230203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp230213 : Nat.Prime 230213 := by norm_num
theorem hc1230213 : (K28Cubic.c1 : ZMod 230213) ≠ 0 := by decide
theorem hpExp230213 : ¬ 230213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 230213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp230221 : Nat.Prime 230221 := by norm_num
theorem hc1230221 : (K28Cubic.c1 : ZMod 230221) ≠ 0 := by decide
theorem hpExp230221 : ¬ 230221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 230221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp230233 : Nat.Prime 230233 := by norm_num
theorem hc1230233 : (K28Cubic.c1 : ZMod 230233) ≠ 0 := by decide
theorem hpExp230233 : ¬ 230233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 230233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp230239 : Nat.Prime 230239 := by norm_num
theorem hc1230239 : (K28Cubic.c1 : ZMod 230239) ≠ 0 := by decide
theorem hpExp230239 : ¬ 230239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 230239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp230257 : Nat.Prime 230257 := by norm_num
theorem hc1230257 : (K28Cubic.c1 : ZMod 230257) ≠ 0 := by decide
theorem hpExp230257 : ¬ 230257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 230257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp230273 : Nat.Prime 230273 := by norm_num
theorem hc1230273 : (K28Cubic.c1 : ZMod 230273) ≠ 0 := by decide
theorem hpExp230273 : ¬ 230273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 230273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp230281 : Nat.Prime 230281 := by norm_num
theorem hc1230281 : (K28Cubic.c1 : ZMod 230281) ≠ 0 := by decide
theorem hpExp230281 : ¬ 230281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 230281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp230303 : Nat.Prime 230303 := by norm_num
theorem hc1230303 : (K28Cubic.c1 : ZMod 230303) ≠ 0 := by decide
theorem hpExp230303 : ¬ 230303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 230303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp230309 : Nat.Prime 230309 := by norm_num
theorem hc1230309 : (K28Cubic.c1 : ZMod 230309) ≠ 0 := by decide
theorem hpExp230309 : ¬ 230309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 230309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp230311 : Nat.Prime 230311 := by norm_num
theorem hc1230311 : (K28Cubic.c1 : ZMod 230311) ≠ 0 := by decide
theorem hpExp230311 : ¬ 230311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 230311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp230353 : Nat.Prime 230353 := by norm_num
theorem hc1230353 : (K28Cubic.c1 : ZMod 230353) ≠ 0 := by decide
theorem hpExp230353 : ¬ 230353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 230353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp230369 : Nat.Prime 230369 := by norm_num
theorem hc1230369 : (K28Cubic.c1 : ZMod 230369) ≠ 0 := by decide
theorem hpExp230369 : ¬ 230369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 230369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp230383 : Nat.Prime 230383 := by norm_num
theorem hc1230383 : (K28Cubic.c1 : ZMod 230383) ≠ 0 := by decide
theorem hpExp230383 : ¬ 230383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 230383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp230449 : Nat.Prime 230449 := by norm_num
theorem hc1230449 : (K28Cubic.c1 : ZMod 230449) ≠ 0 := by decide
theorem hpExp230449 : ¬ 230449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 230449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp230453 : Nat.Prime 230453 := by norm_num
theorem hc1230453 : (K28Cubic.c1 : ZMod 230453) ≠ 0 := by decide
theorem hpExp230453 : ¬ 230453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 230453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp230471 : Nat.Prime 230471 := by norm_num
theorem hc1230471 : (K28Cubic.c1 : ZMod 230471) ≠ 0 := by decide
theorem hpExp230471 : ¬ 230471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 230471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp230479 : Nat.Prime 230479 := by norm_num
theorem hc1230479 : (K28Cubic.c1 : ZMod 230479) ≠ 0 := by decide
theorem hpExp230479 : ¬ 230479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 230479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp230501 : Nat.Prime 230501 := by norm_num
theorem hc1230501 : (K28Cubic.c1 : ZMod 230501) ≠ 0 := by decide
theorem hpExp230501 : ¬ 230501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 230501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp230551 : Nat.Prime 230551 := by norm_num
theorem hc1230551 : (K28Cubic.c1 : ZMod 230551) ≠ 0 := by decide
theorem hpExp230551 : ¬ 230551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 230551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp230567 : Nat.Prime 230567 := by norm_num
theorem hc1230567 : (K28Cubic.c1 : ZMod 230567) ≠ 0 := by decide
theorem hpExp230567 : ¬ 230567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 230567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp230597 : Nat.Prime 230597 := by norm_num
theorem hc1230597 : (K28Cubic.c1 : ZMod 230597) ≠ 0 := by decide
theorem hpExp230597 : ¬ 230597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 230597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp230611 : Nat.Prime 230611 := by norm_num
theorem hc1230611 : (K28Cubic.c1 : ZMod 230611) ≠ 0 := by decide
theorem hpExp230611 : ¬ 230611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 230611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp230647 : Nat.Prime 230647 := by norm_num
theorem hc1230647 : (K28Cubic.c1 : ZMod 230647) ≠ 0 := by decide
theorem hpExp230647 : ¬ 230647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 230647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp230663 : Nat.Prime 230663 := by norm_num
theorem hc1230663 : (K28Cubic.c1 : ZMod 230663) ≠ 0 := by decide
theorem hpExp230663 : ¬ 230663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 230663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp230683 : Nat.Prime 230683 := by norm_num
theorem hc1230683 : (K28Cubic.c1 : ZMod 230683) ≠ 0 := by decide
theorem hpExp230683 : ¬ 230683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 230683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp230693 : Nat.Prime 230693 := by norm_num
theorem hc1230693 : (K28Cubic.c1 : ZMod 230693) ≠ 0 := by decide
theorem hpExp230693 : ¬ 230693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 230693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp230719 : Nat.Prime 230719 := by norm_num
theorem hc1230719 : (K28Cubic.c1 : ZMod 230719) ≠ 0 := by decide
theorem hpExp230719 : ¬ 230719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 230719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block20224

/-- Raw-root certificates 20224 through 20479; original columns are stored explicitly. -/
def cert20224 : Fin 256 → RootCert := ![
  { original := ⟨20241, by norm_num⟩, p := 227629, hp := Block20224.hp227629, r := 31938, t := 166107, hrt := by decide, hc1 := Block20224.hc1227629, hpExp := Block20224.hpExp227629, ht := by decide },
  { original := ⟨20242, by norm_num⟩, p := 227629, hp := Block20224.hp227629, r := 70959, t := 106870, hrt := by decide, hc1 := Block20224.hc1227629, hpExp := Block20224.hpExp227629, ht := by decide },
  { original := ⟨20243, by norm_num⟩, p := 227629, hp := Block20224.hp227629, r := 155305, t := 182281, hrt := by decide, hc1 := Block20224.hc1227629, hpExp := Block20224.hpExp227629, ht := by decide },
  { original := ⟨20244, by norm_num⟩, p := 227651, hp := Block20224.hp227651, r := 208448, t := 223521, hrt := by decide, hc1 := Block20224.hc1227651, hpExp := Block20224.hpExp227651, ht := by decide },
  { original := ⟨20245, by norm_num⟩, p := 227653, hp := Block20224.hp227653, r := 27048, t := 72599, hrt := by decide, hc1 := Block20224.hc1227653, hpExp := Block20224.hpExp227653, ht := by decide },
  { original := ⟨20246, by norm_num⟩, p := 227653, hp := Block20224.hp227653, r := 45884, t := 158236, hrt := by decide, hc1 := Block20224.hc1227653, hpExp := Block20224.hpExp227653, ht := by decide },
  { original := ⟨20247, by norm_num⟩, p := 227653, hp := Block20224.hp227653, r := 56457, t := 224471, hrt := by decide, hc1 := Block20224.hc1227653, hpExp := Block20224.hpExp227653, ht := by decide },
  { original := ⟨20248, by norm_num⟩, p := 227663, hp := Block20224.hp227663, r := 66835, t := 144153, hrt := by decide, hc1 := Block20224.hc1227663, hpExp := Block20224.hpExp227663, ht := by decide },
  { original := ⟨20249, by norm_num⟩, p := 227663, hp := Block20224.hp227663, r := 68350, t := 20466, hrt := by decide, hc1 := Block20224.hc1227663, hpExp := Block20224.hpExp227663, ht := by decide },
  { original := ⟨20250, by norm_num⟩, p := 227663, hp := Block20224.hp227663, r := 132341, t := 63044, hrt := by decide, hc1 := Block20224.hc1227663, hpExp := Block20224.hpExp227663, ht := by decide },
  { original := ⟨20251, by norm_num⟩, p := 227693, hp := Block20224.hp227693, r := 88724, t := 204189, hrt := by decide, hc1 := Block20224.hc1227693, hpExp := Block20224.hpExp227693, ht := by decide },
  { original := ⟨20252, by norm_num⟩, p := 227693, hp := Block20224.hp227693, r := 167613, t := 180959, hrt := by decide, hc1 := Block20224.hc1227693, hpExp := Block20224.hpExp227693, ht := by decide },
  { original := ⟨20253, by norm_num⟩, p := 227693, hp := Block20224.hp227693, r := 171520, t := 70238, hrt := by decide, hc1 := Block20224.hc1227693, hpExp := Block20224.hpExp227693, ht := by decide },
  { original := ⟨20254, by norm_num⟩, p := 227699, hp := Block20224.hp227699, r := 198590, t := 196367, hrt := by decide, hc1 := Block20224.hc1227699, hpExp := Block20224.hpExp227699, ht := by decide },
  { original := ⟨20255, by norm_num⟩, p := 227707, hp := Block20224.hp227707, r := 208009, t := 69266, hrt := by decide, hc1 := Block20224.hc1227707, hpExp := Block20224.hpExp227707, ht := by decide },
  { original := ⟨20256, by norm_num⟩, p := 227719, hp := Block20224.hp227719, r := 117504, t := 150837, hrt := by decide, hc1 := Block20224.hc1227719, hpExp := Block20224.hpExp227719, ht := by decide },
  { original := ⟨20257, by norm_num⟩, p := 227789, hp := Block20224.hp227789, r := 117212, t := 166011, hrt := by decide, hc1 := Block20224.hc1227789, hpExp := Block20224.hpExp227789, ht := by decide },
  { original := ⟨20258, by norm_num⟩, p := 227797, hp := Block20224.hp227797, r := 137099, t := 156015, hrt := by decide, hc1 := Block20224.hc1227797, hpExp := Block20224.hpExp227797, ht := by decide },
  { original := ⟨20259, by norm_num⟩, p := 227827, hp := Block20224.hp227827, r := 151699, t := 16273, hrt := by decide, hc1 := Block20224.hc1227827, hpExp := Block20224.hpExp227827, ht := by decide },
  { original := ⟨20260, by norm_num⟩, p := 227849, hp := Block20224.hp227849, r := 13187, t := 159409, hrt := by decide, hc1 := Block20224.hc1227849, hpExp := Block20224.hpExp227849, ht := by decide },
  { original := ⟨20261, by norm_num⟩, p := 227849, hp := Block20224.hp227849, r := 16184, t := 50570, hrt := by decide, hc1 := Block20224.hc1227849, hpExp := Block20224.hpExp227849, ht := by decide },
  { original := ⟨20262, by norm_num⟩, p := 227849, hp := Block20224.hp227849, r := 34257, t := 17870, hrt := by decide, hc1 := Block20224.hc1227849, hpExp := Block20224.hpExp227849, ht := by decide },
  { original := ⟨20263, by norm_num⟩, p := 227869, hp := Block20224.hp227869, r := 17488, t := 81719, hrt := by decide, hc1 := Block20224.hc1227869, hpExp := Block20224.hpExp227869, ht := by decide },
  { original := ⟨20264, by norm_num⟩, p := 227893, hp := Block20224.hp227893, r := 112549, t := 56740, hrt := by decide, hc1 := Block20224.hc1227893, hpExp := Block20224.hpExp227893, ht := by decide },
  { original := ⟨20265, by norm_num⟩, p := 227947, hp := Block20224.hp227947, r := 172983, t := 136550, hrt := by decide, hc1 := Block20224.hc1227947, hpExp := Block20224.hpExp227947, ht := by decide },
  { original := ⟨20266, by norm_num⟩, p := 227951, hp := Block20224.hp227951, r := 120688, t := 4582, hrt := by decide, hc1 := Block20224.hc1227951, hpExp := Block20224.hpExp227951, ht := by decide },
  { original := ⟨20267, by norm_num⟩, p := 227977, hp := Block20224.hp227977, r := 81844, t := 154652, hrt := by decide, hc1 := Block20224.hc1227977, hpExp := Block20224.hpExp227977, ht := by decide },
  { original := ⟨20268, by norm_num⟩, p := 227977, hp := Block20224.hp227977, r := 92704, t := 113635, hrt := by decide, hc1 := Block20224.hc1227977, hpExp := Block20224.hpExp227977, ht := by decide },
  { original := ⟨20269, by norm_num⟩, p := 227977, hp := Block20224.hp227977, r := 104028, t := 187667, hrt := by decide, hc1 := Block20224.hc1227977, hpExp := Block20224.hpExp227977, ht := by decide },
  { original := ⟨20270, by norm_num⟩, p := 227989, hp := Block20224.hp227989, r := 214072, t := 142607, hrt := by decide, hc1 := Block20224.hc1227989, hpExp := Block20224.hpExp227989, ht := by decide },
  { original := ⟨20271, by norm_num⟩, p := 227993, hp := Block20224.hp227993, r := 94083, t := 38075, hrt := by decide, hc1 := Block20224.hc1227993, hpExp := Block20224.hpExp227993, ht := by decide },
  { original := ⟨20272, by norm_num⟩, p := 228013, hp := Block20224.hp228013, r := 9472, t := 205251, hrt := by decide, hc1 := Block20224.hc1228013, hpExp := Block20224.hpExp228013, ht := by decide },
  { original := ⟨20273, by norm_num⟩, p := 228023, hp := Block20224.hp228023, r := 91263, t := 65375, hrt := by decide, hc1 := Block20224.hc1228023, hpExp := Block20224.hpExp228023, ht := by decide },
  { original := ⟨20274, by norm_num⟩, p := 228049, hp := Block20224.hp228049, r := 91091, t := 222732, hrt := by decide, hc1 := Block20224.hc1228049, hpExp := Block20224.hpExp228049, ht := by decide },
  { original := ⟨20275, by norm_num⟩, p := 228061, hp := Block20224.hp228061, r := 203827, t := 167179, hrt := by decide, hc1 := Block20224.hc1228061, hpExp := Block20224.hpExp228061, ht := by decide },
  { original := ⟨20276, by norm_num⟩, p := 228077, hp := Block20224.hp228077, r := 164489, t := 37695, hrt := by decide, hc1 := Block20224.hc1228077, hpExp := Block20224.hpExp228077, ht := by decide },
  { original := ⟨20277, by norm_num⟩, p := 228103, hp := Block20224.hp228103, r := 79506, t := 72895, hrt := by decide, hc1 := Block20224.hc1228103, hpExp := Block20224.hpExp228103, ht := by decide },
  { original := ⟨20278, by norm_num⟩, p := 228113, hp := Block20224.hp228113, r := 14901, t := 53576, hrt := by decide, hc1 := Block20224.hc1228113, hpExp := Block20224.hpExp228113, ht := by decide },
  { original := ⟨20279, by norm_num⟩, p := 228127, hp := Block20224.hp228127, r := 39817, t := 82284, hrt := by decide, hc1 := Block20224.hc1228127, hpExp := Block20224.hpExp228127, ht := by decide },
  { original := ⟨20280, by norm_num⟩, p := 228131, hp := Block20224.hp228131, r := 180047, t := 139472, hrt := by decide, hc1 := Block20224.hc1228131, hpExp := Block20224.hpExp228131, ht := by decide },
  { original := ⟨20281, by norm_num⟩, p := 228139, hp := Block20224.hp228139, r := 126411, t := 189457, hrt := by decide, hc1 := Block20224.hc1228139, hpExp := Block20224.hpExp228139, ht := by decide },
  { original := ⟨20282, by norm_num⟩, p := 228139, hp := Block20224.hp228139, r := 177138, t := 192705, hrt := by decide, hc1 := Block20224.hc1228139, hpExp := Block20224.hpExp228139, ht := by decide },
  { original := ⟨20283, by norm_num⟩, p := 228139, hp := Block20224.hp228139, r := 183922, t := 74116, hrt := by decide, hc1 := Block20224.hc1228139, hpExp := Block20224.hpExp228139, ht := by decide },
  { original := ⟨20284, by norm_num⟩, p := 228181, hp := Block20224.hp228181, r := 32915, t := 125887, hrt := by decide, hc1 := Block20224.hc1228181, hpExp := Block20224.hpExp228181, ht := by decide },
  { original := ⟨20285, by norm_num⟩, p := 228197, hp := Block20224.hp228197, r := 4580, t := 133073, hrt := by decide, hc1 := Block20224.hc1228197, hpExp := Block20224.hpExp228197, ht := by decide },
  { original := ⟨20286, by norm_num⟩, p := 228197, hp := Block20224.hp228197, r := 207409, t := 200113, hrt := by decide, hc1 := Block20224.hc1228197, hpExp := Block20224.hpExp228197, ht := by decide },
  { original := ⟨20287, by norm_num⟩, p := 228197, hp := Block20224.hp228197, r := 225209, t := 123208, hrt := by decide, hc1 := Block20224.hc1228197, hpExp := Block20224.hpExp228197, ht := by decide },
  { original := ⟨20288, by norm_num⟩, p := 228199, hp := Block20224.hp228199, r := 146382, t := 141782, hrt := by decide, hc1 := Block20224.hc1228199, hpExp := Block20224.hpExp228199, ht := by decide },
  { original := ⟨20289, by norm_num⟩, p := 228199, hp := Block20224.hp228199, r := 201614, t := 6812, hrt := by decide, hc1 := Block20224.hc1228199, hpExp := Block20224.hpExp228199, ht := by decide },
  { original := ⟨20290, by norm_num⟩, p := 228199, hp := Block20224.hp228199, r := 210652, t := 79605, hrt := by decide, hc1 := Block20224.hc1228199, hpExp := Block20224.hpExp228199, ht := by decide },
  { original := ⟨20291, by norm_num⟩, p := 228203, hp := Block20224.hp228203, r := 19989, t := 209501, hrt := by decide, hc1 := Block20224.hc1228203, hpExp := Block20224.hpExp228203, ht := by decide },
  { original := ⟨20292, by norm_num⟩, p := 228223, hp := Block20224.hp228223, r := 32269, t := 34618, hrt := by decide, hc1 := Block20224.hc1228223, hpExp := Block20224.hpExp228223, ht := by decide },
  { original := ⟨20293, by norm_num⟩, p := 228223, hp := Block20224.hp228223, r := 196497, t := 54012, hrt := by decide, hc1 := Block20224.hc1228223, hpExp := Block20224.hpExp228223, ht := by decide },
  { original := ⟨20294, by norm_num⟩, p := 228223, hp := Block20224.hp228223, r := 210496, t := 139593, hrt := by decide, hc1 := Block20224.hc1228223, hpExp := Block20224.hpExp228223, ht := by decide },
  { original := ⟨20295, by norm_num⟩, p := 228251, hp := Block20224.hp228251, r := 185546, t := 31378, hrt := by decide, hc1 := Block20224.hc1228251, hpExp := Block20224.hpExp228251, ht := by decide },
  { original := ⟨20296, by norm_num⟩, p := 228257, hp := Block20224.hp228257, r := 207102, t := 11642, hrt := by decide, hc1 := Block20224.hc1228257, hpExp := Block20224.hpExp228257, ht := by decide },
  { original := ⟨20297, by norm_num⟩, p := 228281, hp := Block20224.hp228281, r := 12162, t := 108797, hrt := by decide, hc1 := Block20224.hc1228281, hpExp := Block20224.hpExp228281, ht := by decide },
  { original := ⟨20298, by norm_num⟩, p := 228281, hp := Block20224.hp228281, r := 66812, t := 127213, hrt := by decide, hc1 := Block20224.hc1228281, hpExp := Block20224.hpExp228281, ht := by decide },
  { original := ⟨20299, by norm_num⟩, p := 228281, hp := Block20224.hp228281, r := 84602, t := 220552, hrt := by decide, hc1 := Block20224.hc1228281, hpExp := Block20224.hpExp228281, ht := by decide },
  { original := ⟨20300, by norm_num⟩, p := 228307, hp := Block20224.hp228307, r := 193659, t := 39676, hrt := by decide, hc1 := Block20224.hc1228307, hpExp := Block20224.hpExp228307, ht := by decide },
  { original := ⟨20301, by norm_num⟩, p := 228311, hp := Block20224.hp228311, r := 33626, t := 182750, hrt := by decide, hc1 := Block20224.hc1228311, hpExp := Block20224.hpExp228311, ht := by decide },
  { original := ⟨20302, by norm_num⟩, p := 228311, hp := Block20224.hp228311, r := 75929, t := 192098, hrt := by decide, hc1 := Block20224.hc1228311, hpExp := Block20224.hpExp228311, ht := by decide },
  { original := ⟨20303, by norm_num⟩, p := 228311, hp := Block20224.hp228311, r := 104808, t := 81774, hrt := by decide, hc1 := Block20224.hc1228311, hpExp := Block20224.hpExp228311, ht := by decide },
  { original := ⟨20304, by norm_num⟩, p := 228341, hp := Block20224.hp228341, r := 133596, t := 162615, hrt := by decide, hc1 := Block20224.hc1228341, hpExp := Block20224.hpExp228341, ht := by decide },
  { original := ⟨20305, by norm_num⟩, p := 228353, hp := Block20224.hp228353, r := 185673, t := 132137, hrt := by decide, hc1 := Block20224.hc1228353, hpExp := Block20224.hpExp228353, ht := by decide },
  { original := ⟨20306, by norm_num⟩, p := 228359, hp := Block20224.hp228359, r := 35996, t := 148694, hrt := by decide, hc1 := Block20224.hc1228359, hpExp := Block20224.hpExp228359, ht := by decide },
  { original := ⟨20307, by norm_num⟩, p := 228359, hp := Block20224.hp228359, r := 43649, t := 37765, hrt := by decide, hc1 := Block20224.hc1228359, hpExp := Block20224.hpExp228359, ht := by decide },
  { original := ⟨20308, by norm_num⟩, p := 228359, hp := Block20224.hp228359, r := 217040, t := 41900, hrt := by decide, hc1 := Block20224.hc1228359, hpExp := Block20224.hpExp228359, ht := by decide },
  { original := ⟨20309, by norm_num⟩, p := 228383, hp := Block20224.hp228383, r := 141312, t := 83563, hrt := by decide, hc1 := Block20224.hc1228383, hpExp := Block20224.hpExp228383, ht := by decide },
  { original := ⟨20310, by norm_num⟩, p := 228409, hp := Block20224.hp228409, r := 8668, t := 122628, hrt := by decide, hc1 := Block20224.hc1228409, hpExp := Block20224.hpExp228409, ht := by decide },
  { original := ⟨20311, by norm_num⟩, p := 228443, hp := Block20224.hp228443, r := 69482, t := 166621, hrt := by decide, hc1 := Block20224.hc1228443, hpExp := Block20224.hpExp228443, ht := by decide },
  { original := ⟨20312, by norm_num⟩, p := 228451, hp := Block20224.hp228451, r := 78812, t := 166517, hrt := by decide, hc1 := Block20224.hc1228451, hpExp := Block20224.hpExp228451, ht := by decide },
  { original := ⟨20313, by norm_num⟩, p := 228457, hp := Block20224.hp228457, r := 14938, t := 206966, hrt := by decide, hc1 := Block20224.hc1228457, hpExp := Block20224.hpExp228457, ht := by decide },
  { original := ⟨20314, by norm_num⟩, p := 228457, hp := Block20224.hp228457, r := 169802, t := 204684, hrt := by decide, hc1 := Block20224.hc1228457, hpExp := Block20224.hpExp228457, ht := by decide },
  { original := ⟨20315, by norm_num⟩, p := 228457, hp := Block20224.hp228457, r := 208639, t := 45264, hrt := by decide, hc1 := Block20224.hc1228457, hpExp := Block20224.hpExp228457, ht := by decide },
  { original := ⟨20316, by norm_num⟩, p := 228517, hp := Block20224.hp228517, r := 35575, t := 140529, hrt := by decide, hc1 := Block20224.hc1228517, hpExp := Block20224.hpExp228517, ht := by decide },
  { original := ⟨20317, by norm_num⟩, p := 228521, hp := Block20224.hp228521, r := 68384, t := 150532, hrt := by decide, hc1 := Block20224.hc1228521, hpExp := Block20224.hpExp228521, ht := by decide },
  { original := ⟨20318, by norm_num⟩, p := 228521, hp := Block20224.hp228521, r := 89320, t := 81547, hrt := by decide, hc1 := Block20224.hc1228521, hpExp := Block20224.hpExp228521, ht := by decide },
  { original := ⟨20319, by norm_num⟩, p := 228521, hp := Block20224.hp228521, r := 156705, t := 224963, hrt := by decide, hc1 := Block20224.hc1228521, hpExp := Block20224.hpExp228521, ht := by decide },
  { original := ⟨20320, by norm_num⟩, p := 228523, hp := Block20224.hp228523, r := 152211, t := 125976, hrt := by decide, hc1 := Block20224.hc1228523, hpExp := Block20224.hpExp228523, ht := by decide },
  { original := ⟨20321, by norm_num⟩, p := 228539, hp := Block20224.hp228539, r := 114318, t := 221479, hrt := by decide, hc1 := Block20224.hc1228539, hpExp := Block20224.hpExp228539, ht := by decide },
  { original := ⟨20322, by norm_num⟩, p := 228577, hp := Block20224.hp228577, r := 177400, t := 15001, hrt := by decide, hc1 := Block20224.hc1228577, hpExp := Block20224.hpExp228577, ht := by decide },
  { original := ⟨20323, by norm_num⟩, p := 228581, hp := Block20224.hp228581, r := 164653, t := 44776, hrt := by decide, hc1 := Block20224.hc1228581, hpExp := Block20224.hpExp228581, ht := by decide },
  { original := ⟨20324, by norm_num⟩, p := 228587, hp := Block20224.hp228587, r := 40670, t := 36598, hrt := by decide, hc1 := Block20224.hc1228587, hpExp := Block20224.hpExp228587, ht := by decide },
  { original := ⟨20325, by norm_num⟩, p := 228611, hp := Block20224.hp228611, r := 141677, t := 111412, hrt := by decide, hc1 := Block20224.hc1228611, hpExp := Block20224.hpExp228611, ht := by decide },
  { original := ⟨20326, by norm_num⟩, p := 228619, hp := Block20224.hp228619, r := 150189, t := 136788, hrt := by decide, hc1 := Block20224.hc1228619, hpExp := Block20224.hpExp228619, ht := by decide },
  { original := ⟨20327, by norm_num⟩, p := 228619, hp := Block20224.hp228619, r := 152253, t := 1869, hrt := by decide, hc1 := Block20224.hc1228619, hpExp := Block20224.hpExp228619, ht := by decide },
  { original := ⟨20328, by norm_num⟩, p := 228619, hp := Block20224.hp228619, r := 153442, t := 89962, hrt := by decide, hc1 := Block20224.hc1228619, hpExp := Block20224.hpExp228619, ht := by decide },
  { original := ⟨20329, by norm_num⟩, p := 228677, hp := Block20224.hp228677, r := 13214, t := 177540, hrt := by decide, hc1 := Block20224.hc1228677, hpExp := Block20224.hpExp228677, ht := by decide },
  { original := ⟨20330, by norm_num⟩, p := 228677, hp := Block20224.hp228677, r := 137504, t := 220145, hrt := by decide, hc1 := Block20224.hc1228677, hpExp := Block20224.hpExp228677, ht := by decide },
  { original := ⟨20331, by norm_num⟩, p := 228677, hp := Block20224.hp228677, r := 173967, t := 59669, hrt := by decide, hc1 := Block20224.hc1228677, hpExp := Block20224.hpExp228677, ht := by decide },
  { original := ⟨20332, by norm_num⟩, p := 228713, hp := Block20224.hp228713, r := 66155, t := 1761, hrt := by decide, hc1 := Block20224.hc1228713, hpExp := Block20224.hpExp228713, ht := by decide },
  { original := ⟨20333, by norm_num⟩, p := 228731, hp := Block20224.hp228731, r := 577, t := 99507, hrt := by decide, hc1 := Block20224.hc1228731, hpExp := Block20224.hpExp228731, ht := by decide },
  { original := ⟨20334, by norm_num⟩, p := 228733, hp := Block20224.hp228733, r := 9965, t := 68668, hrt := by decide, hc1 := Block20224.hc1228733, hpExp := Block20224.hpExp228733, ht := by decide },
  { original := ⟨20335, by norm_num⟩, p := 228751, hp := Block20224.hp228751, r := 26862, t := 214980, hrt := by decide, hc1 := Block20224.hc1228751, hpExp := Block20224.hpExp228751, ht := by decide },
  { original := ⟨20336, by norm_num⟩, p := 228757, hp := Block20224.hp228757, r := 190117, t := 162218, hrt := by decide, hc1 := Block20224.hc1228757, hpExp := Block20224.hpExp228757, ht := by decide },
  { original := ⟨20337, by norm_num⟩, p := 228793, hp := Block20224.hp228793, r := 124000, t := 105751, hrt := by decide, hc1 := Block20224.hc1228793, hpExp := Block20224.hpExp228793, ht := by decide },
  { original := ⟨20338, by norm_num⟩, p := 228799, hp := Block20224.hp228799, r := 26160, t := 178585, hrt := by decide, hc1 := Block20224.hc1228799, hpExp := Block20224.hpExp228799, ht := by decide },
  { original := ⟨20339, by norm_num⟩, p := 228799, hp := Block20224.hp228799, r := 115493, t := 75375, hrt := by decide, hc1 := Block20224.hc1228799, hpExp := Block20224.hpExp228799, ht := by decide },
  { original := ⟨20340, by norm_num⟩, p := 228799, hp := Block20224.hp228799, r := 142298, t := 203638, hrt := by decide, hc1 := Block20224.hc1228799, hpExp := Block20224.hpExp228799, ht := by decide },
  { original := ⟨20341, by norm_num⟩, p := 228841, hp := Block20224.hp228841, r := 134525, t := 26789, hrt := by decide, hc1 := Block20224.hc1228841, hpExp := Block20224.hpExp228841, ht := by decide },
  { original := ⟨20342, by norm_num⟩, p := 228847, hp := Block20224.hp228847, r := 54282, t := 86089, hrt := by decide, hc1 := Block20224.hc1228847, hpExp := Block20224.hpExp228847, ht := by decide },
  { original := ⟨20343, by norm_num⟩, p := 228853, hp := Block20224.hp228853, r := 174130, t := 92369, hrt := by decide, hc1 := Block20224.hc1228853, hpExp := Block20224.hpExp228853, ht := by decide },
  { original := ⟨20344, by norm_num⟩, p := 228859, hp := Block20224.hp228859, r := 60429, t := 69612, hrt := by decide, hc1 := Block20224.hc1228859, hpExp := Block20224.hpExp228859, ht := by decide },
  { original := ⟨20345, by norm_num⟩, p := 228881, hp := Block20224.hp228881, r := 34097, t := 82304, hrt := by decide, hc1 := Block20224.hc1228881, hpExp := Block20224.hpExp228881, ht := by decide },
  { original := ⟨20346, by norm_num⟩, p := 228901, hp := Block20224.hp228901, r := 184522, t := 193041, hrt := by decide, hc1 := Block20224.hc1228901, hpExp := Block20224.hpExp228901, ht := by decide },
  { original := ⟨20347, by norm_num⟩, p := 228913, hp := Block20224.hp228913, r := 203454, t := 112199, hrt := by decide, hc1 := Block20224.hc1228913, hpExp := Block20224.hpExp228913, ht := by decide },
  { original := ⟨20348, by norm_num⟩, p := 228961, hp := Block20224.hp228961, r := 186704, t := 186163, hrt := by decide, hc1 := Block20224.hc1228961, hpExp := Block20224.hpExp228961, ht := by decide },
  { original := ⟨20349, by norm_num⟩, p := 228989, hp := Block20224.hp228989, r := 27037, t := 163956, hrt := by decide, hc1 := Block20224.hc1228989, hpExp := Block20224.hpExp228989, ht := by decide },
  { original := ⟨20350, by norm_num⟩, p := 228989, hp := Block20224.hp228989, r := 52956, t := 203584, hrt := by decide, hc1 := Block20224.hc1228989, hpExp := Block20224.hpExp228989, ht := by decide },
  { original := ⟨20351, by norm_num⟩, p := 228989, hp := Block20224.hp228989, r := 76296, t := 90438, hrt := by decide, hc1 := Block20224.hc1228989, hpExp := Block20224.hpExp228989, ht := by decide },
  { original := ⟨20352, by norm_num⟩, p := 229003, hp := Block20224.hp229003, r := 82106, t := 149423, hrt := by decide, hc1 := Block20224.hc1229003, hpExp := Block20224.hpExp229003, ht := by decide },
  { original := ⟨20353, by norm_num⟩, p := 229003, hp := Block20224.hp229003, r := 179823, t := 78616, hrt := by decide, hc1 := Block20224.hc1229003, hpExp := Block20224.hpExp229003, ht := by decide },
  { original := ⟨20354, by norm_num⟩, p := 229003, hp := Block20224.hp229003, r := 195349, t := 964, hrt := by decide, hc1 := Block20224.hc1229003, hpExp := Block20224.hpExp229003, ht := by decide },
  { original := ⟨20355, by norm_num⟩, p := 229027, hp := Block20224.hp229027, r := 27114, t := 209068, hrt := by decide, hc1 := Block20224.hc1229027, hpExp := Block20224.hpExp229027, ht := by decide },
  { original := ⟨20356, by norm_num⟩, p := 229027, hp := Block20224.hp229027, r := 156687, t := 23316, hrt := by decide, hc1 := Block20224.hc1229027, hpExp := Block20224.hpExp229027, ht := by decide },
  { original := ⟨20357, by norm_num⟩, p := 229027, hp := Block20224.hp229027, r := 181755, t := 225670, hrt := by decide, hc1 := Block20224.hc1229027, hpExp := Block20224.hpExp229027, ht := by decide },
  { original := ⟨20358, by norm_num⟩, p := 229037, hp := Block20224.hp229037, r := 149430, t := 79164, hrt := by decide, hc1 := Block20224.hc1229037, hpExp := Block20224.hpExp229037, ht := by decide },
  { original := ⟨20359, by norm_num⟩, p := 229081, hp := Block20224.hp229081, r := 52267, t := 11172, hrt := by decide, hc1 := Block20224.hc1229081, hpExp := Block20224.hpExp229081, ht := by decide },
  { original := ⟨20360, by norm_num⟩, p := 229081, hp := Block20224.hp229081, r := 65836, t := 173340, hrt := by decide, hc1 := Block20224.hc1229081, hpExp := Block20224.hpExp229081, ht := by decide },
  { original := ⟨20361, by norm_num⟩, p := 229081, hp := Block20224.hp229081, r := 222308, t := 44569, hrt := by decide, hc1 := Block20224.hc1229081, hpExp := Block20224.hpExp229081, ht := by decide },
  { original := ⟨20362, by norm_num⟩, p := 229093, hp := Block20224.hp229093, r := 67691, t := 36694, hrt := by decide, hc1 := Block20224.hc1229093, hpExp := Block20224.hpExp229093, ht := by decide },
  { original := ⟨20363, by norm_num⟩, p := 229133, hp := Block20224.hp229133, r := 16612, t := 225974, hrt := by decide, hc1 := Block20224.hc1229133, hpExp := Block20224.hpExp229133, ht := by decide },
  { original := ⟨20364, by norm_num⟩, p := 229139, hp := Block20224.hp229139, r := 162648, t := 146546, hrt := by decide, hc1 := Block20224.hc1229139, hpExp := Block20224.hpExp229139, ht := by decide },
  { original := ⟨20365, by norm_num⟩, p := 229157, hp := Block20224.hp229157, r := 98041, t := 19484, hrt := by decide, hc1 := Block20224.hc1229157, hpExp := Block20224.hpExp229157, ht := by decide },
  { original := ⟨20366, by norm_num⟩, p := 229171, hp := Block20224.hp229171, r := 19168, t := 4615, hrt := by decide, hc1 := Block20224.hc1229171, hpExp := Block20224.hpExp229171, ht := by decide },
  { original := ⟨20367, by norm_num⟩, p := 229189, hp := Block20224.hp229189, r := 111023, t := 154471, hrt := by decide, hc1 := Block20224.hc1229189, hpExp := Block20224.hpExp229189, ht := by decide },
  { original := ⟨20368, by norm_num⟩, p := 229213, hp := Block20224.hp229213, r := 201267, t := 173787, hrt := by decide, hc1 := Block20224.hc1229213, hpExp := Block20224.hpExp229213, ht := by decide },
  { original := ⟨20369, by norm_num⟩, p := 229223, hp := Block20224.hp229223, r := 13047, t := 92849, hrt := by decide, hc1 := Block20224.hc1229223, hpExp := Block20224.hpExp229223, ht := by decide },
  { original := ⟨20370, by norm_num⟩, p := 229249, hp := Block20224.hp229249, r := 14493, t := 80902, hrt := by decide, hc1 := Block20224.hc1229249, hpExp := Block20224.hpExp229249, ht := by decide },
  { original := ⟨20371, by norm_num⟩, p := 229253, hp := Block20224.hp229253, r := 60253, t := 192742, hrt := by decide, hc1 := Block20224.hc1229253, hpExp := Block20224.hpExp229253, ht := by decide },
  { original := ⟨20372, by norm_num⟩, p := 229267, hp := Block20224.hp229267, r := 229061, t := 98116, hrt := by decide, hc1 := Block20224.hc1229267, hpExp := Block20224.hpExp229267, ht := by decide },
  { original := ⟨20373, by norm_num⟩, p := 229283, hp := Block20224.hp229283, r := 140419, t := 96245, hrt := by decide, hc1 := Block20224.hc1229283, hpExp := Block20224.hpExp229283, ht := by decide },
  { original := ⟨20374, by norm_num⟩, p := 229321, hp := Block20224.hp229321, r := 25621, t := 68152, hrt := by decide, hc1 := Block20224.hc1229321, hpExp := Block20224.hpExp229321, ht := by decide },
  { original := ⟨20375, by norm_num⟩, p := 229351, hp := Block20224.hp229351, r := 194911, t := 151199, hrt := by decide, hc1 := Block20224.hc1229351, hpExp := Block20224.hpExp229351, ht := by decide },
  { original := ⟨20376, by norm_num⟩, p := 229373, hp := Block20224.hp229373, r := 109176, t := 173193, hrt := by decide, hc1 := Block20224.hc1229373, hpExp := Block20224.hpExp229373, ht := by decide },
  { original := ⟨20377, by norm_num⟩, p := 229399, hp := Block20224.hp229399, r := 72418, t := 23480, hrt := by decide, hc1 := Block20224.hc1229399, hpExp := Block20224.hpExp229399, ht := by decide },
  { original := ⟨20378, by norm_num⟩, p := 229399, hp := Block20224.hp229399, r := 121137, t := 168016, hrt := by decide, hc1 := Block20224.hc1229399, hpExp := Block20224.hpExp229399, ht := by decide },
  { original := ⟨20379, by norm_num⟩, p := 229399, hp := Block20224.hp229399, r := 143903, t := 37903, hrt := by decide, hc1 := Block20224.hc1229399, hpExp := Block20224.hpExp229399, ht := by decide },
  { original := ⟨20380, by norm_num⟩, p := 229403, hp := Block20224.hp229403, r := 34220, t := 92137, hrt := by decide, hc1 := Block20224.hc1229403, hpExp := Block20224.hpExp229403, ht := by decide },
  { original := ⟨20381, by norm_num⟩, p := 229403, hp := Block20224.hp229403, r := 168015, t := 109024, hrt := by decide, hc1 := Block20224.hc1229403, hpExp := Block20224.hpExp229403, ht := by decide },
  { original := ⟨20382, by norm_num⟩, p := 229403, hp := Block20224.hp229403, r := 197472, t := 28242, hrt := by decide, hc1 := Block20224.hc1229403, hpExp := Block20224.hpExp229403, ht := by decide },
  { original := ⟨20383, by norm_num⟩, p := 229409, hp := Block20224.hp229409, r := 67833, t := 32742, hrt := by decide, hc1 := Block20224.hc1229409, hpExp := Block20224.hpExp229409, ht := by decide },
  { original := ⟨20384, by norm_num⟩, p := 229423, hp := Block20224.hp229423, r := 113288, t := 82543, hrt := by decide, hc1 := Block20224.hc1229423, hpExp := Block20224.hpExp229423, ht := by decide },
  { original := ⟨20385, by norm_num⟩, p := 229433, hp := Block20224.hp229433, r := 23854, t := 36245, hrt := by decide, hc1 := Block20224.hc1229433, hpExp := Block20224.hpExp229433, ht := by decide },
  { original := ⟨20386, by norm_num⟩, p := 229433, hp := Block20224.hp229433, r := 180803, t := 174711, hrt := by decide, hc1 := Block20224.hc1229433, hpExp := Block20224.hpExp229433, ht := by decide },
  { original := ⟨20387, by norm_num⟩, p := 229433, hp := Block20224.hp229433, r := 202911, t := 18477, hrt := by decide, hc1 := Block20224.hc1229433, hpExp := Block20224.hpExp229433, ht := by decide },
  { original := ⟨20388, by norm_num⟩, p := 229469, hp := Block20224.hp229469, r := 219588, t := 191257, hrt := by decide, hc1 := Block20224.hc1229469, hpExp := Block20224.hpExp229469, ht := by decide },
  { original := ⟨20389, by norm_num⟩, p := 229507, hp := Block20224.hp229507, r := 55394, t := 133772, hrt := by decide, hc1 := Block20224.hc1229507, hpExp := Block20224.hpExp229507, ht := by decide },
  { original := ⟨20390, by norm_num⟩, p := 229519, hp := Block20224.hp229519, r := 189410, t := 102957, hrt := by decide, hc1 := Block20224.hc1229519, hpExp := Block20224.hpExp229519, ht := by decide },
  { original := ⟨20391, by norm_num⟩, p := 229529, hp := Block20224.hp229529, r := 94401, t := 95550, hrt := by decide, hc1 := Block20224.hc1229529, hpExp := Block20224.hpExp229529, ht := by decide },
  { original := ⟨20392, by norm_num⟩, p := 229547, hp := Block20224.hp229547, r := 37997, t := 192842, hrt := by decide, hc1 := Block20224.hc1229547, hpExp := Block20224.hpExp229547, ht := by decide },
  { original := ⟨20393, by norm_num⟩, p := 229561, hp := Block20224.hp229561, r := 63554, t := 153532, hrt := by decide, hc1 := Block20224.hc1229561, hpExp := Block20224.hpExp229561, ht := by decide },
  { original := ⟨20394, by norm_num⟩, p := 229583, hp := Block20224.hp229583, r := 108496, t := 133904, hrt := by decide, hc1 := Block20224.hc1229583, hpExp := Block20224.hpExp229583, ht := by decide },
  { original := ⟨20395, by norm_num⟩, p := 229589, hp := Block20224.hp229589, r := 27176, t := 225931, hrt := by decide, hc1 := Block20224.hc1229589, hpExp := Block20224.hpExp229589, ht := by decide },
  { original := ⟨20396, by norm_num⟩, p := 229591, hp := Block20224.hp229591, r := 184239, t := 202679, hrt := by decide, hc1 := Block20224.hc1229591, hpExp := Block20224.hpExp229591, ht := by decide },
  { original := ⟨20397, by norm_num⟩, p := 229613, hp := Block20224.hp229613, r := 56740, t := 105884, hrt := by decide, hc1 := Block20224.hc1229613, hpExp := Block20224.hpExp229613, ht := by decide },
  { original := ⟨20398, by norm_num⟩, p := 229613, hp := Block20224.hp229613, r := 110631, t := 174110, hrt := by decide, hc1 := Block20224.hc1229613, hpExp := Block20224.hpExp229613, ht := by decide },
  { original := ⟨20399, by norm_num⟩, p := 229613, hp := Block20224.hp229613, r := 169386, t := 179232, hrt := by decide, hc1 := Block20224.hc1229613, hpExp := Block20224.hpExp229613, ht := by decide },
  { original := ⟨20400, by norm_num⟩, p := 229627, hp := Block20224.hp229627, r := 172063, t := 11729, hrt := by decide, hc1 := Block20224.hc1229627, hpExp := Block20224.hpExp229627, ht := by decide },
  { original := ⟨20401, by norm_num⟩, p := 229637, hp := Block20224.hp229637, r := 2350, t := 163675, hrt := by decide, hc1 := Block20224.hc1229637, hpExp := Block20224.hpExp229637, ht := by decide },
  { original := ⟨20402, by norm_num⟩, p := 229639, hp := Block20224.hp229639, r := 124537, t := 180087, hrt := by decide, hc1 := Block20224.hc1229639, hpExp := Block20224.hpExp229639, ht := by decide },
  { original := ⟨20403, by norm_num⟩, p := 229639, hp := Block20224.hp229639, r := 148596, t := 174826, hrt := by decide, hc1 := Block20224.hc1229639, hpExp := Block20224.hpExp229639, ht := by decide },
  { original := ⟨20404, by norm_num⟩, p := 229639, hp := Block20224.hp229639, r := 187056, t := 104365, hrt := by decide, hc1 := Block20224.hc1229639, hpExp := Block20224.hpExp229639, ht := by decide },
  { original := ⟨20405, by norm_num⟩, p := 229703, hp := Block20224.hp229703, r := 961, t := 28628, hrt := by decide, hc1 := Block20224.hc1229703, hpExp := Block20224.hpExp229703, ht := by decide },
  { original := ⟨20406, by norm_num⟩, p := 229703, hp := Block20224.hp229703, r := 116429, t := 44865, hrt := by decide, hc1 := Block20224.hc1229703, hpExp := Block20224.hpExp229703, ht := by decide },
  { original := ⟨20407, by norm_num⟩, p := 229703, hp := Block20224.hp229703, r := 138220, t := 156210, hrt := by decide, hc1 := Block20224.hc1229703, hpExp := Block20224.hpExp229703, ht := by decide },
  { original := ⟨20408, by norm_num⟩, p := 229711, hp := Block20224.hp229711, r := 158296, t := 31799, hrt := by decide, hc1 := Block20224.hc1229711, hpExp := Block20224.hpExp229711, ht := by decide },
  { original := ⟨20409, by norm_num⟩, p := 229717, hp := Block20224.hp229717, r := 14719, t := 78602, hrt := by decide, hc1 := Block20224.hc1229717, hpExp := Block20224.hpExp229717, ht := by decide },
  { original := ⟨20410, by norm_num⟩, p := 229727, hp := Block20224.hp229727, r := 113971, t := 99451, hrt := by decide, hc1 := Block20224.hc1229727, hpExp := Block20224.hpExp229727, ht := by decide },
  { original := ⟨20411, by norm_num⟩, p := 229753, hp := Block20224.hp229753, r := 109250, t := 228811, hrt := by decide, hc1 := Block20224.hc1229753, hpExp := Block20224.hpExp229753, ht := by decide },
  { original := ⟨20412, by norm_num⟩, p := 229759, hp := Block20224.hp229759, r := 181535, t := 4526, hrt := by decide, hc1 := Block20224.hc1229759, hpExp := Block20224.hpExp229759, ht := by decide },
  { original := ⟨20413, by norm_num⟩, p := 229763, hp := Block20224.hp229763, r := 148107, t := 218301, hrt := by decide, hc1 := Block20224.hc1229763, hpExp := Block20224.hpExp229763, ht := by decide },
  { original := ⟨20414, by norm_num⟩, p := 229769, hp := Block20224.hp229769, r := 115809, t := 104551, hrt := by decide, hc1 := Block20224.hc1229769, hpExp := Block20224.hpExp229769, ht := by decide },
  { original := ⟨20415, by norm_num⟩, p := 229771, hp := Block20224.hp229771, r := 47764, t := 118688, hrt := by decide, hc1 := Block20224.hc1229771, hpExp := Block20224.hpExp229771, ht := by decide },
  { original := ⟨20416, by norm_num⟩, p := 229771, hp := Block20224.hp229771, r := 90857, t := 74508, hrt := by decide, hc1 := Block20224.hc1229771, hpExp := Block20224.hpExp229771, ht := by decide },
  { original := ⟨20417, by norm_num⟩, p := 229771, hp := Block20224.hp229771, r := 115380, t := 36575, hrt := by decide, hc1 := Block20224.hc1229771, hpExp := Block20224.hpExp229771, ht := by decide },
  { original := ⟨20418, by norm_num⟩, p := 229777, hp := Block20224.hp229777, r := 49107, t := 115041, hrt := by decide, hc1 := Block20224.hc1229777, hpExp := Block20224.hpExp229777, ht := by decide },
  { original := ⟨20419, by norm_num⟩, p := 229781, hp := Block20224.hp229781, r := 48994, t := 104062, hrt := by decide, hc1 := Block20224.hc1229781, hpExp := Block20224.hpExp229781, ht := by decide },
  { original := ⟨20420, by norm_num⟩, p := 229781, hp := Block20224.hp229781, r := 184168, t := 158818, hrt := by decide, hc1 := Block20224.hc1229781, hpExp := Block20224.hpExp229781, ht := by decide },
  { original := ⟨20421, by norm_num⟩, p := 229781, hp := Block20224.hp229781, r := 213486, t := 196682, hrt := by decide, hc1 := Block20224.hc1229781, hpExp := Block20224.hpExp229781, ht := by decide },
  { original := ⟨20422, by norm_num⟩, p := 229813, hp := Block20224.hp229813, r := 102817, t := 91322, hrt := by decide, hc1 := Block20224.hc1229813, hpExp := Block20224.hpExp229813, ht := by decide },
  { original := ⟨20423, by norm_num⟩, p := 229813, hp := Block20224.hp229813, r := 192657, t := 141934, hrt := by decide, hc1 := Block20224.hc1229813, hpExp := Block20224.hpExp229813, ht := by decide },
  { original := ⟨20424, by norm_num⟩, p := 229813, hp := Block20224.hp229813, r := 201449, t := 226370, hrt := by decide, hc1 := Block20224.hc1229813, hpExp := Block20224.hpExp229813, ht := by decide },
  { original := ⟨20425, by norm_num⟩, p := 229819, hp := Block20224.hp229819, r := 630, t := 133282, hrt := by decide, hc1 := Block20224.hc1229819, hpExp := Block20224.hpExp229819, ht := by decide },
  { original := ⟨20426, by norm_num⟩, p := 229837, hp := Block20224.hp229837, r := 82120, t := 225198, hrt := by decide, hc1 := Block20224.hc1229837, hpExp := Block20224.hpExp229837, ht := by decide },
  { original := ⟨20427, by norm_num⟩, p := 229847, hp := Block20224.hp229847, r := 63489, t := 144561, hrt := by decide, hc1 := Block20224.hc1229847, hpExp := Block20224.hpExp229847, ht := by decide },
  { original := ⟨20428, by norm_num⟩, p := 229849, hp := Block20224.hp229849, r := 62351, t := 183367, hrt := by decide, hc1 := Block20224.hc1229849, hpExp := Block20224.hpExp229849, ht := by decide },
  { original := ⟨20429, by norm_num⟩, p := 229897, hp := Block20224.hp229897, r := 191680, t := 152959, hrt := by decide, hc1 := Block20224.hc1229897, hpExp := Block20224.hpExp229897, ht := by decide },
  { original := ⟨20430, by norm_num⟩, p := 229903, hp := Block20224.hp229903, r := 144295, t := 26884, hrt := by decide, hc1 := Block20224.hc1229903, hpExp := Block20224.hpExp229903, ht := by decide },
  { original := ⟨20431, by norm_num⟩, p := 229937, hp := Block20224.hp229937, r := 5412, t := 59449, hrt := by decide, hc1 := Block20224.hc1229937, hpExp := Block20224.hpExp229937, ht := by decide },
  { original := ⟨20432, by norm_num⟩, p := 229937, hp := Block20224.hp229937, r := 40255, t := 151771, hrt := by decide, hc1 := Block20224.hc1229937, hpExp := Block20224.hpExp229937, ht := by decide },
  { original := ⟨20433, by norm_num⟩, p := 229937, hp := Block20224.hp229937, r := 143007, t := 18717, hrt := by decide, hc1 := Block20224.hc1229937, hpExp := Block20224.hpExp229937, ht := by decide },
  { original := ⟨20434, by norm_num⟩, p := 229939, hp := Block20224.hp229939, r := 58117, t := 44518, hrt := by decide, hc1 := Block20224.hc1229939, hpExp := Block20224.hpExp229939, ht := by decide },
  { original := ⟨20435, by norm_num⟩, p := 229939, hp := Block20224.hp229939, r := 125819, t := 91079, hrt := by decide, hc1 := Block20224.hc1229939, hpExp := Block20224.hpExp229939, ht := by decide },
  { original := ⟨20436, by norm_num⟩, p := 229939, hp := Block20224.hp229939, r := 183721, t := 94342, hrt := by decide, hc1 := Block20224.hc1229939, hpExp := Block20224.hpExp229939, ht := by decide },
  { original := ⟨20437, by norm_num⟩, p := 229949, hp := Block20224.hp229949, r := 71576, t := 188819, hrt := by decide, hc1 := Block20224.hc1229949, hpExp := Block20224.hpExp229949, ht := by decide },
  { original := ⟨20438, by norm_num⟩, p := 229961, hp := Block20224.hp229961, r := 25485, t := 198847, hrt := by decide, hc1 := Block20224.hc1229961, hpExp := Block20224.hpExp229961, ht := by decide },
  { original := ⟨20439, by norm_num⟩, p := 229963, hp := Block20224.hp229963, r := 172447, t := 161681, hrt := by decide, hc1 := Block20224.hc1229963, hpExp := Block20224.hpExp229963, ht := by decide },
  { original := ⟨20440, by norm_num⟩, p := 230003, hp := Block20224.hp230003, r := 10769, t := 173796, hrt := by decide, hc1 := Block20224.hc1230003, hpExp := Block20224.hpExp230003, ht := by decide },
  { original := ⟨20441, by norm_num⟩, p := 230003, hp := Block20224.hp230003, r := 35292, t := 38531, hrt := by decide, hc1 := Block20224.hc1230003, hpExp := Block20224.hpExp230003, ht := by decide },
  { original := ⟨20442, by norm_num⟩, p := 230003, hp := Block20224.hp230003, r := 116058, t := 17676, hrt := by decide, hc1 := Block20224.hc1230003, hpExp := Block20224.hpExp230003, ht := by decide },
  { original := ⟨20443, by norm_num⟩, p := 230017, hp := Block20224.hp230017, r := 138860, t := 114275, hrt := by decide, hc1 := Block20224.hc1230017, hpExp := Block20224.hpExp230017, ht := by decide },
  { original := ⟨20444, by norm_num⟩, p := 230047, hp := Block20224.hp230047, r := 35196, t := 175539, hrt := by decide, hc1 := Block20224.hc1230047, hpExp := Block20224.hpExp230047, ht := by decide },
  { original := ⟨20445, by norm_num⟩, p := 230059, hp := Block20224.hp230059, r := 186492, t := 45746, hrt := by decide, hc1 := Block20224.hc1230059, hpExp := Block20224.hpExp230059, ht := by decide },
  { original := ⟨20446, by norm_num⟩, p := 230059, hp := Block20224.hp230059, r := 195618, t := 176860, hrt := by decide, hc1 := Block20224.hc1230059, hpExp := Block20224.hpExp230059, ht := by decide },
  { original := ⟨20447, by norm_num⟩, p := 230059, hp := Block20224.hp230059, r := 207353, t := 7453, hrt := by decide, hc1 := Block20224.hc1230059, hpExp := Block20224.hpExp230059, ht := by decide },
  { original := ⟨20448, by norm_num⟩, p := 230063, hp := Block20224.hp230063, r := 20246, t := 80357, hrt := by decide, hc1 := Block20224.hc1230063, hpExp := Block20224.hpExp230063, ht := by decide },
  { original := ⟨20449, by norm_num⟩, p := 230077, hp := Block20224.hp230077, r := 51681, t := 76391, hrt := by decide, hc1 := Block20224.hc1230077, hpExp := Block20224.hpExp230077, ht := by decide },
  { original := ⟨20450, by norm_num⟩, p := 230077, hp := Block20224.hp230077, r := 92348, t := 25796, hrt := by decide, hc1 := Block20224.hc1230077, hpExp := Block20224.hpExp230077, ht := by decide },
  { original := ⟨20451, by norm_num⟩, p := 230077, hp := Block20224.hp230077, r := 169420, t := 127890, hrt := by decide, hc1 := Block20224.hc1230077, hpExp := Block20224.hpExp230077, ht := by decide },
  { original := ⟨20452, by norm_num⟩, p := 230081, hp := Block20224.hp230081, r := 117355, t := 86520, hrt := by decide, hc1 := Block20224.hc1230081, hpExp := Block20224.hpExp230081, ht := by decide },
  { original := ⟨20453, by norm_num⟩, p := 230081, hp := Block20224.hp230081, r := 148584, t := 205742, hrt := by decide, hc1 := Block20224.hc1230081, hpExp := Block20224.hpExp230081, ht := by decide },
  { original := ⟨20454, by norm_num⟩, p := 230081, hp := Block20224.hp230081, r := 150135, t := 167900, hrt := by decide, hc1 := Block20224.hc1230081, hpExp := Block20224.hpExp230081, ht := by decide },
  { original := ⟨20455, by norm_num⟩, p := 230089, hp := Block20224.hp230089, r := 143077, t := 39050, hrt := by decide, hc1 := Block20224.hc1230089, hpExp := Block20224.hpExp230089, ht := by decide },
  { original := ⟨20456, by norm_num⟩, p := 230101, hp := Block20224.hp230101, r := 206806, t := 48287, hrt := by decide, hc1 := Block20224.hc1230101, hpExp := Block20224.hpExp230101, ht := by decide },
  { original := ⟨20457, by norm_num⟩, p := 230107, hp := Block20224.hp230107, r := 64529, t := 143437, hrt := by decide, hc1 := Block20224.hc1230107, hpExp := Block20224.hpExp230107, ht := by decide },
  { original := ⟨20458, by norm_num⟩, p := 230117, hp := Block20224.hp230117, r := 170115, t := 164577, hrt := by decide, hc1 := Block20224.hc1230117, hpExp := Block20224.hpExp230117, ht := by decide },
  { original := ⟨20459, by norm_num⟩, p := 230123, hp := Block20224.hp230123, r := 1026, t := 113644, hrt := by decide, hc1 := Block20224.hc1230123, hpExp := Block20224.hpExp230123, ht := by decide },
  { original := ⟨20460, by norm_num⟩, p := 230137, hp := Block20224.hp230137, r := 200263, t := 147456, hrt := by decide, hc1 := Block20224.hc1230137, hpExp := Block20224.hpExp230137, ht := by decide },
  { original := ⟨20461, by norm_num⟩, p := 230143, hp := Block20224.hp230143, r := 18390, t := 213767, hrt := by decide, hc1 := Block20224.hc1230143, hpExp := Block20224.hpExp230143, ht := by decide },
  { original := ⟨20462, by norm_num⟩, p := 230203, hp := Block20224.hp230203, r := 105588, t := 12225, hrt := by decide, hc1 := Block20224.hc1230203, hpExp := Block20224.hpExp230203, ht := by decide },
  { original := ⟨20463, by norm_num⟩, p := 230213, hp := Block20224.hp230213, r := 47417, t := 170066, hrt := by decide, hc1 := Block20224.hc1230213, hpExp := Block20224.hpExp230213, ht := by decide },
  { original := ⟨20464, by norm_num⟩, p := 230221, hp := Block20224.hp230221, r := 158571, t := 96448, hrt := by decide, hc1 := Block20224.hc1230221, hpExp := Block20224.hpExp230221, ht := by decide },
  { original := ⟨20465, by norm_num⟩, p := 230233, hp := Block20224.hp230233, r := 87403, t := 75955, hrt := by decide, hc1 := Block20224.hc1230233, hpExp := Block20224.hpExp230233, ht := by decide },
  { original := ⟨20466, by norm_num⟩, p := 230239, hp := Block20224.hp230239, r := 165020, t := 47113, hrt := by decide, hc1 := Block20224.hc1230239, hpExp := Block20224.hpExp230239, ht := by decide },
  { original := ⟨20467, by norm_num⟩, p := 230257, hp := Block20224.hp230257, r := 198782, t := 106884, hrt := by decide, hc1 := Block20224.hc1230257, hpExp := Block20224.hpExp230257, ht := by decide },
  { original := ⟨20468, by norm_num⟩, p := 230273, hp := Block20224.hp230273, r := 154964, t := 44435, hrt := by decide, hc1 := Block20224.hc1230273, hpExp := Block20224.hpExp230273, ht := by decide },
  { original := ⟨20469, by norm_num⟩, p := 230281, hp := Block20224.hp230281, r := 75853, t := 177941, hrt := by decide, hc1 := Block20224.hc1230281, hpExp := Block20224.hpExp230281, ht := by decide },
  { original := ⟨20470, by norm_num⟩, p := 230303, hp := Block20224.hp230303, r := 43987, t := 19969, hrt := by decide, hc1 := Block20224.hc1230303, hpExp := Block20224.hpExp230303, ht := by decide },
  { original := ⟨20471, by norm_num⟩, p := 230309, hp := Block20224.hp230309, r := 9661, t := 135955, hrt := by decide, hc1 := Block20224.hc1230309, hpExp := Block20224.hpExp230309, ht := by decide },
  { original := ⟨20472, by norm_num⟩, p := 230309, hp := Block20224.hp230309, r := 42393, t := 205461, hrt := by decide, hc1 := Block20224.hc1230309, hpExp := Block20224.hpExp230309, ht := by decide },
  { original := ⟨20473, by norm_num⟩, p := 230309, hp := Block20224.hp230309, r := 69692, t := 119202, hrt := by decide, hc1 := Block20224.hc1230309, hpExp := Block20224.hpExp230309, ht := by decide },
  { original := ⟨20474, by norm_num⟩, p := 230311, hp := Block20224.hp230311, r := 64500, t := 150203, hrt := by decide, hc1 := Block20224.hc1230311, hpExp := Block20224.hpExp230311, ht := by decide },
  { original := ⟨20475, by norm_num⟩, p := 230353, hp := Block20224.hp230353, r := 85201, t := 201976, hrt := by decide, hc1 := Block20224.hc1230353, hpExp := Block20224.hpExp230353, ht := by decide },
  { original := ⟨20476, by norm_num⟩, p := 230369, hp := Block20224.hp230369, r := 147544, t := 14830, hrt := by decide, hc1 := Block20224.hc1230369, hpExp := Block20224.hpExp230369, ht := by decide },
  { original := ⟨20477, by norm_num⟩, p := 230383, hp := Block20224.hp230383, r := 137896, t := 63937, hrt := by decide, hc1 := Block20224.hc1230383, hpExp := Block20224.hpExp230383, ht := by decide },
  { original := ⟨20478, by norm_num⟩, p := 230449, hp := Block20224.hp230449, r := 47333, t := 37040, hrt := by decide, hc1 := Block20224.hc1230449, hpExp := Block20224.hpExp230449, ht := by decide },
  { original := ⟨20479, by norm_num⟩, p := 230453, hp := Block20224.hp230453, r := 194242, t := 48072, hrt := by decide, hc1 := Block20224.hc1230453, hpExp := Block20224.hpExp230453, ht := by decide },
  { original := ⟨20480, by norm_num⟩, p := 230471, hp := Block20224.hp230471, r := 35274, t := 184850, hrt := by decide, hc1 := Block20224.hc1230471, hpExp := Block20224.hpExp230471, ht := by decide },
  { original := ⟨20481, by norm_num⟩, p := 230471, hp := Block20224.hp230471, r := 113607, t := 44078, hrt := by decide, hc1 := Block20224.hc1230471, hpExp := Block20224.hpExp230471, ht := by decide },
  { original := ⟨20482, by norm_num⟩, p := 230471, hp := Block20224.hp230471, r := 118263, t := 1543, hrt := by decide, hc1 := Block20224.hc1230471, hpExp := Block20224.hpExp230471, ht := by decide },
  { original := ⟨20483, by norm_num⟩, p := 230479, hp := Block20224.hp230479, r := 130083, t := 202703, hrt := by decide, hc1 := Block20224.hc1230479, hpExp := Block20224.hpExp230479, ht := by decide },
  { original := ⟨20484, by norm_num⟩, p := 230501, hp := Block20224.hp230501, r := 149020, t := 87483, hrt := by decide, hc1 := Block20224.hc1230501, hpExp := Block20224.hpExp230501, ht := by decide },
  { original := ⟨20485, by norm_num⟩, p := 230551, hp := Block20224.hp230551, r := 128934, t := 2803, hrt := by decide, hc1 := Block20224.hc1230551, hpExp := Block20224.hpExp230551, ht := by decide },
  { original := ⟨20486, by norm_num⟩, p := 230567, hp := Block20224.hp230567, r := 120889, t := 144491, hrt := by decide, hc1 := Block20224.hc1230567, hpExp := Block20224.hpExp230567, ht := by decide },
  { original := ⟨20487, by norm_num⟩, p := 230597, hp := Block20224.hp230597, r := 108422, t := 207011, hrt := by decide, hc1 := Block20224.hc1230597, hpExp := Block20224.hpExp230597, ht := by decide },
  { original := ⟨20488, by norm_num⟩, p := 230611, hp := Block20224.hp230611, r := 34658, t := 196622, hrt := by decide, hc1 := Block20224.hc1230611, hpExp := Block20224.hpExp230611, ht := by decide },
  { original := ⟨20489, by norm_num⟩, p := 230647, hp := Block20224.hp230647, r := 162503, t := 162564, hrt := by decide, hc1 := Block20224.hc1230647, hpExp := Block20224.hpExp230647, ht := by decide },
  { original := ⟨20490, by norm_num⟩, p := 230663, hp := Block20224.hp230663, r := 58204, t := 51462, hrt := by decide, hc1 := Block20224.hc1230663, hpExp := Block20224.hpExp230663, ht := by decide },
  { original := ⟨20491, by norm_num⟩, p := 230663, hp := Block20224.hp230663, r := 66814, t := 15892, hrt := by decide, hc1 := Block20224.hc1230663, hpExp := Block20224.hpExp230663, ht := by decide },
  { original := ⟨20492, by norm_num⟩, p := 230663, hp := Block20224.hp230663, r := 193509, t := 163309, hrt := by decide, hc1 := Block20224.hc1230663, hpExp := Block20224.hpExp230663, ht := by decide },
  { original := ⟨20493, by norm_num⟩, p := 230683, hp := Block20224.hp230683, r := 63221, t := 4021, hrt := by decide, hc1 := Block20224.hc1230683, hpExp := Block20224.hpExp230683, ht := by decide },
  { original := ⟨20494, by norm_num⟩, p := 230693, hp := Block20224.hp230693, r := 58497, t := 3785, hrt := by decide, hc1 := Block20224.hc1230693, hpExp := Block20224.hpExp230693, ht := by decide },
  { original := ⟨20495, by norm_num⟩, p := 230719, hp := Block20224.hp230719, r := 143040, t := 170049, hrt := by decide, hc1 := Block20224.hc1230719, hpExp := Block20224.hpExp230719, ht := by decide },
  { original := ⟨20496, by norm_num⟩, p := 230719, hp := Block20224.hp230719, r := 172735, t := 65496, hrt := by decide, hc1 := Block20224.hc1230719, hpExp := Block20224.hpExp230719, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime20224 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert20224 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert20224_original : CertSeq 20224 cert20224 := by intro i; fin_cases i <;> rfl

theorem cert20224_rawRoot (i : Fin 256) : rawEval (cert20224 i).p (cert20224 i).r = 0 := by
  exact cert_rawRoot (cert20224 i)

@[simp] theorem prime20224_absNorm (i : Fin 256) :
    (prime20224 i).asIdeal.absNorm = (cert20224 i).p := by
  simp [prime20224]

@[simp] theorem prime20224_inertiaDeg (i : Fin 256) :
    (prime20224 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime20224]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert20224_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert20224_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime20224_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime20224_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
