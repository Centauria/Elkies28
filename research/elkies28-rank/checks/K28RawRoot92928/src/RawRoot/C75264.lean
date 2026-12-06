import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block75264
theorem hp956311 : Nat.Prime 956311 := by norm_num
theorem hc1956311 : (K28Cubic.c1 : ZMod 956311) ≠ 0 := by decide
theorem hpExp956311 : ¬ 956311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 956311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp956341 : Nat.Prime 956341 := by norm_num
theorem hc1956341 : (K28Cubic.c1 : ZMod 956341) ≠ 0 := by decide
theorem hpExp956341 : ¬ 956341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 956341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp956353 : Nat.Prime 956353 := by norm_num
theorem hc1956353 : (K28Cubic.c1 : ZMod 956353) ≠ 0 := by decide
theorem hpExp956353 : ¬ 956353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 956353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp956377 : Nat.Prime 956377 := by norm_num
theorem hc1956377 : (K28Cubic.c1 : ZMod 956377) ≠ 0 := by decide
theorem hpExp956377 : ¬ 956377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 956377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp956383 : Nat.Prime 956383 := by norm_num
theorem hc1956383 : (K28Cubic.c1 : ZMod 956383) ≠ 0 := by decide
theorem hpExp956383 : ¬ 956383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 956383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp956387 : Nat.Prime 956387 := by norm_num
theorem hc1956387 : (K28Cubic.c1 : ZMod 956387) ≠ 0 := by decide
theorem hpExp956387 : ¬ 956387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 956387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp956393 : Nat.Prime 956393 := by norm_num
theorem hc1956393 : (K28Cubic.c1 : ZMod 956393) ≠ 0 := by decide
theorem hpExp956393 : ¬ 956393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 956393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp956399 : Nat.Prime 956399 := by norm_num
theorem hc1956399 : (K28Cubic.c1 : ZMod 956399) ≠ 0 := by decide
theorem hpExp956399 : ¬ 956399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 956399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp956401 : Nat.Prime 956401 := by norm_num
theorem hc1956401 : (K28Cubic.c1 : ZMod 956401) ≠ 0 := by decide
theorem hpExp956401 : ¬ 956401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 956401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp956477 : Nat.Prime 956477 := by norm_num
theorem hc1956477 : (K28Cubic.c1 : ZMod 956477) ≠ 0 := by decide
theorem hpExp956477 : ¬ 956477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 956477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp956503 : Nat.Prime 956503 := by norm_num
theorem hc1956503 : (K28Cubic.c1 : ZMod 956503) ≠ 0 := by decide
theorem hpExp956503 : ¬ 956503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 956503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp956513 : Nat.Prime 956513 := by norm_num
theorem hc1956513 : (K28Cubic.c1 : ZMod 956513) ≠ 0 := by decide
theorem hpExp956513 : ¬ 956513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 956513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp956521 : Nat.Prime 956521 := by norm_num
theorem hc1956521 : (K28Cubic.c1 : ZMod 956521) ≠ 0 := by decide
theorem hpExp956521 : ¬ 956521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 956521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp956569 : Nat.Prime 956569 := by norm_num
theorem hc1956569 : (K28Cubic.c1 : ZMod 956569) ≠ 0 := by decide
theorem hpExp956569 : ¬ 956569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 956569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp956587 : Nat.Prime 956587 := by norm_num
theorem hc1956587 : (K28Cubic.c1 : ZMod 956587) ≠ 0 := by decide
theorem hpExp956587 : ¬ 956587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 956587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp956617 : Nat.Prime 956617 := by norm_num
theorem hc1956617 : (K28Cubic.c1 : ZMod 956617) ≠ 0 := by decide
theorem hpExp956617 : ¬ 956617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 956617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp956633 : Nat.Prime 956633 := by norm_num
theorem hc1956633 : (K28Cubic.c1 : ZMod 956633) ≠ 0 := by decide
theorem hpExp956633 : ¬ 956633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 956633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp956689 : Nat.Prime 956689 := by norm_num
theorem hc1956689 : (K28Cubic.c1 : ZMod 956689) ≠ 0 := by decide
theorem hpExp956689 : ¬ 956689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 956689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp956699 : Nat.Prime 956699 := by norm_num
theorem hc1956699 : (K28Cubic.c1 : ZMod 956699) ≠ 0 := by decide
theorem hpExp956699 : ¬ 956699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 956699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp956713 : Nat.Prime 956713 := by norm_num
theorem hc1956713 : (K28Cubic.c1 : ZMod 956713) ≠ 0 := by decide
theorem hpExp956713 : ¬ 956713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 956713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp956789 : Nat.Prime 956789 := by norm_num
theorem hc1956789 : (K28Cubic.c1 : ZMod 956789) ≠ 0 := by decide
theorem hpExp956789 : ¬ 956789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 956789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp956801 : Nat.Prime 956801 := by norm_num
theorem hc1956801 : (K28Cubic.c1 : ZMod 956801) ≠ 0 := by decide
theorem hpExp956801 : ¬ 956801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 956801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp956831 : Nat.Prime 956831 := by norm_num
theorem hc1956831 : (K28Cubic.c1 : ZMod 956831) ≠ 0 := by decide
theorem hpExp956831 : ¬ 956831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 956831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp956843 : Nat.Prime 956843 := by norm_num
theorem hc1956843 : (K28Cubic.c1 : ZMod 956843) ≠ 0 := by decide
theorem hpExp956843 : ¬ 956843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 956843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp956861 : Nat.Prime 956861 := by norm_num
theorem hc1956861 : (K28Cubic.c1 : ZMod 956861) ≠ 0 := by decide
theorem hpExp956861 : ¬ 956861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 956861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp956881 : Nat.Prime 956881 := by norm_num
theorem hc1956881 : (K28Cubic.c1 : ZMod 956881) ≠ 0 := by decide
theorem hpExp956881 : ¬ 956881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 956881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp956903 : Nat.Prime 956903 := by norm_num
theorem hc1956903 : (K28Cubic.c1 : ZMod 956903) ≠ 0 := by decide
theorem hpExp956903 : ¬ 956903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 956903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp956909 : Nat.Prime 956909 := by norm_num
theorem hc1956909 : (K28Cubic.c1 : ZMod 956909) ≠ 0 := by decide
theorem hpExp956909 : ¬ 956909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 956909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp956929 : Nat.Prime 956929 := by norm_num
theorem hc1956929 : (K28Cubic.c1 : ZMod 956929) ≠ 0 := by decide
theorem hpExp956929 : ¬ 956929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 956929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp956951 : Nat.Prime 956951 := by norm_num
theorem hc1956951 : (K28Cubic.c1 : ZMod 956951) ≠ 0 := by decide
theorem hpExp956951 : ¬ 956951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 956951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp956953 : Nat.Prime 956953 := by norm_num
theorem hc1956953 : (K28Cubic.c1 : ZMod 956953) ≠ 0 := by decide
theorem hpExp956953 : ¬ 956953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 956953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp956987 : Nat.Prime 956987 := by norm_num
theorem hc1956987 : (K28Cubic.c1 : ZMod 956987) ≠ 0 := by decide
theorem hpExp956987 : ¬ 956987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 956987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp956993 : Nat.Prime 956993 := by norm_num
theorem hc1956993 : (K28Cubic.c1 : ZMod 956993) ≠ 0 := by decide
theorem hpExp956993 : ¬ 956993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 956993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp956999 : Nat.Prime 956999 := by norm_num
theorem hc1956999 : (K28Cubic.c1 : ZMod 956999) ≠ 0 := by decide
theorem hpExp956999 : ¬ 956999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 956999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp957037 : Nat.Prime 957037 := by norm_num
theorem hc1957037 : (K28Cubic.c1 : ZMod 957037) ≠ 0 := by decide
theorem hpExp957037 : ¬ 957037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 957037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp957041 : Nat.Prime 957041 := by norm_num
theorem hc1957041 : (K28Cubic.c1 : ZMod 957041) ≠ 0 := by decide
theorem hpExp957041 : ¬ 957041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 957041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp957043 : Nat.Prime 957043 := by norm_num
theorem hc1957043 : (K28Cubic.c1 : ZMod 957043) ≠ 0 := by decide
theorem hpExp957043 : ¬ 957043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 957043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp957071 : Nat.Prime 957071 := by norm_num
theorem hc1957071 : (K28Cubic.c1 : ZMod 957071) ≠ 0 := by decide
theorem hpExp957071 : ¬ 957071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 957071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp957091 : Nat.Prime 957091 := by norm_num
theorem hc1957091 : (K28Cubic.c1 : ZMod 957091) ≠ 0 := by decide
theorem hpExp957091 : ¬ 957091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 957091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp957109 : Nat.Prime 957109 := by norm_num
theorem hc1957109 : (K28Cubic.c1 : ZMod 957109) ≠ 0 := by decide
theorem hpExp957109 : ¬ 957109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 957109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp957139 : Nat.Prime 957139 := by norm_num
theorem hc1957139 : (K28Cubic.c1 : ZMod 957139) ≠ 0 := by decide
theorem hpExp957139 : ¬ 957139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 957139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp957161 : Nat.Prime 957161 := by norm_num
theorem hc1957161 : (K28Cubic.c1 : ZMod 957161) ≠ 0 := by decide
theorem hpExp957161 : ¬ 957161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 957161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp957169 : Nat.Prime 957169 := by norm_num
theorem hc1957169 : (K28Cubic.c1 : ZMod 957169) ≠ 0 := by decide
theorem hpExp957169 : ¬ 957169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 957169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp957181 : Nat.Prime 957181 := by norm_num
theorem hc1957181 : (K28Cubic.c1 : ZMod 957181) ≠ 0 := by decide
theorem hpExp957181 : ¬ 957181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 957181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp957193 : Nat.Prime 957193 := by norm_num
theorem hc1957193 : (K28Cubic.c1 : ZMod 957193) ≠ 0 := by decide
theorem hpExp957193 : ¬ 957193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 957193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp957221 : Nat.Prime 957221 := by norm_num
theorem hc1957221 : (K28Cubic.c1 : ZMod 957221) ≠ 0 := by decide
theorem hpExp957221 : ¬ 957221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 957221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp957241 : Nat.Prime 957241 := by norm_num
theorem hc1957241 : (K28Cubic.c1 : ZMod 957241) ≠ 0 := by decide
theorem hpExp957241 : ¬ 957241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 957241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp957247 : Nat.Prime 957247 := by norm_num
theorem hc1957247 : (K28Cubic.c1 : ZMod 957247) ≠ 0 := by decide
theorem hpExp957247 : ¬ 957247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 957247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp957263 : Nat.Prime 957263 := by norm_num
theorem hc1957263 : (K28Cubic.c1 : ZMod 957263) ≠ 0 := by decide
theorem hpExp957263 : ¬ 957263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 957263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp957289 : Nat.Prime 957289 := by norm_num
theorem hc1957289 : (K28Cubic.c1 : ZMod 957289) ≠ 0 := by decide
theorem hpExp957289 : ¬ 957289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 957289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp957331 : Nat.Prime 957331 := by norm_num
theorem hc1957331 : (K28Cubic.c1 : ZMod 957331) ≠ 0 := by decide
theorem hpExp957331 : ¬ 957331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 957331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp957337 : Nat.Prime 957337 := by norm_num
theorem hc1957337 : (K28Cubic.c1 : ZMod 957337) ≠ 0 := by decide
theorem hpExp957337 : ¬ 957337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 957337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp957361 : Nat.Prime 957361 := by norm_num
theorem hc1957361 : (K28Cubic.c1 : ZMod 957361) ≠ 0 := by decide
theorem hpExp957361 : ¬ 957361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 957361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp957403 : Nat.Prime 957403 := by norm_num
theorem hc1957403 : (K28Cubic.c1 : ZMod 957403) ≠ 0 := by decide
theorem hpExp957403 : ¬ 957403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 957403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp957409 : Nat.Prime 957409 := by norm_num
theorem hc1957409 : (K28Cubic.c1 : ZMod 957409) ≠ 0 := by decide
theorem hpExp957409 : ¬ 957409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 957409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp957413 : Nat.Prime 957413 := by norm_num
theorem hc1957413 : (K28Cubic.c1 : ZMod 957413) ≠ 0 := by decide
theorem hpExp957413 : ¬ 957413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 957413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp957419 : Nat.Prime 957419 := by norm_num
theorem hc1957419 : (K28Cubic.c1 : ZMod 957419) ≠ 0 := by decide
theorem hpExp957419 : ¬ 957419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 957419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp957431 : Nat.Prime 957431 := by norm_num
theorem hc1957431 : (K28Cubic.c1 : ZMod 957431) ≠ 0 := by decide
theorem hpExp957431 : ¬ 957431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 957431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp957433 : Nat.Prime 957433 := by norm_num
theorem hc1957433 : (K28Cubic.c1 : ZMod 957433) ≠ 0 := by decide
theorem hpExp957433 : ¬ 957433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 957433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp957547 : Nat.Prime 957547 := by norm_num
theorem hc1957547 : (K28Cubic.c1 : ZMod 957547) ≠ 0 := by decide
theorem hpExp957547 : ¬ 957547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 957547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp957553 : Nat.Prime 957553 := by norm_num
theorem hc1957553 : (K28Cubic.c1 : ZMod 957553) ≠ 0 := by decide
theorem hpExp957553 : ¬ 957553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 957553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp957563 : Nat.Prime 957563 := by norm_num
theorem hc1957563 : (K28Cubic.c1 : ZMod 957563) ≠ 0 := by decide
theorem hpExp957563 : ¬ 957563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 957563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp957587 : Nat.Prime 957587 := by norm_num
theorem hc1957587 : (K28Cubic.c1 : ZMod 957587) ≠ 0 := by decide
theorem hpExp957587 : ¬ 957587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 957587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp957601 : Nat.Prime 957601 := by norm_num
theorem hc1957601 : (K28Cubic.c1 : ZMod 957601) ≠ 0 := by decide
theorem hpExp957601 : ¬ 957601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 957601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp957611 : Nat.Prime 957611 := by norm_num
theorem hc1957611 : (K28Cubic.c1 : ZMod 957611) ≠ 0 := by decide
theorem hpExp957611 : ¬ 957611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 957611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp957641 : Nat.Prime 957641 := by norm_num
theorem hc1957641 : (K28Cubic.c1 : ZMod 957641) ≠ 0 := by decide
theorem hpExp957641 : ¬ 957641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 957641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp957643 : Nat.Prime 957643 := by norm_num
theorem hc1957643 : (K28Cubic.c1 : ZMod 957643) ≠ 0 := by decide
theorem hpExp957643 : ¬ 957643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 957643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp957703 : Nat.Prime 957703 := by norm_num
theorem hc1957703 : (K28Cubic.c1 : ZMod 957703) ≠ 0 := by decide
theorem hpExp957703 : ¬ 957703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 957703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp957709 : Nat.Prime 957709 := by norm_num
theorem hc1957709 : (K28Cubic.c1 : ZMod 957709) ≠ 0 := by decide
theorem hpExp957709 : ¬ 957709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 957709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp957721 : Nat.Prime 957721 := by norm_num
theorem hc1957721 : (K28Cubic.c1 : ZMod 957721) ≠ 0 := by decide
theorem hpExp957721 : ¬ 957721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 957721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp957751 : Nat.Prime 957751 := by norm_num
theorem hc1957751 : (K28Cubic.c1 : ZMod 957751) ≠ 0 := by decide
theorem hpExp957751 : ¬ 957751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 957751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp957823 : Nat.Prime 957823 := by norm_num
theorem hc1957823 : (K28Cubic.c1 : ZMod 957823) ≠ 0 := by decide
theorem hpExp957823 : ¬ 957823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 957823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp957851 : Nat.Prime 957851 := by norm_num
theorem hc1957851 : (K28Cubic.c1 : ZMod 957851) ≠ 0 := by decide
theorem hpExp957851 : ¬ 957851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 957851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp957871 : Nat.Prime 957871 := by norm_num
theorem hc1957871 : (K28Cubic.c1 : ZMod 957871) ≠ 0 := by decide
theorem hpExp957871 : ¬ 957871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 957871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp957877 : Nat.Prime 957877 := by norm_num
theorem hc1957877 : (K28Cubic.c1 : ZMod 957877) ≠ 0 := by decide
theorem hpExp957877 : ¬ 957877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 957877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp957949 : Nat.Prime 957949 := by norm_num
theorem hc1957949 : (K28Cubic.c1 : ZMod 957949) ≠ 0 := by decide
theorem hpExp957949 : ¬ 957949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 957949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp957991 : Nat.Prime 957991 := by norm_num
theorem hc1957991 : (K28Cubic.c1 : ZMod 957991) ≠ 0 := by decide
theorem hpExp957991 : ¬ 957991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 957991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp958049 : Nat.Prime 958049 := by norm_num
theorem hc1958049 : (K28Cubic.c1 : ZMod 958049) ≠ 0 := by decide
theorem hpExp958049 : ¬ 958049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 958049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp958121 : Nat.Prime 958121 := by norm_num
theorem hc1958121 : (K28Cubic.c1 : ZMod 958121) ≠ 0 := by decide
theorem hpExp958121 : ¬ 958121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 958121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp958141 : Nat.Prime 958141 := by norm_num
theorem hc1958141 : (K28Cubic.c1 : ZMod 958141) ≠ 0 := by decide
theorem hpExp958141 : ¬ 958141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 958141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp958159 : Nat.Prime 958159 := by norm_num
theorem hc1958159 : (K28Cubic.c1 : ZMod 958159) ≠ 0 := by decide
theorem hpExp958159 : ¬ 958159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 958159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp958183 : Nat.Prime 958183 := by norm_num
theorem hc1958183 : (K28Cubic.c1 : ZMod 958183) ≠ 0 := by decide
theorem hpExp958183 : ¬ 958183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 958183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp958213 : Nat.Prime 958213 := by norm_num
theorem hc1958213 : (K28Cubic.c1 : ZMod 958213) ≠ 0 := by decide
theorem hpExp958213 : ¬ 958213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 958213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp958289 : Nat.Prime 958289 := by norm_num
theorem hc1958289 : (K28Cubic.c1 : ZMod 958289) ≠ 0 := by decide
theorem hpExp958289 : ¬ 958289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 958289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp958319 : Nat.Prime 958319 := by norm_num
theorem hc1958319 : (K28Cubic.c1 : ZMod 958319) ≠ 0 := by decide
theorem hpExp958319 : ¬ 958319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 958319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp958327 : Nat.Prime 958327 := by norm_num
theorem hc1958327 : (K28Cubic.c1 : ZMod 958327) ≠ 0 := by decide
theorem hpExp958327 : ¬ 958327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 958327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp958333 : Nat.Prime 958333 := by norm_num
theorem hc1958333 : (K28Cubic.c1 : ZMod 958333) ≠ 0 := by decide
theorem hpExp958333 : ¬ 958333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 958333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp958339 : Nat.Prime 958339 := by norm_num
theorem hc1958339 : (K28Cubic.c1 : ZMod 958339) ≠ 0 := by decide
theorem hpExp958339 : ¬ 958339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 958339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp958343 : Nat.Prime 958343 := by norm_num
theorem hc1958343 : (K28Cubic.c1 : ZMod 958343) ≠ 0 := by decide
theorem hpExp958343 : ¬ 958343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 958343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp958351 : Nat.Prime 958351 := by norm_num
theorem hc1958351 : (K28Cubic.c1 : ZMod 958351) ≠ 0 := by decide
theorem hpExp958351 : ¬ 958351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 958351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp958357 : Nat.Prime 958357 := by norm_num
theorem hc1958357 : (K28Cubic.c1 : ZMod 958357) ≠ 0 := by decide
theorem hpExp958357 : ¬ 958357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 958357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp958361 : Nat.Prime 958361 := by norm_num
theorem hc1958361 : (K28Cubic.c1 : ZMod 958361) ≠ 0 := by decide
theorem hpExp958361 : ¬ 958361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 958361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp958367 : Nat.Prime 958367 := by norm_num
theorem hc1958367 : (K28Cubic.c1 : ZMod 958367) ≠ 0 := by decide
theorem hpExp958367 : ¬ 958367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 958367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp958381 : Nat.Prime 958381 := by norm_num
theorem hc1958381 : (K28Cubic.c1 : ZMod 958381) ≠ 0 := by decide
theorem hpExp958381 : ¬ 958381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 958381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp958393 : Nat.Prime 958393 := by norm_num
theorem hc1958393 : (K28Cubic.c1 : ZMod 958393) ≠ 0 := by decide
theorem hpExp958393 : ¬ 958393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 958393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp958423 : Nat.Prime 958423 := by norm_num
theorem hc1958423 : (K28Cubic.c1 : ZMod 958423) ≠ 0 := by decide
theorem hpExp958423 : ¬ 958423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 958423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp958439 : Nat.Prime 958439 := by norm_num
theorem hc1958439 : (K28Cubic.c1 : ZMod 958439) ≠ 0 := by decide
theorem hpExp958439 : ¬ 958439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 958439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp958481 : Nat.Prime 958481 := by norm_num
theorem hc1958481 : (K28Cubic.c1 : ZMod 958481) ≠ 0 := by decide
theorem hpExp958481 : ¬ 958481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 958481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp958487 : Nat.Prime 958487 := by norm_num
theorem hc1958487 : (K28Cubic.c1 : ZMod 958487) ≠ 0 := by decide
theorem hpExp958487 : ¬ 958487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 958487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp958519 : Nat.Prime 958519 := by norm_num
theorem hc1958519 : (K28Cubic.c1 : ZMod 958519) ≠ 0 := by decide
theorem hpExp958519 : ¬ 958519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 958519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp958523 : Nat.Prime 958523 := by norm_num
theorem hc1958523 : (K28Cubic.c1 : ZMod 958523) ≠ 0 := by decide
theorem hpExp958523 : ¬ 958523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 958523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp958543 : Nat.Prime 958543 := by norm_num
theorem hc1958543 : (K28Cubic.c1 : ZMod 958543) ≠ 0 := by decide
theorem hpExp958543 : ¬ 958543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 958543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp958549 : Nat.Prime 958549 := by norm_num
theorem hc1958549 : (K28Cubic.c1 : ZMod 958549) ≠ 0 := by decide
theorem hpExp958549 : ¬ 958549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 958549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp958553 : Nat.Prime 958553 := by norm_num
theorem hc1958553 : (K28Cubic.c1 : ZMod 958553) ≠ 0 := by decide
theorem hpExp958553 : ¬ 958553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 958553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp958577 : Nat.Prime 958577 := by norm_num
theorem hc1958577 : (K28Cubic.c1 : ZMod 958577) ≠ 0 := by decide
theorem hpExp958577 : ¬ 958577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 958577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp958609 : Nat.Prime 958609 := by norm_num
theorem hc1958609 : (K28Cubic.c1 : ZMod 958609) ≠ 0 := by decide
theorem hpExp958609 : ¬ 958609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 958609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp958627 : Nat.Prime 958627 := by norm_num
theorem hc1958627 : (K28Cubic.c1 : ZMod 958627) ≠ 0 := by decide
theorem hpExp958627 : ¬ 958627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 958627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp958637 : Nat.Prime 958637 := by norm_num
theorem hc1958637 : (K28Cubic.c1 : ZMod 958637) ≠ 0 := by decide
theorem hpExp958637 : ¬ 958637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 958637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp958669 : Nat.Prime 958669 := by norm_num
theorem hc1958669 : (K28Cubic.c1 : ZMod 958669) ≠ 0 := by decide
theorem hpExp958669 : ¬ 958669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 958669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp958687 : Nat.Prime 958687 := by norm_num
theorem hc1958687 : (K28Cubic.c1 : ZMod 958687) ≠ 0 := by decide
theorem hpExp958687 : ¬ 958687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 958687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp958693 : Nat.Prime 958693 := by norm_num
theorem hc1958693 : (K28Cubic.c1 : ZMod 958693) ≠ 0 := by decide
theorem hpExp958693 : ¬ 958693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 958693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp958729 : Nat.Prime 958729 := by norm_num
theorem hc1958729 : (K28Cubic.c1 : ZMod 958729) ≠ 0 := by decide
theorem hpExp958729 : ¬ 958729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 958729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp958739 : Nat.Prime 958739 := by norm_num
theorem hc1958739 : (K28Cubic.c1 : ZMod 958739) ≠ 0 := by decide
theorem hpExp958739 : ¬ 958739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 958739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp958777 : Nat.Prime 958777 := by norm_num
theorem hc1958777 : (K28Cubic.c1 : ZMod 958777) ≠ 0 := by decide
theorem hpExp958777 : ¬ 958777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 958777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp958787 : Nat.Prime 958787 := by norm_num
theorem hc1958787 : (K28Cubic.c1 : ZMod 958787) ≠ 0 := by decide
theorem hpExp958787 : ¬ 958787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 958787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp958807 : Nat.Prime 958807 := by norm_num
theorem hc1958807 : (K28Cubic.c1 : ZMod 958807) ≠ 0 := by decide
theorem hpExp958807 : ¬ 958807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 958807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp958819 : Nat.Prime 958819 := by norm_num
theorem hc1958819 : (K28Cubic.c1 : ZMod 958819) ≠ 0 := by decide
theorem hpExp958819 : ¬ 958819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 958819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp958829 : Nat.Prime 958829 := by norm_num
theorem hc1958829 : (K28Cubic.c1 : ZMod 958829) ≠ 0 := by decide
theorem hpExp958829 : ¬ 958829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 958829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp958843 : Nat.Prime 958843 := by norm_num
theorem hc1958843 : (K28Cubic.c1 : ZMod 958843) ≠ 0 := by decide
theorem hpExp958843 : ¬ 958843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 958843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp958871 : Nat.Prime 958871 := by norm_num
theorem hc1958871 : (K28Cubic.c1 : ZMod 958871) ≠ 0 := by decide
theorem hpExp958871 : ¬ 958871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 958871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp958901 : Nat.Prime 958901 := by norm_num
theorem hc1958901 : (K28Cubic.c1 : ZMod 958901) ≠ 0 := by decide
theorem hpExp958901 : ¬ 958901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 958901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp958921 : Nat.Prime 958921 := by norm_num
theorem hc1958921 : (K28Cubic.c1 : ZMod 958921) ≠ 0 := by decide
theorem hpExp958921 : ¬ 958921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 958921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp958933 : Nat.Prime 958933 := by norm_num
theorem hc1958933 : (K28Cubic.c1 : ZMod 958933) ≠ 0 := by decide
theorem hpExp958933 : ¬ 958933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 958933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp958957 : Nat.Prime 958957 := by norm_num
theorem hc1958957 : (K28Cubic.c1 : ZMod 958957) ≠ 0 := by decide
theorem hpExp958957 : ¬ 958957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 958957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp958963 : Nat.Prime 958963 := by norm_num
theorem hc1958963 : (K28Cubic.c1 : ZMod 958963) ≠ 0 := by decide
theorem hpExp958963 : ¬ 958963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 958963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp958967 : Nat.Prime 958967 := by norm_num
theorem hc1958967 : (K28Cubic.c1 : ZMod 958967) ≠ 0 := by decide
theorem hpExp958967 : ¬ 958967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 958967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp958973 : Nat.Prime 958973 := by norm_num
theorem hc1958973 : (K28Cubic.c1 : ZMod 958973) ≠ 0 := by decide
theorem hpExp958973 : ¬ 958973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 958973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp959009 : Nat.Prime 959009 := by norm_num
theorem hc1959009 : (K28Cubic.c1 : ZMod 959009) ≠ 0 := by decide
theorem hpExp959009 : ¬ 959009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 959009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp959083 : Nat.Prime 959083 := by norm_num
theorem hc1959083 : (K28Cubic.c1 : ZMod 959083) ≠ 0 := by decide
theorem hpExp959083 : ¬ 959083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 959083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp959093 : Nat.Prime 959093 := by norm_num
theorem hc1959093 : (K28Cubic.c1 : ZMod 959093) ≠ 0 := by decide
theorem hpExp959093 : ¬ 959093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 959093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp959099 : Nat.Prime 959099 := by norm_num
theorem hc1959099 : (K28Cubic.c1 : ZMod 959099) ≠ 0 := by decide
theorem hpExp959099 : ¬ 959099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 959099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp959131 : Nat.Prime 959131 := by norm_num
theorem hc1959131 : (K28Cubic.c1 : ZMod 959131) ≠ 0 := by decide
theorem hpExp959131 : ¬ 959131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 959131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp959149 : Nat.Prime 959149 := by norm_num
theorem hc1959149 : (K28Cubic.c1 : ZMod 959149) ≠ 0 := by decide
theorem hpExp959149 : ¬ 959149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 959149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp959159 : Nat.Prime 959159 := by norm_num
theorem hc1959159 : (K28Cubic.c1 : ZMod 959159) ≠ 0 := by decide
theorem hpExp959159 : ¬ 959159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 959159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp959207 : Nat.Prime 959207 := by norm_num
theorem hc1959207 : (K28Cubic.c1 : ZMod 959207) ≠ 0 := by decide
theorem hpExp959207 : ¬ 959207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 959207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp959209 : Nat.Prime 959209 := by norm_num
theorem hc1959209 : (K28Cubic.c1 : ZMod 959209) ≠ 0 := by decide
theorem hpExp959209 : ¬ 959209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 959209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp959219 : Nat.Prime 959219 := by norm_num
theorem hc1959219 : (K28Cubic.c1 : ZMod 959219) ≠ 0 := by decide
theorem hpExp959219 : ¬ 959219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 959219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp959227 : Nat.Prime 959227 := by norm_num
theorem hc1959227 : (K28Cubic.c1 : ZMod 959227) ≠ 0 := by decide
theorem hpExp959227 : ¬ 959227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 959227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp959237 : Nat.Prime 959237 := by norm_num
theorem hc1959237 : (K28Cubic.c1 : ZMod 959237) ≠ 0 := by decide
theorem hpExp959237 : ¬ 959237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 959237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp959267 : Nat.Prime 959267 := by norm_num
theorem hc1959267 : (K28Cubic.c1 : ZMod 959267) ≠ 0 := by decide
theorem hpExp959267 : ¬ 959267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 959267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp959323 : Nat.Prime 959323 := by norm_num
theorem hc1959323 : (K28Cubic.c1 : ZMod 959323) ≠ 0 := by decide
theorem hpExp959323 : ¬ 959323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 959323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp959339 : Nat.Prime 959339 := by norm_num
theorem hc1959339 : (K28Cubic.c1 : ZMod 959339) ≠ 0 := by decide
theorem hpExp959339 : ¬ 959339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 959339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp959363 : Nat.Prime 959363 := by norm_num
theorem hc1959363 : (K28Cubic.c1 : ZMod 959363) ≠ 0 := by decide
theorem hpExp959363 : ¬ 959363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 959363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp959369 : Nat.Prime 959369 := by norm_num
theorem hc1959369 : (K28Cubic.c1 : ZMod 959369) ≠ 0 := by decide
theorem hpExp959369 : ¬ 959369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 959369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp959377 : Nat.Prime 959377 := by norm_num
theorem hc1959377 : (K28Cubic.c1 : ZMod 959377) ≠ 0 := by decide
theorem hpExp959377 : ¬ 959377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 959377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp959383 : Nat.Prime 959383 := by norm_num
theorem hc1959383 : (K28Cubic.c1 : ZMod 959383) ≠ 0 := by decide
theorem hpExp959383 : ¬ 959383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 959383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp959389 : Nat.Prime 959389 := by norm_num
theorem hc1959389 : (K28Cubic.c1 : ZMod 959389) ≠ 0 := by decide
theorem hpExp959389 : ¬ 959389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 959389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp959449 : Nat.Prime 959449 := by norm_num
theorem hc1959449 : (K28Cubic.c1 : ZMod 959449) ≠ 0 := by decide
theorem hpExp959449 : ¬ 959449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 959449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp959461 : Nat.Prime 959461 := by norm_num
theorem hc1959461 : (K28Cubic.c1 : ZMod 959461) ≠ 0 := by decide
theorem hpExp959461 : ¬ 959461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 959461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp959467 : Nat.Prime 959467 := by norm_num
theorem hc1959467 : (K28Cubic.c1 : ZMod 959467) ≠ 0 := by decide
theorem hpExp959467 : ¬ 959467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 959467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp959471 : Nat.Prime 959471 := by norm_num
theorem hc1959471 : (K28Cubic.c1 : ZMod 959471) ≠ 0 := by decide
theorem hpExp959471 : ¬ 959471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 959471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp959473 : Nat.Prime 959473 := by norm_num
theorem hc1959473 : (K28Cubic.c1 : ZMod 959473) ≠ 0 := by decide
theorem hpExp959473 : ¬ 959473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 959473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp959477 : Nat.Prime 959477 := by norm_num
theorem hc1959477 : (K28Cubic.c1 : ZMod 959477) ≠ 0 := by decide
theorem hpExp959477 : ¬ 959477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 959477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp959479 : Nat.Prime 959479 := by norm_num
theorem hc1959479 : (K28Cubic.c1 : ZMod 959479) ≠ 0 := by decide
theorem hpExp959479 : ¬ 959479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 959479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp959561 : Nat.Prime 959561 := by norm_num
theorem hc1959561 : (K28Cubic.c1 : ZMod 959561) ≠ 0 := by decide
theorem hpExp959561 : ¬ 959561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 959561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp959597 : Nat.Prime 959597 := by norm_num
theorem hc1959597 : (K28Cubic.c1 : ZMod 959597) ≠ 0 := by decide
theorem hpExp959597 : ¬ 959597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 959597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp959603 : Nat.Prime 959603 := by norm_num
theorem hc1959603 : (K28Cubic.c1 : ZMod 959603) ≠ 0 := by decide
theorem hpExp959603 : ¬ 959603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 959603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp959617 : Nat.Prime 959617 := by norm_num
theorem hc1959617 : (K28Cubic.c1 : ZMod 959617) ≠ 0 := by decide
theorem hpExp959617 : ¬ 959617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 959617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp959681 : Nat.Prime 959681 := by norm_num
theorem hc1959681 : (K28Cubic.c1 : ZMod 959681) ≠ 0 := by decide
theorem hpExp959681 : ¬ 959681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 959681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp959689 : Nat.Prime 959689 := by norm_num
theorem hc1959689 : (K28Cubic.c1 : ZMod 959689) ≠ 0 := by decide
theorem hpExp959689 : ¬ 959689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 959689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp959723 : Nat.Prime 959723 := by norm_num
theorem hc1959723 : (K28Cubic.c1 : ZMod 959723) ≠ 0 := by decide
theorem hpExp959723 : ¬ 959723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 959723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp959737 : Nat.Prime 959737 := by norm_num
theorem hc1959737 : (K28Cubic.c1 : ZMod 959737) ≠ 0 := by decide
theorem hpExp959737 : ¬ 959737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 959737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp959759 : Nat.Prime 959759 := by norm_num
theorem hc1959759 : (K28Cubic.c1 : ZMod 959759) ≠ 0 := by decide
theorem hpExp959759 : ¬ 959759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 959759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp959773 : Nat.Prime 959773 := by norm_num
theorem hc1959773 : (K28Cubic.c1 : ZMod 959773) ≠ 0 := by decide
theorem hpExp959773 : ¬ 959773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 959773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp959801 : Nat.Prime 959801 := by norm_num
theorem hc1959801 : (K28Cubic.c1 : ZMod 959801) ≠ 0 := by decide
theorem hpExp959801 : ¬ 959801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 959801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp959831 : Nat.Prime 959831 := by norm_num
theorem hc1959831 : (K28Cubic.c1 : ZMod 959831) ≠ 0 := by decide
theorem hpExp959831 : ¬ 959831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 959831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp959863 : Nat.Prime 959863 := by norm_num
theorem hc1959863 : (K28Cubic.c1 : ZMod 959863) ≠ 0 := by decide
theorem hpExp959863 : ¬ 959863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 959863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp959867 : Nat.Prime 959867 := by norm_num
theorem hc1959867 : (K28Cubic.c1 : ZMod 959867) ≠ 0 := by decide
theorem hpExp959867 : ¬ 959867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 959867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp959869 : Nat.Prime 959869 := by norm_num
theorem hc1959869 : (K28Cubic.c1 : ZMod 959869) ≠ 0 := by decide
theorem hpExp959869 : ¬ 959869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 959869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp959879 : Nat.Prime 959879 := by norm_num
theorem hc1959879 : (K28Cubic.c1 : ZMod 959879) ≠ 0 := by decide
theorem hpExp959879 : ¬ 959879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 959879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp959927 : Nat.Prime 959927 := by norm_num
theorem hc1959927 : (K28Cubic.c1 : ZMod 959927) ≠ 0 := by decide
theorem hpExp959927 : ¬ 959927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 959927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp959941 : Nat.Prime 959941 := by norm_num
theorem hc1959941 : (K28Cubic.c1 : ZMod 959941) ≠ 0 := by decide
theorem hpExp959941 : ¬ 959941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 959941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp959947 : Nat.Prime 959947 := by norm_num
theorem hc1959947 : (K28Cubic.c1 : ZMod 959947) ≠ 0 := by decide
theorem hpExp959947 : ¬ 959947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 959947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp959969 : Nat.Prime 959969 := by norm_num
theorem hc1959969 : (K28Cubic.c1 : ZMod 959969) ≠ 0 := by decide
theorem hpExp959969 : ¬ 959969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 959969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp960031 : Nat.Prime 960031 := by norm_num
theorem hc1960031 : (K28Cubic.c1 : ZMod 960031) ≠ 0 := by decide
theorem hpExp960031 : ¬ 960031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 960031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp960053 : Nat.Prime 960053 := by norm_num
theorem hc1960053 : (K28Cubic.c1 : ZMod 960053) ≠ 0 := by decide
theorem hpExp960053 : ¬ 960053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 960053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp960077 : Nat.Prime 960077 := by norm_num
theorem hc1960077 : (K28Cubic.c1 : ZMod 960077) ≠ 0 := by decide
theorem hpExp960077 : ¬ 960077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 960077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block75264

/-- Raw-root certificates 75264 through 75519; original columns are stored explicitly. -/
def cert75264 : Fin 256 → RootCert := ![
  { original := ⟨75281, by norm_num⟩, p := 956311, hp := Block75264.hp956311, r := 743193, t := 427946, hrt := by decide, hc1 := Block75264.hc1956311, hpExp := Block75264.hpExp956311, ht := by decide },
  { original := ⟨75282, by norm_num⟩, p := 956341, hp := Block75264.hp956341, r := 782581, t := 407842, hrt := by decide, hc1 := Block75264.hc1956341, hpExp := Block75264.hpExp956341, ht := by decide },
  { original := ⟨75283, by norm_num⟩, p := 956353, hp := Block75264.hp956353, r := 479917, t := 824858, hrt := by decide, hc1 := Block75264.hc1956353, hpExp := Block75264.hpExp956353, ht := by decide },
  { original := ⟨75284, by norm_num⟩, p := 956377, hp := Block75264.hp956377, r := 558800, t := 263178, hrt := by decide, hc1 := Block75264.hc1956377, hpExp := Block75264.hpExp956377, ht := by decide },
  { original := ⟨75285, by norm_num⟩, p := 956383, hp := Block75264.hp956383, r := 302005, t := 259155, hrt := by decide, hc1 := Block75264.hc1956383, hpExp := Block75264.hpExp956383, ht := by decide },
  { original := ⟨75286, by norm_num⟩, p := 956387, hp := Block75264.hp956387, r := 553052, t := 785004, hrt := by decide, hc1 := Block75264.hc1956387, hpExp := Block75264.hpExp956387, ht := by decide },
  { original := ⟨75287, by norm_num⟩, p := 956393, hp := Block75264.hp956393, r := 117206, t := 224384, hrt := by decide, hc1 := Block75264.hc1956393, hpExp := Block75264.hpExp956393, ht := by decide },
  { original := ⟨75288, by norm_num⟩, p := 956399, hp := Block75264.hp956399, r := 198073, t := 400946, hrt := by decide, hc1 := Block75264.hc1956399, hpExp := Block75264.hpExp956399, ht := by decide },
  { original := ⟨75289, by norm_num⟩, p := 956401, hp := Block75264.hp956401, r := 436794, t := 266513, hrt := by decide, hc1 := Block75264.hc1956401, hpExp := Block75264.hpExp956401, ht := by decide },
  { original := ⟨75290, by norm_num⟩, p := 956477, hp := Block75264.hp956477, r := 556391, t := 527836, hrt := by decide, hc1 := Block75264.hc1956477, hpExp := Block75264.hpExp956477, ht := by decide },
  { original := ⟨75291, by norm_num⟩, p := 956503, hp := Block75264.hp956503, r := 793417, t := 929803, hrt := by decide, hc1 := Block75264.hc1956503, hpExp := Block75264.hpExp956503, ht := by decide },
  { original := ⟨75292, by norm_num⟩, p := 956513, hp := Block75264.hp956513, r := 370281, t := 42550, hrt := by decide, hc1 := Block75264.hc1956513, hpExp := Block75264.hpExp956513, ht := by decide },
  { original := ⟨75293, by norm_num⟩, p := 956521, hp := Block75264.hp956521, r := 86867, t := 617999, hrt := by decide, hc1 := Block75264.hc1956521, hpExp := Block75264.hpExp956521, ht := by decide },
  { original := ⟨75294, by norm_num⟩, p := 956521, hp := Block75264.hp956521, r := 520181, t := 466300, hrt := by decide, hc1 := Block75264.hc1956521, hpExp := Block75264.hpExp956521, ht := by decide },
  { original := ⟨75295, by norm_num⟩, p := 956521, hp := Block75264.hp956521, r := 716118, t := 828743, hrt := by decide, hc1 := Block75264.hc1956521, hpExp := Block75264.hpExp956521, ht := by decide },
  { original := ⟨75296, by norm_num⟩, p := 956569, hp := Block75264.hp956569, r := 663756, t := 852053, hrt := by decide, hc1 := Block75264.hc1956569, hpExp := Block75264.hpExp956569, ht := by decide },
  { original := ⟨75297, by norm_num⟩, p := 956587, hp := Block75264.hp956587, r := 729663, t := 185454, hrt := by decide, hc1 := Block75264.hc1956587, hpExp := Block75264.hpExp956587, ht := by decide },
  { original := ⟨75298, by norm_num⟩, p := 956617, hp := Block75264.hp956617, r := 46175, t := 585188, hrt := by decide, hc1 := Block75264.hc1956617, hpExp := Block75264.hpExp956617, ht := by decide },
  { original := ⟨75299, by norm_num⟩, p := 956633, hp := Block75264.hp956633, r := 582101, t := 753383, hrt := by decide, hc1 := Block75264.hc1956633, hpExp := Block75264.hpExp956633, ht := by decide },
  { original := ⟨75300, by norm_num⟩, p := 956689, hp := Block75264.hp956689, r := 714955, t := 767615, hrt := by decide, hc1 := Block75264.hc1956689, hpExp := Block75264.hpExp956689, ht := by decide },
  { original := ⟨75301, by norm_num⟩, p := 956699, hp := Block75264.hp956699, r := 421519, t := 88994, hrt := by decide, hc1 := Block75264.hc1956699, hpExp := Block75264.hpExp956699, ht := by decide },
  { original := ⟨75302, by norm_num⟩, p := 956713, hp := Block75264.hp956713, r := 432957, t := 98932, hrt := by decide, hc1 := Block75264.hc1956713, hpExp := Block75264.hpExp956713, ht := by decide },
  { original := ⟨75303, by norm_num⟩, p := 956789, hp := Block75264.hp956789, r := 366686, t := 934341, hrt := by decide, hc1 := Block75264.hc1956789, hpExp := Block75264.hpExp956789, ht := by decide },
  { original := ⟨75304, by norm_num⟩, p := 956801, hp := Block75264.hp956801, r := 183762, t := 897994, hrt := by decide, hc1 := Block75264.hc1956801, hpExp := Block75264.hpExp956801, ht := by decide },
  { original := ⟨75305, by norm_num⟩, p := 956831, hp := Block75264.hp956831, r := 450885, t := 294386, hrt := by decide, hc1 := Block75264.hc1956831, hpExp := Block75264.hpExp956831, ht := by decide },
  { original := ⟨75306, by norm_num⟩, p := 956843, hp := Block75264.hp956843, r := 462557, t := 515197, hrt := by decide, hc1 := Block75264.hc1956843, hpExp := Block75264.hpExp956843, ht := by decide },
  { original := ⟨75307, by norm_num⟩, p := 956861, hp := Block75264.hp956861, r := 64561, t := 743771, hrt := by decide, hc1 := Block75264.hc1956861, hpExp := Block75264.hpExp956861, ht := by decide },
  { original := ⟨75308, by norm_num⟩, p := 956881, hp := Block75264.hp956881, r := 726001, t := 860703, hrt := by decide, hc1 := Block75264.hc1956881, hpExp := Block75264.hpExp956881, ht := by decide },
  { original := ⟨75309, by norm_num⟩, p := 956903, hp := Block75264.hp956903, r := 674171, t := 803448, hrt := by decide, hc1 := Block75264.hc1956903, hpExp := Block75264.hpExp956903, ht := by decide },
  { original := ⟨75310, by norm_num⟩, p := 956909, hp := Block75264.hp956909, r := 315008, t := 762903, hrt := by decide, hc1 := Block75264.hc1956909, hpExp := Block75264.hpExp956909, ht := by decide },
  { original := ⟨75311, by norm_num⟩, p := 956929, hp := Block75264.hp956929, r := 222096, t := 237188, hrt := by decide, hc1 := Block75264.hc1956929, hpExp := Block75264.hpExp956929, ht := by decide },
  { original := ⟨75312, by norm_num⟩, p := 956929, hp := Block75264.hp956929, r := 442064, t := 877067, hrt := by decide, hc1 := Block75264.hc1956929, hpExp := Block75264.hpExp956929, ht := by decide },
  { original := ⟨75313, by norm_num⟩, p := 956929, hp := Block75264.hp956929, r := 557869, t := 799603, hrt := by decide, hc1 := Block75264.hc1956929, hpExp := Block75264.hpExp956929, ht := by decide },
  { original := ⟨75314, by norm_num⟩, p := 956951, hp := Block75264.hp956951, r := 471161, t := 421581, hrt := by decide, hc1 := Block75264.hc1956951, hpExp := Block75264.hpExp956951, ht := by decide },
  { original := ⟨75315, by norm_num⟩, p := 956951, hp := Block75264.hp956951, r := 633805, t := 90803, hrt := by decide, hc1 := Block75264.hc1956951, hpExp := Block75264.hpExp956951, ht := by decide },
  { original := ⟨75316, by norm_num⟩, p := 956951, hp := Block75264.hp956951, r := 744533, t := 444567, hrt := by decide, hc1 := Block75264.hc1956951, hpExp := Block75264.hpExp956951, ht := by decide },
  { original := ⟨75317, by norm_num⟩, p := 956953, hp := Block75264.hp956953, r := 66823, t := 59795, hrt := by decide, hc1 := Block75264.hc1956953, hpExp := Block75264.hpExp956953, ht := by decide },
  { original := ⟨75318, by norm_num⟩, p := 956987, hp := Block75264.hp956987, r := 417729, t := 568564, hrt := by decide, hc1 := Block75264.hc1956987, hpExp := Block75264.hpExp956987, ht := by decide },
  { original := ⟨75319, by norm_num⟩, p := 956993, hp := Block75264.hp956993, r := 345122, t := 398691, hrt := by decide, hc1 := Block75264.hc1956993, hpExp := Block75264.hpExp956993, ht := by decide },
  { original := ⟨75320, by norm_num⟩, p := 956999, hp := Block75264.hp956999, r := 475286, t := 653462, hrt := by decide, hc1 := Block75264.hc1956999, hpExp := Block75264.hpExp956999, ht := by decide },
  { original := ⟨75321, by norm_num⟩, p := 957037, hp := Block75264.hp957037, r := 115991, t := 485566, hrt := by decide, hc1 := Block75264.hc1957037, hpExp := Block75264.hpExp957037, ht := by decide },
  { original := ⟨75322, by norm_num⟩, p := 957041, hp := Block75264.hp957041, r := 727615, t := 127904, hrt := by decide, hc1 := Block75264.hc1957041, hpExp := Block75264.hpExp957041, ht := by decide },
  { original := ⟨75323, by norm_num⟩, p := 957043, hp := Block75264.hp957043, r := 10614, t := 332172, hrt := by decide, hc1 := Block75264.hc1957043, hpExp := Block75264.hpExp957043, ht := by decide },
  { original := ⟨75324, by norm_num⟩, p := 957071, hp := Block75264.hp957071, r := 126868, t := 524675, hrt := by decide, hc1 := Block75264.hc1957071, hpExp := Block75264.hpExp957071, ht := by decide },
  { original := ⟨75325, by norm_num⟩, p := 957091, hp := Block75264.hp957091, r := 396387, t := 535651, hrt := by decide, hc1 := Block75264.hc1957091, hpExp := Block75264.hpExp957091, ht := by decide },
  { original := ⟨75326, by norm_num⟩, p := 957109, hp := Block75264.hp957109, r := 378216, t := 361812, hrt := by decide, hc1 := Block75264.hc1957109, hpExp := Block75264.hpExp957109, ht := by decide },
  { original := ⟨75327, by norm_num⟩, p := 957109, hp := Block75264.hp957109, r := 443521, t := 770834, hrt := by decide, hc1 := Block75264.hc1957109, hpExp := Block75264.hpExp957109, ht := by decide },
  { original := ⟨75328, by norm_num⟩, p := 957109, hp := Block75264.hp957109, r := 508317, t := 781572, hrt := by decide, hc1 := Block75264.hc1957109, hpExp := Block75264.hpExp957109, ht := by decide },
  { original := ⟨75329, by norm_num⟩, p := 957139, hp := Block75264.hp957139, r := 252186, t := 895234, hrt := by decide, hc1 := Block75264.hc1957139, hpExp := Block75264.hpExp957139, ht := by decide },
  { original := ⟨75330, by norm_num⟩, p := 957161, hp := Block75264.hp957161, r := 170835, t := 600047, hrt := by decide, hc1 := Block75264.hc1957161, hpExp := Block75264.hpExp957161, ht := by decide },
  { original := ⟨75331, by norm_num⟩, p := 957161, hp := Block75264.hp957161, r := 298833, t := 605994, hrt := by decide, hc1 := Block75264.hc1957161, hpExp := Block75264.hpExp957161, ht := by decide },
  { original := ⟨75332, by norm_num⟩, p := 957161, hp := Block75264.hp957161, r := 615661, t := 708281, hrt := by decide, hc1 := Block75264.hc1957161, hpExp := Block75264.hpExp957161, ht := by decide },
  { original := ⟨75333, by norm_num⟩, p := 957169, hp := Block75264.hp957169, r := 539721, t := 858511, hrt := by decide, hc1 := Block75264.hc1957169, hpExp := Block75264.hpExp957169, ht := by decide },
  { original := ⟨75334, by norm_num⟩, p := 957181, hp := Block75264.hp957181, r := 333214, t := 277441, hrt := by decide, hc1 := Block75264.hc1957181, hpExp := Block75264.hpExp957181, ht := by decide },
  { original := ⟨75335, by norm_num⟩, p := 957181, hp := Block75264.hp957181, r := 396444, t := 492072, hrt := by decide, hc1 := Block75264.hc1957181, hpExp := Block75264.hpExp957181, ht := by decide },
  { original := ⟨75336, by norm_num⟩, p := 957181, hp := Block75264.hp957181, r := 637803, t := 187668, hrt := by decide, hc1 := Block75264.hc1957181, hpExp := Block75264.hpExp957181, ht := by decide },
  { original := ⟨75337, by norm_num⟩, p := 957193, hp := Block75264.hp957193, r := 858864, t := 695108, hrt := by decide, hc1 := Block75264.hc1957193, hpExp := Block75264.hpExp957193, ht := by decide },
  { original := ⟨75338, by norm_num⟩, p := 957221, hp := Block75264.hp957221, r := 779618, t := 330017, hrt := by decide, hc1 := Block75264.hc1957221, hpExp := Block75264.hpExp957221, ht := by decide },
  { original := ⟨75339, by norm_num⟩, p := 957221, hp := Block75264.hp957221, r := 790302, t := 281258, hrt := by decide, hc1 := Block75264.hc1957221, hpExp := Block75264.hpExp957221, ht := by decide },
  { original := ⟨75340, by norm_num⟩, p := 957221, hp := Block75264.hp957221, r := 822321, t := 345946, hrt := by decide, hc1 := Block75264.hc1957221, hpExp := Block75264.hpExp957221, ht := by decide },
  { original := ⟨75341, by norm_num⟩, p := 957241, hp := Block75264.hp957241, r := 200847, t := 606505, hrt := by decide, hc1 := Block75264.hc1957241, hpExp := Block75264.hpExp957241, ht := by decide },
  { original := ⟨75342, by norm_num⟩, p := 957247, hp := Block75264.hp957247, r := 125800, t := 411193, hrt := by decide, hc1 := Block75264.hc1957247, hpExp := Block75264.hpExp957247, ht := by decide },
  { original := ⟨75343, by norm_num⟩, p := 957247, hp := Block75264.hp957247, r := 584788, t := 621204, hrt := by decide, hc1 := Block75264.hc1957247, hpExp := Block75264.hpExp957247, ht := by decide },
  { original := ⟨75344, by norm_num⟩, p := 957247, hp := Block75264.hp957247, r := 944949, t := 882097, hrt := by decide, hc1 := Block75264.hc1957247, hpExp := Block75264.hpExp957247, ht := by decide },
  { original := ⟨75345, by norm_num⟩, p := 957263, hp := Block75264.hp957263, r := 307906, t := 175474, hrt := by decide, hc1 := Block75264.hc1957263, hpExp := Block75264.hpExp957263, ht := by decide },
  { original := ⟨75346, by norm_num⟩, p := 957263, hp := Block75264.hp957263, r := 466023, t := 657403, hrt := by decide, hc1 := Block75264.hc1957263, hpExp := Block75264.hpExp957263, ht := by decide },
  { original := ⟨75347, by norm_num⟩, p := 957263, hp := Block75264.hp957263, r := 883710, t := 124386, hrt := by decide, hc1 := Block75264.hc1957263, hpExp := Block75264.hpExp957263, ht := by decide },
  { original := ⟨75348, by norm_num⟩, p := 957289, hp := Block75264.hp957289, r := 687580, t := 61142, hrt := by decide, hc1 := Block75264.hc1957289, hpExp := Block75264.hpExp957289, ht := by decide },
  { original := ⟨75349, by norm_num⟩, p := 957331, hp := Block75264.hp957331, r := 785847, t := 12651, hrt := by decide, hc1 := Block75264.hc1957331, hpExp := Block75264.hpExp957331, ht := by decide },
  { original := ⟨75350, by norm_num⟩, p := 957337, hp := Block75264.hp957337, r := 893163, t := 239619, hrt := by decide, hc1 := Block75264.hc1957337, hpExp := Block75264.hpExp957337, ht := by decide },
  { original := ⟨75351, by norm_num⟩, p := 957361, hp := Block75264.hp957361, r := 858598, t := 65389, hrt := by decide, hc1 := Block75264.hc1957361, hpExp := Block75264.hpExp957361, ht := by decide },
  { original := ⟨75352, by norm_num⟩, p := 957403, hp := Block75264.hp957403, r := 135150, t := 910342, hrt := by decide, hc1 := Block75264.hc1957403, hpExp := Block75264.hpExp957403, ht := by decide },
  { original := ⟨75353, by norm_num⟩, p := 957409, hp := Block75264.hp957409, r := 78197, t := 750205, hrt := by decide, hc1 := Block75264.hc1957409, hpExp := Block75264.hpExp957409, ht := by decide },
  { original := ⟨75354, by norm_num⟩, p := 957409, hp := Block75264.hp957409, r := 650657, t := 558924, hrt := by decide, hc1 := Block75264.hc1957409, hpExp := Block75264.hpExp957409, ht := by decide },
  { original := ⟨75355, by norm_num⟩, p := 957409, hp := Block75264.hp957409, r := 683186, t := 605689, hrt := by decide, hc1 := Block75264.hc1957409, hpExp := Block75264.hpExp957409, ht := by decide },
  { original := ⟨75356, by norm_num⟩, p := 957413, hp := Block75264.hp957413, r := 190773, t := 840580, hrt := by decide, hc1 := Block75264.hc1957413, hpExp := Block75264.hpExp957413, ht := by decide },
  { original := ⟨75357, by norm_num⟩, p := 957413, hp := Block75264.hp957413, r := 330450, t := 489880, hrt := by decide, hc1 := Block75264.hc1957413, hpExp := Block75264.hpExp957413, ht := by decide },
  { original := ⟨75358, by norm_num⟩, p := 957413, hp := Block75264.hp957413, r := 924252, t := 584366, hrt := by decide, hc1 := Block75264.hc1957413, hpExp := Block75264.hpExp957413, ht := by decide },
  { original := ⟨75359, by norm_num⟩, p := 957419, hp := Block75264.hp957419, r := 112130, t := 163368, hrt := by decide, hc1 := Block75264.hc1957419, hpExp := Block75264.hpExp957419, ht := by decide },
  { original := ⟨75360, by norm_num⟩, p := 957419, hp := Block75264.hp957419, r := 746278, t := 557182, hrt := by decide, hc1 := Block75264.hc1957419, hpExp := Block75264.hpExp957419, ht := by decide },
  { original := ⟨75361, by norm_num⟩, p := 957419, hp := Block75264.hp957419, r := 883925, t := 236869, hrt := by decide, hc1 := Block75264.hc1957419, hpExp := Block75264.hpExp957419, ht := by decide },
  { original := ⟨75362, by norm_num⟩, p := 957431, hp := Block75264.hp957431, r := 75363, t := 359309, hrt := by decide, hc1 := Block75264.hc1957431, hpExp := Block75264.hpExp957431, ht := by decide },
  { original := ⟨75363, by norm_num⟩, p := 957431, hp := Block75264.hp957431, r := 281554, t := 808678, hrt := by decide, hc1 := Block75264.hc1957431, hpExp := Block75264.hpExp957431, ht := by decide },
  { original := ⟨75364, by norm_num⟩, p := 957431, hp := Block75264.hp957431, r := 549954, t := 746875, hrt := by decide, hc1 := Block75264.hc1957431, hpExp := Block75264.hpExp957431, ht := by decide },
  { original := ⟨75365, by norm_num⟩, p := 957433, hp := Block75264.hp957433, r := 397802, t := 37048, hrt := by decide, hc1 := Block75264.hc1957433, hpExp := Block75264.hpExp957433, ht := by decide },
  { original := ⟨75366, by norm_num⟩, p := 957547, hp := Block75264.hp957547, r := 232686, t := 309980, hrt := by decide, hc1 := Block75264.hc1957547, hpExp := Block75264.hpExp957547, ht := by decide },
  { original := ⟨75367, by norm_num⟩, p := 957553, hp := Block75264.hp957553, r := 472616, t := 425126, hrt := by decide, hc1 := Block75264.hc1957553, hpExp := Block75264.hpExp957553, ht := by decide },
  { original := ⟨75368, by norm_num⟩, p := 957553, hp := Block75264.hp957553, r := 501425, t := 308726, hrt := by decide, hc1 := Block75264.hc1957553, hpExp := Block75264.hpExp957553, ht := by decide },
  { original := ⟨75369, by norm_num⟩, p := 957553, hp := Block75264.hp957553, r := 821704, t := 223701, hrt := by decide, hc1 := Block75264.hc1957553, hpExp := Block75264.hpExp957553, ht := by decide },
  { original := ⟨75370, by norm_num⟩, p := 957563, hp := Block75264.hp957563, r := 423055, t := 174059, hrt := by decide, hc1 := Block75264.hc1957563, hpExp := Block75264.hpExp957563, ht := by decide },
  { original := ⟨75371, by norm_num⟩, p := 957563, hp := Block75264.hp957563, r := 623980, t := 849230, hrt := by decide, hc1 := Block75264.hc1957563, hpExp := Block75264.hpExp957563, ht := by decide },
  { original := ⟨75372, by norm_num⟩, p := 957563, hp := Block75264.hp957563, r := 730362, t := 891837, hrt := by decide, hc1 := Block75264.hc1957563, hpExp := Block75264.hpExp957563, ht := by decide },
  { original := ⟨75373, by norm_num⟩, p := 957587, hp := Block75264.hp957587, r := 241143, t := 859963, hrt := by decide, hc1 := Block75264.hc1957587, hpExp := Block75264.hpExp957587, ht := by decide },
  { original := ⟨75374, by norm_num⟩, p := 957601, hp := Block75264.hp957601, r := 956467, t := 911576, hrt := by decide, hc1 := Block75264.hc1957601, hpExp := Block75264.hpExp957601, ht := by decide },
  { original := ⟨75375, by norm_num⟩, p := 957611, hp := Block75264.hp957611, r := 681678, t := 762058, hrt := by decide, hc1 := Block75264.hc1957611, hpExp := Block75264.hpExp957611, ht := by decide },
  { original := ⟨75376, by norm_num⟩, p := 957641, hp := Block75264.hp957641, r := 826624, t := 456160, hrt := by decide, hc1 := Block75264.hc1957641, hpExp := Block75264.hpExp957641, ht := by decide },
  { original := ⟨75377, by norm_num⟩, p := 957643, hp := Block75264.hp957643, r := 940814, t := 512426, hrt := by decide, hc1 := Block75264.hc1957643, hpExp := Block75264.hpExp957643, ht := by decide },
  { original := ⟨75378, by norm_num⟩, p := 957703, hp := Block75264.hp957703, r := 140874, t := 827446, hrt := by decide, hc1 := Block75264.hc1957703, hpExp := Block75264.hpExp957703, ht := by decide },
  { original := ⟨75379, by norm_num⟩, p := 957703, hp := Block75264.hp957703, r := 389230, t := 210902, hrt := by decide, hc1 := Block75264.hc1957703, hpExp := Block75264.hpExp957703, ht := by decide },
  { original := ⟨75380, by norm_num⟩, p := 957703, hp := Block75264.hp957703, r := 802545, t := 877058, hrt := by decide, hc1 := Block75264.hc1957703, hpExp := Block75264.hpExp957703, ht := by decide },
  { original := ⟨75381, by norm_num⟩, p := 957709, hp := Block75264.hp957709, r := 440837, t := 371792, hrt := by decide, hc1 := Block75264.hc1957709, hpExp := Block75264.hpExp957709, ht := by decide },
  { original := ⟨75382, by norm_num⟩, p := 957721, hp := Block75264.hp957721, r := 161975, t := 348144, hrt := by decide, hc1 := Block75264.hc1957721, hpExp := Block75264.hpExp957721, ht := by decide },
  { original := ⟨75383, by norm_num⟩, p := 957751, hp := Block75264.hp957751, r := 391593, t := 357876, hrt := by decide, hc1 := Block75264.hc1957751, hpExp := Block75264.hpExp957751, ht := by decide },
  { original := ⟨75384, by norm_num⟩, p := 957823, hp := Block75264.hp957823, r := 594307, t := 865971, hrt := by decide, hc1 := Block75264.hc1957823, hpExp := Block75264.hpExp957823, ht := by decide },
  { original := ⟨75385, by norm_num⟩, p := 957851, hp := Block75264.hp957851, r := 335577, t := 619038, hrt := by decide, hc1 := Block75264.hc1957851, hpExp := Block75264.hpExp957851, ht := by decide },
  { original := ⟨75386, by norm_num⟩, p := 957871, hp := Block75264.hp957871, r := 663112, t := 105270, hrt := by decide, hc1 := Block75264.hc1957871, hpExp := Block75264.hpExp957871, ht := by decide },
  { original := ⟨75387, by norm_num⟩, p := 957877, hp := Block75264.hp957877, r := 828765, t := 3829, hrt := by decide, hc1 := Block75264.hc1957877, hpExp := Block75264.hpExp957877, ht := by decide },
  { original := ⟨75388, by norm_num⟩, p := 957949, hp := Block75264.hp957949, r := 901510, t := 671518, hrt := by decide, hc1 := Block75264.hc1957949, hpExp := Block75264.hpExp957949, ht := by decide },
  { original := ⟨75389, by norm_num⟩, p := 957991, hp := Block75264.hp957991, r := 780339, t := 698121, hrt := by decide, hc1 := Block75264.hc1957991, hpExp := Block75264.hpExp957991, ht := by decide },
  { original := ⟨75390, by norm_num⟩, p := 958049, hp := Block75264.hp958049, r := 757111, t := 93963, hrt := by decide, hc1 := Block75264.hc1958049, hpExp := Block75264.hpExp958049, ht := by decide },
  { original := ⟨75391, by norm_num⟩, p := 958121, hp := Block75264.hp958121, r := 451520, t := 837779, hrt := by decide, hc1 := Block75264.hc1958121, hpExp := Block75264.hpExp958121, ht := by decide },
  { original := ⟨75392, by norm_num⟩, p := 958141, hp := Block75264.hp958141, r := 35210, t := 860698, hrt := by decide, hc1 := Block75264.hc1958141, hpExp := Block75264.hpExp958141, ht := by decide },
  { original := ⟨75393, by norm_num⟩, p := 958141, hp := Block75264.hp958141, r := 292341, t := 258149, hrt := by decide, hc1 := Block75264.hc1958141, hpExp := Block75264.hpExp958141, ht := by decide },
  { original := ⟨75394, by norm_num⟩, p := 958141, hp := Block75264.hp958141, r := 858905, t := 797435, hrt := by decide, hc1 := Block75264.hc1958141, hpExp := Block75264.hpExp958141, ht := by decide },
  { original := ⟨75395, by norm_num⟩, p := 958159, hp := Block75264.hp958159, r := 632785, t := 536674, hrt := by decide, hc1 := Block75264.hc1958159, hpExp := Block75264.hpExp958159, ht := by decide },
  { original := ⟨75396, by norm_num⟩, p := 958183, hp := Block75264.hp958183, r := 954328, t := 735693, hrt := by decide, hc1 := Block75264.hc1958183, hpExp := Block75264.hpExp958183, ht := by decide },
  { original := ⟨75397, by norm_num⟩, p := 958213, hp := Block75264.hp958213, r := 621617, t := 677459, hrt := by decide, hc1 := Block75264.hc1958213, hpExp := Block75264.hpExp958213, ht := by decide },
  { original := ⟨75398, by norm_num⟩, p := 958289, hp := Block75264.hp958289, r := 504152, t := 400244, hrt := by decide, hc1 := Block75264.hc1958289, hpExp := Block75264.hpExp958289, ht := by decide },
  { original := ⟨75399, by norm_num⟩, p := 958319, hp := Block75264.hp958319, r := 203664, t := 560126, hrt := by decide, hc1 := Block75264.hc1958319, hpExp := Block75264.hpExp958319, ht := by decide },
  { original := ⟨75400, by norm_num⟩, p := 958327, hp := Block75264.hp958327, r := 888410, t := 855780, hrt := by decide, hc1 := Block75264.hc1958327, hpExp := Block75264.hpExp958327, ht := by decide },
  { original := ⟨75401, by norm_num⟩, p := 958333, hp := Block75264.hp958333, r := 902000, t := 816203, hrt := by decide, hc1 := Block75264.hc1958333, hpExp := Block75264.hpExp958333, ht := by decide },
  { original := ⟨75402, by norm_num⟩, p := 958339, hp := Block75264.hp958339, r := 592174, t := 173241, hrt := by decide, hc1 := Block75264.hc1958339, hpExp := Block75264.hpExp958339, ht := by decide },
  { original := ⟨75403, by norm_num⟩, p := 958343, hp := Block75264.hp958343, r := 506782, t := 135685, hrt := by decide, hc1 := Block75264.hc1958343, hpExp := Block75264.hpExp958343, ht := by decide },
  { original := ⟨75404, by norm_num⟩, p := 958343, hp := Block75264.hp958343, r := 702105, t := 796993, hrt := by decide, hc1 := Block75264.hc1958343, hpExp := Block75264.hpExp958343, ht := by decide },
  { original := ⟨75405, by norm_num⟩, p := 958343, hp := Block75264.hp958343, r := 949386, t := 25665, hrt := by decide, hc1 := Block75264.hc1958343, hpExp := Block75264.hpExp958343, ht := by decide },
  { original := ⟨75406, by norm_num⟩, p := 958351, hp := Block75264.hp958351, r := 480837, t := 663324, hrt := by decide, hc1 := Block75264.hc1958351, hpExp := Block75264.hpExp958351, ht := by decide },
  { original := ⟨75407, by norm_num⟩, p := 958357, hp := Block75264.hp958357, r := 537979, t := 635707, hrt := by decide, hc1 := Block75264.hc1958357, hpExp := Block75264.hpExp958357, ht := by decide },
  { original := ⟨75408, by norm_num⟩, p := 958361, hp := Block75264.hp958361, r := 419783, t := 526735, hrt := by decide, hc1 := Block75264.hc1958361, hpExp := Block75264.hpExp958361, ht := by decide },
  { original := ⟨75409, by norm_num⟩, p := 958367, hp := Block75264.hp958367, r := 28134, t := 546111, hrt := by decide, hc1 := Block75264.hc1958367, hpExp := Block75264.hpExp958367, ht := by decide },
  { original := ⟨75410, by norm_num⟩, p := 958367, hp := Block75264.hp958367, r := 277437, t := 34322, hrt := by decide, hc1 := Block75264.hc1958367, hpExp := Block75264.hpExp958367, ht := by decide },
  { original := ⟨75411, by norm_num⟩, p := 958367, hp := Block75264.hp958367, r := 424214, t := 377934, hrt := by decide, hc1 := Block75264.hc1958367, hpExp := Block75264.hpExp958367, ht := by decide },
  { original := ⟨75412, by norm_num⟩, p := 958381, hp := Block75264.hp958381, r := 104844, t := 151742, hrt := by decide, hc1 := Block75264.hc1958381, hpExp := Block75264.hpExp958381, ht := by decide },
  { original := ⟨75413, by norm_num⟩, p := 958393, hp := Block75264.hp958393, r := 680606, t := 195473, hrt := by decide, hc1 := Block75264.hc1958393, hpExp := Block75264.hpExp958393, ht := by decide },
  { original := ⟨75414, by norm_num⟩, p := 958423, hp := Block75264.hp958423, r := 90190, t := 821336, hrt := by decide, hc1 := Block75264.hc1958423, hpExp := Block75264.hpExp958423, ht := by decide },
  { original := ⟨75415, by norm_num⟩, p := 958423, hp := Block75264.hp958423, r := 90449, t := 566550, hrt := by decide, hc1 := Block75264.hc1958423, hpExp := Block75264.hpExp958423, ht := by decide },
  { original := ⟨75416, by norm_num⟩, p := 958423, hp := Block75264.hp958423, r := 437487, t := 528960, hrt := by decide, hc1 := Block75264.hc1958423, hpExp := Block75264.hpExp958423, ht := by decide },
  { original := ⟨75417, by norm_num⟩, p := 958439, hp := Block75264.hp958439, r := 41028, t := 830266, hrt := by decide, hc1 := Block75264.hc1958439, hpExp := Block75264.hpExp958439, ht := by decide },
  { original := ⟨75418, by norm_num⟩, p := 958439, hp := Block75264.hp958439, r := 78185, t := 217599, hrt := by decide, hc1 := Block75264.hc1958439, hpExp := Block75264.hpExp958439, ht := by decide },
  { original := ⟨75419, by norm_num⟩, p := 958439, hp := Block75264.hp958439, r := 336924, t := 869013, hrt := by decide, hc1 := Block75264.hc1958439, hpExp := Block75264.hpExp958439, ht := by decide },
  { original := ⟨75420, by norm_num⟩, p := 958481, hp := Block75264.hp958481, r := 36511, t := 829399, hrt := by decide, hc1 := Block75264.hc1958481, hpExp := Block75264.hpExp958481, ht := by decide },
  { original := ⟨75421, by norm_num⟩, p := 958487, hp := Block75264.hp958487, r := 301456, t := 822847, hrt := by decide, hc1 := Block75264.hc1958487, hpExp := Block75264.hpExp958487, ht := by decide },
  { original := ⟨75422, by norm_num⟩, p := 958519, hp := Block75264.hp958519, r := 598894, t := 263189, hrt := by decide, hc1 := Block75264.hc1958519, hpExp := Block75264.hpExp958519, ht := by decide },
  { original := ⟨75423, by norm_num⟩, p := 958523, hp := Block75264.hp958523, r := 241463, t := 304784, hrt := by decide, hc1 := Block75264.hc1958523, hpExp := Block75264.hpExp958523, ht := by decide },
  { original := ⟨75424, by norm_num⟩, p := 958543, hp := Block75264.hp958543, r := 249633, t := 106637, hrt := by decide, hc1 := Block75264.hc1958543, hpExp := Block75264.hpExp958543, ht := by decide },
  { original := ⟨75425, by norm_num⟩, p := 958549, hp := Block75264.hp958549, r := 682588, t := 737112, hrt := by decide, hc1 := Block75264.hc1958549, hpExp := Block75264.hpExp958549, ht := by decide },
  { original := ⟨75426, by norm_num⟩, p := 958553, hp := Block75264.hp958553, r := 296976, t := 129069, hrt := by decide, hc1 := Block75264.hc1958553, hpExp := Block75264.hpExp958553, ht := by decide },
  { original := ⟨75427, by norm_num⟩, p := 958553, hp := Block75264.hp958553, r := 460552, t := 476088, hrt := by decide, hc1 := Block75264.hc1958553, hpExp := Block75264.hpExp958553, ht := by decide },
  { original := ⟨75428, by norm_num⟩, p := 958553, hp := Block75264.hp958553, r := 545554, t := 353396, hrt := by decide, hc1 := Block75264.hc1958553, hpExp := Block75264.hpExp958553, ht := by decide },
  { original := ⟨75429, by norm_num⟩, p := 958577, hp := Block75264.hp958577, r := 795509, t := 528417, hrt := by decide, hc1 := Block75264.hc1958577, hpExp := Block75264.hpExp958577, ht := by decide },
  { original := ⟨75430, by norm_num⟩, p := 958609, hp := Block75264.hp958609, r := 663242, t := 454741, hrt := by decide, hc1 := Block75264.hc1958609, hpExp := Block75264.hpExp958609, ht := by decide },
  { original := ⟨75431, by norm_num⟩, p := 958627, hp := Block75264.hp958627, r := 927818, t := 466286, hrt := by decide, hc1 := Block75264.hc1958627, hpExp := Block75264.hpExp958627, ht := by decide },
  { original := ⟨75432, by norm_num⟩, p := 958637, hp := Block75264.hp958637, r := 199523, t := 847283, hrt := by decide, hc1 := Block75264.hc1958637, hpExp := Block75264.hpExp958637, ht := by decide },
  { original := ⟨75433, by norm_num⟩, p := 958637, hp := Block75264.hp958637, r := 252640, t := 610937, hrt := by decide, hc1 := Block75264.hc1958637, hpExp := Block75264.hpExp958637, ht := by decide },
  { original := ⟨75434, by norm_num⟩, p := 958637, hp := Block75264.hp958637, r := 688257, t := 459054, hrt := by decide, hc1 := Block75264.hc1958637, hpExp := Block75264.hpExp958637, ht := by decide },
  { original := ⟨75435, by norm_num⟩, p := 958669, hp := Block75264.hp958669, r := 923056, t := 217545, hrt := by decide, hc1 := Block75264.hc1958669, hpExp := Block75264.hpExp958669, ht := by decide },
  { original := ⟨75436, by norm_num⟩, p := 958687, hp := Block75264.hp958687, r := 798206, t := 330207, hrt := by decide, hc1 := Block75264.hc1958687, hpExp := Block75264.hpExp958687, ht := by decide },
  { original := ⟨75437, by norm_num⟩, p := 958693, hp := Block75264.hp958693, r := 143205, t := 522841, hrt := by decide, hc1 := Block75264.hc1958693, hpExp := Block75264.hpExp958693, ht := by decide },
  { original := ⟨75438, by norm_num⟩, p := 958729, hp := Block75264.hp958729, r := 345916, t := 942343, hrt := by decide, hc1 := Block75264.hc1958729, hpExp := Block75264.hpExp958729, ht := by decide },
  { original := ⟨75439, by norm_num⟩, p := 958739, hp := Block75264.hp958739, r := 414464, t := 665372, hrt := by decide, hc1 := Block75264.hc1958739, hpExp := Block75264.hpExp958739, ht := by decide },
  { original := ⟨75440, by norm_num⟩, p := 958739, hp := Block75264.hp958739, r := 495345, t := 941544, hrt := by decide, hc1 := Block75264.hc1958739, hpExp := Block75264.hpExp958739, ht := by decide },
  { original := ⟨75441, by norm_num⟩, p := 958739, hp := Block75264.hp958739, r := 557427, t := 310562, hrt := by decide, hc1 := Block75264.hc1958739, hpExp := Block75264.hpExp958739, ht := by decide },
  { original := ⟨75442, by norm_num⟩, p := 958777, hp := Block75264.hp958777, r := 140206, t := 490625, hrt := by decide, hc1 := Block75264.hc1958777, hpExp := Block75264.hpExp958777, ht := by decide },
  { original := ⟨75443, by norm_num⟩, p := 958777, hp := Block75264.hp958777, r := 799343, t := 26697, hrt := by decide, hc1 := Block75264.hc1958777, hpExp := Block75264.hpExp958777, ht := by decide },
  { original := ⟨75444, by norm_num⟩, p := 958777, hp := Block75264.hp958777, r := 881359, t := 441455, hrt := by decide, hc1 := Block75264.hc1958777, hpExp := Block75264.hpExp958777, ht := by decide },
  { original := ⟨75445, by norm_num⟩, p := 958787, hp := Block75264.hp958787, r := 684311, t := 12171, hrt := by decide, hc1 := Block75264.hc1958787, hpExp := Block75264.hpExp958787, ht := by decide },
  { original := ⟨75446, by norm_num⟩, p := 958807, hp := Block75264.hp958807, r := 771629, t := 230635, hrt := by decide, hc1 := Block75264.hc1958807, hpExp := Block75264.hpExp958807, ht := by decide },
  { original := ⟨75447, by norm_num⟩, p := 958819, hp := Block75264.hp958819, r := 220169, t := 262910, hrt := by decide, hc1 := Block75264.hc1958819, hpExp := Block75264.hpExp958819, ht := by decide },
  { original := ⟨75448, by norm_num⟩, p := 958829, hp := Block75264.hp958829, r := 449796, t := 339595, hrt := by decide, hc1 := Block75264.hc1958829, hpExp := Block75264.hpExp958829, ht := by decide },
  { original := ⟨75449, by norm_num⟩, p := 958843, hp := Block75264.hp958843, r := 17907, t := 552844, hrt := by decide, hc1 := Block75264.hc1958843, hpExp := Block75264.hpExp958843, ht := by decide },
  { original := ⟨75450, by norm_num⟩, p := 958871, hp := Block75264.hp958871, r := 74946, t := 425664, hrt := by decide, hc1 := Block75264.hc1958871, hpExp := Block75264.hpExp958871, ht := by decide },
  { original := ⟨75451, by norm_num⟩, p := 958871, hp := Block75264.hp958871, r := 342173, t := 49607, hrt := by decide, hc1 := Block75264.hc1958871, hpExp := Block75264.hpExp958871, ht := by decide },
  { original := ⟨75452, by norm_num⟩, p := 958871, hp := Block75264.hp958871, r := 920302, t := 483600, hrt := by decide, hc1 := Block75264.hc1958871, hpExp := Block75264.hpExp958871, ht := by decide },
  { original := ⟨75453, by norm_num⟩, p := 958901, hp := Block75264.hp958901, r := 246005, t := 948505, hrt := by decide, hc1 := Block75264.hc1958901, hpExp := Block75264.hpExp958901, ht := by decide },
  { original := ⟨75454, by norm_num⟩, p := 958921, hp := Block75264.hp958921, r := 913113, t := 425088, hrt := by decide, hc1 := Block75264.hc1958921, hpExp := Block75264.hpExp958921, ht := by decide },
  { original := ⟨75455, by norm_num⟩, p := 958933, hp := Block75264.hp958933, r := 723159, t := 45441, hrt := by decide, hc1 := Block75264.hc1958933, hpExp := Block75264.hpExp958933, ht := by decide },
  { original := ⟨75456, by norm_num⟩, p := 958957, hp := Block75264.hp958957, r := 77972, t := 792282, hrt := by decide, hc1 := Block75264.hc1958957, hpExp := Block75264.hpExp958957, ht := by decide },
  { original := ⟨75457, by norm_num⟩, p := 958963, hp := Block75264.hp958963, r := 733077, t := 861072, hrt := by decide, hc1 := Block75264.hc1958963, hpExp := Block75264.hpExp958963, ht := by decide },
  { original := ⟨75458, by norm_num⟩, p := 958967, hp := Block75264.hp958967, r := 889024, t := 230157, hrt := by decide, hc1 := Block75264.hc1958967, hpExp := Block75264.hpExp958967, ht := by decide },
  { original := ⟨75459, by norm_num⟩, p := 958973, hp := Block75264.hp958973, r := 507474, t := 18180, hrt := by decide, hc1 := Block75264.hc1958973, hpExp := Block75264.hpExp958973, ht := by decide },
  { original := ⟨75460, by norm_num⟩, p := 958973, hp := Block75264.hp958973, r := 603726, t := 931632, hrt := by decide, hc1 := Block75264.hc1958973, hpExp := Block75264.hpExp958973, ht := by decide },
  { original := ⟨75461, by norm_num⟩, p := 958973, hp := Block75264.hp958973, r := 637165, t := 9161, hrt := by decide, hc1 := Block75264.hc1958973, hpExp := Block75264.hpExp958973, ht := by decide },
  { original := ⟨75462, by norm_num⟩, p := 959009, hp := Block75264.hp959009, r := 768794, t := 491583, hrt := by decide, hc1 := Block75264.hc1959009, hpExp := Block75264.hpExp959009, ht := by decide },
  { original := ⟨75463, by norm_num⟩, p := 959083, hp := Block75264.hp959083, r := 100950, t := 136912, hrt := by decide, hc1 := Block75264.hc1959083, hpExp := Block75264.hpExp959083, ht := by decide },
  { original := ⟨75464, by norm_num⟩, p := 959093, hp := Block75264.hp959093, r := 141041, t := 361405, hrt := by decide, hc1 := Block75264.hc1959093, hpExp := Block75264.hpExp959093, ht := by decide },
  { original := ⟨75465, by norm_num⟩, p := 959093, hp := Block75264.hp959093, r := 438004, t := 299098, hrt := by decide, hc1 := Block75264.hc1959093, hpExp := Block75264.hpExp959093, ht := by decide },
  { original := ⟨75466, by norm_num⟩, p := 959093, hp := Block75264.hp959093, r := 920395, t := 298590, hrt := by decide, hc1 := Block75264.hc1959093, hpExp := Block75264.hpExp959093, ht := by decide },
  { original := ⟨75467, by norm_num⟩, p := 959099, hp := Block75264.hp959099, r := 66430, t := 909013, hrt := by decide, hc1 := Block75264.hc1959099, hpExp := Block75264.hpExp959099, ht := by decide },
  { original := ⟨75468, by norm_num⟩, p := 959099, hp := Block75264.hp959099, r := 117281, t := 661443, hrt := by decide, hc1 := Block75264.hc1959099, hpExp := Block75264.hpExp959099, ht := by decide },
  { original := ⟨75469, by norm_num⟩, p := 959099, hp := Block75264.hp959099, r := 334783, t := 347742, hrt := by decide, hc1 := Block75264.hc1959099, hpExp := Block75264.hpExp959099, ht := by decide },
  { original := ⟨75470, by norm_num⟩, p := 959131, hp := Block75264.hp959131, r := 705043, t := 84062, hrt := by decide, hc1 := Block75264.hc1959131, hpExp := Block75264.hpExp959131, ht := by decide },
  { original := ⟨75471, by norm_num⟩, p := 959149, hp := Block75264.hp959149, r := 137439, t := 269232, hrt := by decide, hc1 := Block75264.hc1959149, hpExp := Block75264.hpExp959149, ht := by decide },
  { original := ⟨75472, by norm_num⟩, p := 959159, hp := Block75264.hp959159, r := 725794, t := 292244, hrt := by decide, hc1 := Block75264.hc1959159, hpExp := Block75264.hpExp959159, ht := by decide },
  { original := ⟨75473, by norm_num⟩, p := 959207, hp := Block75264.hp959207, r := 308449, t := 809164, hrt := by decide, hc1 := Block75264.hc1959207, hpExp := Block75264.hpExp959207, ht := by decide },
  { original := ⟨75474, by norm_num⟩, p := 959209, hp := Block75264.hp959209, r := 538211, t := 764808, hrt := by decide, hc1 := Block75264.hc1959209, hpExp := Block75264.hpExp959209, ht := by decide },
  { original := ⟨75475, by norm_num⟩, p := 959219, hp := Block75264.hp959219, r := 367776, t := 680865, hrt := by decide, hc1 := Block75264.hc1959219, hpExp := Block75264.hpExp959219, ht := by decide },
  { original := ⟨75476, by norm_num⟩, p := 959227, hp := Block75264.hp959227, r := 750137, t := 433852, hrt := by decide, hc1 := Block75264.hc1959227, hpExp := Block75264.hpExp959227, ht := by decide },
  { original := ⟨75477, by norm_num⟩, p := 959237, hp := Block75264.hp959237, r := 948523, t := 540337, hrt := by decide, hc1 := Block75264.hc1959237, hpExp := Block75264.hpExp959237, ht := by decide },
  { original := ⟨75478, by norm_num⟩, p := 959267, hp := Block75264.hp959267, r := 232810, t := 482906, hrt := by decide, hc1 := Block75264.hc1959267, hpExp := Block75264.hpExp959267, ht := by decide },
  { original := ⟨75479, by norm_num⟩, p := 959267, hp := Block75264.hp959267, r := 463131, t := 635101, hrt := by decide, hc1 := Block75264.hc1959267, hpExp := Block75264.hpExp959267, ht := by decide },
  { original := ⟨75480, by norm_num⟩, p := 959267, hp := Block75264.hp959267, r := 564834, t := 800527, hrt := by decide, hc1 := Block75264.hc1959267, hpExp := Block75264.hpExp959267, ht := by decide },
  { original := ⟨75481, by norm_num⟩, p := 959323, hp := Block75264.hp959323, r := 114544, t := 633847, hrt := by decide, hc1 := Block75264.hc1959323, hpExp := Block75264.hpExp959323, ht := by decide },
  { original := ⟨75482, by norm_num⟩, p := 959323, hp := Block75264.hp959323, r := 353181, t := 521236, hrt := by decide, hc1 := Block75264.hc1959323, hpExp := Block75264.hpExp959323, ht := by decide },
  { original := ⟨75483, by norm_num⟩, p := 959323, hp := Block75264.hp959323, r := 898841, t := 763563, hrt := by decide, hc1 := Block75264.hc1959323, hpExp := Block75264.hpExp959323, ht := by decide },
  { original := ⟨75484, by norm_num⟩, p := 959339, hp := Block75264.hp959339, r := 400162, t := 402978, hrt := by decide, hc1 := Block75264.hc1959339, hpExp := Block75264.hpExp959339, ht := by decide },
  { original := ⟨75485, by norm_num⟩, p := 959363, hp := Block75264.hp959363, r := 777718, t := 603537, hrt := by decide, hc1 := Block75264.hc1959363, hpExp := Block75264.hpExp959363, ht := by decide },
  { original := ⟨75486, by norm_num⟩, p := 959369, hp := Block75264.hp959369, r := 852601, t := 838601, hrt := by decide, hc1 := Block75264.hc1959369, hpExp := Block75264.hpExp959369, ht := by decide },
  { original := ⟨75487, by norm_num⟩, p := 959377, hp := Block75264.hp959377, r := 700407, t := 381627, hrt := by decide, hc1 := Block75264.hc1959377, hpExp := Block75264.hpExp959377, ht := by decide },
  { original := ⟨75488, by norm_num⟩, p := 959383, hp := Block75264.hp959383, r := 100346, t := 782193, hrt := by decide, hc1 := Block75264.hc1959383, hpExp := Block75264.hpExp959383, ht := by decide },
  { original := ⟨75489, by norm_num⟩, p := 959383, hp := Block75264.hp959383, r := 315187, t := 110187, hrt := by decide, hc1 := Block75264.hc1959383, hpExp := Block75264.hpExp959383, ht := by decide },
  { original := ⟨75490, by norm_num⟩, p := 959383, hp := Block75264.hp959383, r := 459959, t := 67003, hrt := by decide, hc1 := Block75264.hc1959383, hpExp := Block75264.hpExp959383, ht := by decide },
  { original := ⟨75491, by norm_num⟩, p := 959389, hp := Block75264.hp959389, r := 351869, t := 433600, hrt := by decide, hc1 := Block75264.hc1959389, hpExp := Block75264.hpExp959389, ht := by decide },
  { original := ⟨75492, by norm_num⟩, p := 959449, hp := Block75264.hp959449, r := 731621, t := 751007, hrt := by decide, hc1 := Block75264.hc1959449, hpExp := Block75264.hpExp959449, ht := by decide },
  { original := ⟨75493, by norm_num⟩, p := 959461, hp := Block75264.hp959461, r := 483901, t := 587732, hrt := by decide, hc1 := Block75264.hc1959461, hpExp := Block75264.hpExp959461, ht := by decide },
  { original := ⟨75494, by norm_num⟩, p := 959467, hp := Block75264.hp959467, r := 494145, t := 668940, hrt := by decide, hc1 := Block75264.hc1959467, hpExp := Block75264.hpExp959467, ht := by decide },
  { original := ⟨75495, by norm_num⟩, p := 959471, hp := Block75264.hp959471, r := 24403, t := 365596, hrt := by decide, hc1 := Block75264.hc1959471, hpExp := Block75264.hpExp959471, ht := by decide },
  { original := ⟨75496, by norm_num⟩, p := 959471, hp := Block75264.hp959471, r := 865347, t := 269535, hrt := by decide, hc1 := Block75264.hc1959471, hpExp := Block75264.hpExp959471, ht := by decide },
  { original := ⟨75497, by norm_num⟩, p := 959471, hp := Block75264.hp959471, r := 935806, t := 324340, hrt := by decide, hc1 := Block75264.hc1959471, hpExp := Block75264.hpExp959471, ht := by decide },
  { original := ⟨75498, by norm_num⟩, p := 959473, hp := Block75264.hp959473, r := 70454, t := 813669, hrt := by decide, hc1 := Block75264.hc1959473, hpExp := Block75264.hpExp959473, ht := by decide },
  { original := ⟨75499, by norm_num⟩, p := 959477, hp := Block75264.hp959477, r := 272896, t := 134464, hrt := by decide, hc1 := Block75264.hc1959477, hpExp := Block75264.hpExp959477, ht := by decide },
  { original := ⟨75500, by norm_num⟩, p := 959479, hp := Block75264.hp959479, r := 799561, t := 253516, hrt := by decide, hc1 := Block75264.hc1959479, hpExp := Block75264.hpExp959479, ht := by decide },
  { original := ⟨75501, by norm_num⟩, p := 959561, hp := Block75264.hp959561, r := 130575, t := 275947, hrt := by decide, hc1 := Block75264.hc1959561, hpExp := Block75264.hpExp959561, ht := by decide },
  { original := ⟨75502, by norm_num⟩, p := 959597, hp := Block75264.hp959597, r := 100940, t := 419036, hrt := by decide, hc1 := Block75264.hc1959597, hpExp := Block75264.hpExp959597, ht := by decide },
  { original := ⟨75503, by norm_num⟩, p := 959603, hp := Block75264.hp959603, r := 883646, t := 389470, hrt := by decide, hc1 := Block75264.hc1959603, hpExp := Block75264.hpExp959603, ht := by decide },
  { original := ⟨75504, by norm_num⟩, p := 959617, hp := Block75264.hp959617, r := 151142, t := 201926, hrt := by decide, hc1 := Block75264.hc1959617, hpExp := Block75264.hpExp959617, ht := by decide },
  { original := ⟨75505, by norm_num⟩, p := 959681, hp := Block75264.hp959681, r := 196401, t := 790235, hrt := by decide, hc1 := Block75264.hc1959681, hpExp := Block75264.hpExp959681, ht := by decide },
  { original := ⟨75506, by norm_num⟩, p := 959689, hp := Block75264.hp959689, r := 668426, t := 946328, hrt := by decide, hc1 := Block75264.hc1959689, hpExp := Block75264.hpExp959689, ht := by decide },
  { original := ⟨75507, by norm_num⟩, p := 959723, hp := Block75264.hp959723, r := 425610, t := 862769, hrt := by decide, hc1 := Block75264.hc1959723, hpExp := Block75264.hpExp959723, ht := by decide },
  { original := ⟨75508, by norm_num⟩, p := 959737, hp := Block75264.hp959737, r := 244784, t := 572808, hrt := by decide, hc1 := Block75264.hc1959737, hpExp := Block75264.hpExp959737, ht := by decide },
  { original := ⟨75509, by norm_num⟩, p := 959759, hp := Block75264.hp959759, r := 357218, t := 640145, hrt := by decide, hc1 := Block75264.hc1959759, hpExp := Block75264.hpExp959759, ht := by decide },
  { original := ⟨75510, by norm_num⟩, p := 959773, hp := Block75264.hp959773, r := 618937, t := 833034, hrt := by decide, hc1 := Block75264.hc1959773, hpExp := Block75264.hpExp959773, ht := by decide },
  { original := ⟨75511, by norm_num⟩, p := 959773, hp := Block75264.hp959773, r := 719132, t := 622128, hrt := by decide, hc1 := Block75264.hc1959773, hpExp := Block75264.hpExp959773, ht := by decide },
  { original := ⟨75512, by norm_num⟩, p := 959773, hp := Block75264.hp959773, r := 844020, t := 464384, hrt := by decide, hc1 := Block75264.hc1959773, hpExp := Block75264.hpExp959773, ht := by decide },
  { original := ⟨75513, by norm_num⟩, p := 959801, hp := Block75264.hp959801, r := 870818, t := 89200, hrt := by decide, hc1 := Block75264.hc1959801, hpExp := Block75264.hpExp959801, ht := by decide },
  { original := ⟨75514, by norm_num⟩, p := 959831, hp := Block75264.hp959831, r := 80825, t := 951288, hrt := by decide, hc1 := Block75264.hc1959831, hpExp := Block75264.hpExp959831, ht := by decide },
  { original := ⟨75515, by norm_num⟩, p := 959831, hp := Block75264.hp959831, r := 324416, t := 462298, hrt := by decide, hc1 := Block75264.hc1959831, hpExp := Block75264.hpExp959831, ht := by decide },
  { original := ⟨75516, by norm_num⟩, p := 959831, hp := Block75264.hp959831, r := 493259, t := 506076, hrt := by decide, hc1 := Block75264.hc1959831, hpExp := Block75264.hpExp959831, ht := by decide },
  { original := ⟨75517, by norm_num⟩, p := 959863, hp := Block75264.hp959863, r := 46201, t := 506825, hrt := by decide, hc1 := Block75264.hc1959863, hpExp := Block75264.hpExp959863, ht := by decide },
  { original := ⟨75518, by norm_num⟩, p := 959867, hp := Block75264.hp959867, r := 52867, t := 312491, hrt := by decide, hc1 := Block75264.hc1959867, hpExp := Block75264.hpExp959867, ht := by decide },
  { original := ⟨75519, by norm_num⟩, p := 959867, hp := Block75264.hp959867, r := 881841, t := 783753, hrt := by decide, hc1 := Block75264.hc1959867, hpExp := Block75264.hpExp959867, ht := by decide },
  { original := ⟨75520, by norm_num⟩, p := 959867, hp := Block75264.hp959867, r := 908658, t := 823490, hrt := by decide, hc1 := Block75264.hc1959867, hpExp := Block75264.hpExp959867, ht := by decide },
  { original := ⟨75521, by norm_num⟩, p := 959869, hp := Block75264.hp959869, r := 130213, t := 482265, hrt := by decide, hc1 := Block75264.hc1959869, hpExp := Block75264.hpExp959869, ht := by decide },
  { original := ⟨75522, by norm_num⟩, p := 959879, hp := Block75264.hp959879, r := 741058, t := 862358, hrt := by decide, hc1 := Block75264.hc1959879, hpExp := Block75264.hpExp959879, ht := by decide },
  { original := ⟨75523, by norm_num⟩, p := 959927, hp := Block75264.hp959927, r := 356491, t := 13537, hrt := by decide, hc1 := Block75264.hc1959927, hpExp := Block75264.hpExp959927, ht := by decide },
  { original := ⟨75524, by norm_num⟩, p := 959941, hp := Block75264.hp959941, r := 736809, t := 282942, hrt := by decide, hc1 := Block75264.hc1959941, hpExp := Block75264.hpExp959941, ht := by decide },
  { original := ⟨75525, by norm_num⟩, p := 959941, hp := Block75264.hp959941, r := 934479, t := 262857, hrt := by decide, hc1 := Block75264.hc1959941, hpExp := Block75264.hpExp959941, ht := by decide },
  { original := ⟨75526, by norm_num⟩, p := 959941, hp := Block75264.hp959941, r := 944638, t := 414142, hrt := by decide, hc1 := Block75264.hc1959941, hpExp := Block75264.hpExp959941, ht := by decide },
  { original := ⟨75527, by norm_num⟩, p := 959947, hp := Block75264.hp959947, r := 716403, t := 352332, hrt := by decide, hc1 := Block75264.hc1959947, hpExp := Block75264.hpExp959947, ht := by decide },
  { original := ⟨75528, by norm_num⟩, p := 959947, hp := Block75264.hp959947, r := 719870, t := 373565, hrt := by decide, hc1 := Block75264.hc1959947, hpExp := Block75264.hpExp959947, ht := by decide },
  { original := ⟨75529, by norm_num⟩, p := 959947, hp := Block75264.hp959947, r := 730545, t := 234050, hrt := by decide, hc1 := Block75264.hc1959947, hpExp := Block75264.hpExp959947, ht := by decide },
  { original := ⟨75530, by norm_num⟩, p := 959969, hp := Block75264.hp959969, r := 172739, t := 910690, hrt := by decide, hc1 := Block75264.hc1959969, hpExp := Block75264.hpExp959969, ht := by decide },
  { original := ⟨75531, by norm_num⟩, p := 959969, hp := Block75264.hp959969, r := 561410, t := 45473, hrt := by decide, hc1 := Block75264.hc1959969, hpExp := Block75264.hpExp959969, ht := by decide },
  { original := ⟨75532, by norm_num⟩, p := 959969, hp := Block75264.hp959969, r := 891358, t := 3806, hrt := by decide, hc1 := Block75264.hc1959969, hpExp := Block75264.hpExp959969, ht := by decide },
  { original := ⟨75533, by norm_num⟩, p := 960031, hp := Block75264.hp960031, r := 720758, t := 482286, hrt := by decide, hc1 := Block75264.hc1960031, hpExp := Block75264.hpExp960031, ht := by decide },
  { original := ⟨75534, by norm_num⟩, p := 960053, hp := Block75264.hp960053, r := 44932, t := 251432, hrt := by decide, hc1 := Block75264.hc1960053, hpExp := Block75264.hpExp960053, ht := by decide },
  { original := ⟨75535, by norm_num⟩, p := 960077, hp := Block75264.hp960077, r := 491839, t := 593949, hrt := by decide, hc1 := Block75264.hc1960077, hpExp := Block75264.hpExp960077, ht := by decide },
  { original := ⟨75536, by norm_num⟩, p := 960077, hp := Block75264.hp960077, r := 513286, t := 635893, hrt := by decide, hc1 := Block75264.hc1960077, hpExp := Block75264.hpExp960077, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime75264 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert75264 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert75264_original : CertSeq 75264 cert75264 := by intro i; fin_cases i <;> rfl

theorem cert75264_rawRoot (i : Fin 256) : rawEval (cert75264 i).p (cert75264 i).r = 0 := by
  exact cert_rawRoot (cert75264 i)

@[simp] theorem prime75264_absNorm (i : Fin 256) :
    (prime75264 i).asIdeal.absNorm = (cert75264 i).p := by
  simp [prime75264]

@[simp] theorem prime75264_inertiaDeg (i : Fin 256) :
    (prime75264 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime75264]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert75264_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert75264_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime75264_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime75264_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
