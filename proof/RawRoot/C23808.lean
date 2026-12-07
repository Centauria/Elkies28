import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block23808
theorem hp271969 : Nat.Prime 271969 := by norm_num
theorem hc1271969 : (K28Cubic.c1 : ZMod 271969) ≠ 0 := by decide
theorem hpExp271969 : ¬ 271969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 271969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp271981 : Nat.Prime 271981 := by norm_num
theorem hc1271981 : (K28Cubic.c1 : ZMod 271981) ≠ 0 := by decide
theorem hpExp271981 : ¬ 271981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 271981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp272011 : Nat.Prime 272011 := by norm_num
theorem hc1272011 : (K28Cubic.c1 : ZMod 272011) ≠ 0 := by decide
theorem hpExp272011 : ¬ 272011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 272011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp272039 : Nat.Prime 272039 := by norm_num
theorem hc1272039 : (K28Cubic.c1 : ZMod 272039) ≠ 0 := by decide
theorem hpExp272039 : ¬ 272039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 272039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp272053 : Nat.Prime 272053 := by norm_num
theorem hc1272053 : (K28Cubic.c1 : ZMod 272053) ≠ 0 := by decide
theorem hpExp272053 : ¬ 272053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 272053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp272093 : Nat.Prime 272093 := by norm_num
theorem hc1272093 : (K28Cubic.c1 : ZMod 272093) ≠ 0 := by decide
theorem hpExp272093 : ¬ 272093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 272093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp272131 : Nat.Prime 272131 := by norm_num
theorem hc1272131 : (K28Cubic.c1 : ZMod 272131) ≠ 0 := by decide
theorem hpExp272131 : ¬ 272131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 272131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp272183 : Nat.Prime 272183 := by norm_num
theorem hc1272183 : (K28Cubic.c1 : ZMod 272183) ≠ 0 := by decide
theorem hpExp272183 : ¬ 272183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 272183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp272201 : Nat.Prime 272201 := by norm_num
theorem hc1272201 : (K28Cubic.c1 : ZMod 272201) ≠ 0 := by decide
theorem hpExp272201 : ¬ 272201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 272201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp272203 : Nat.Prime 272203 := by norm_num
theorem hc1272203 : (K28Cubic.c1 : ZMod 272203) ≠ 0 := by decide
theorem hpExp272203 : ¬ 272203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 272203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp272231 : Nat.Prime 272231 := by norm_num
theorem hc1272231 : (K28Cubic.c1 : ZMod 272231) ≠ 0 := by decide
theorem hpExp272231 : ¬ 272231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 272231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp272249 : Nat.Prime 272249 := by norm_num
theorem hc1272249 : (K28Cubic.c1 : ZMod 272249) ≠ 0 := by decide
theorem hpExp272249 : ¬ 272249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 272249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp272263 : Nat.Prime 272263 := by norm_num
theorem hc1272263 : (K28Cubic.c1 : ZMod 272263) ≠ 0 := by decide
theorem hpExp272263 : ¬ 272263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 272263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp272299 : Nat.Prime 272299 := by norm_num
theorem hc1272299 : (K28Cubic.c1 : ZMod 272299) ≠ 0 := by decide
theorem hpExp272299 : ¬ 272299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 272299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp272317 : Nat.Prime 272317 := by norm_num
theorem hc1272317 : (K28Cubic.c1 : ZMod 272317) ≠ 0 := by decide
theorem hpExp272317 : ¬ 272317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 272317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp272329 : Nat.Prime 272329 := by norm_num
theorem hc1272329 : (K28Cubic.c1 : ZMod 272329) ≠ 0 := by decide
theorem hpExp272329 : ¬ 272329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 272329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp272333 : Nat.Prime 272333 := by norm_num
theorem hc1272333 : (K28Cubic.c1 : ZMod 272333) ≠ 0 := by decide
theorem hpExp272333 : ¬ 272333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 272333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp272341 : Nat.Prime 272341 := by norm_num
theorem hc1272341 : (K28Cubic.c1 : ZMod 272341) ≠ 0 := by decide
theorem hpExp272341 : ¬ 272341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 272341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp272347 : Nat.Prime 272347 := by norm_num
theorem hc1272347 : (K28Cubic.c1 : ZMod 272347) ≠ 0 := by decide
theorem hpExp272347 : ¬ 272347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 272347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp272359 : Nat.Prime 272359 := by norm_num
theorem hc1272359 : (K28Cubic.c1 : ZMod 272359) ≠ 0 := by decide
theorem hpExp272359 : ¬ 272359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 272359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp272369 : Nat.Prime 272369 := by norm_num
theorem hc1272369 : (K28Cubic.c1 : ZMod 272369) ≠ 0 := by decide
theorem hpExp272369 : ¬ 272369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 272369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp272383 : Nat.Prime 272383 := by norm_num
theorem hc1272383 : (K28Cubic.c1 : ZMod 272383) ≠ 0 := by decide
theorem hpExp272383 : ¬ 272383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 272383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp272399 : Nat.Prime 272399 := by norm_num
theorem hc1272399 : (K28Cubic.c1 : ZMod 272399) ≠ 0 := by decide
theorem hpExp272399 : ¬ 272399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 272399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp272411 : Nat.Prime 272411 := by norm_num
theorem hc1272411 : (K28Cubic.c1 : ZMod 272411) ≠ 0 := by decide
theorem hpExp272411 : ¬ 272411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 272411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp272417 : Nat.Prime 272417 := by norm_num
theorem hc1272417 : (K28Cubic.c1 : ZMod 272417) ≠ 0 := by decide
theorem hpExp272417 : ¬ 272417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 272417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp272423 : Nat.Prime 272423 := by norm_num
theorem hc1272423 : (K28Cubic.c1 : ZMod 272423) ≠ 0 := by decide
theorem hpExp272423 : ¬ 272423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 272423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp272453 : Nat.Prime 272453 := by norm_num
theorem hc1272453 : (K28Cubic.c1 : ZMod 272453) ≠ 0 := by decide
theorem hpExp272453 : ¬ 272453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 272453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp272477 : Nat.Prime 272477 := by norm_num
theorem hc1272477 : (K28Cubic.c1 : ZMod 272477) ≠ 0 := by decide
theorem hpExp272477 : ¬ 272477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 272477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp272533 : Nat.Prime 272533 := by norm_num
theorem hc1272533 : (K28Cubic.c1 : ZMod 272533) ≠ 0 := by decide
theorem hpExp272533 : ¬ 272533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 272533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp272539 : Nat.Prime 272539 := by norm_num
theorem hc1272539 : (K28Cubic.c1 : ZMod 272539) ≠ 0 := by decide
theorem hpExp272539 : ¬ 272539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 272539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp272549 : Nat.Prime 272549 := by norm_num
theorem hc1272549 : (K28Cubic.c1 : ZMod 272549) ≠ 0 := by decide
theorem hpExp272549 : ¬ 272549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 272549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp272563 : Nat.Prime 272563 := by norm_num
theorem hc1272563 : (K28Cubic.c1 : ZMod 272563) ≠ 0 := by decide
theorem hpExp272563 : ¬ 272563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 272563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp272567 : Nat.Prime 272567 := by norm_num
theorem hc1272567 : (K28Cubic.c1 : ZMod 272567) ≠ 0 := by decide
theorem hpExp272567 : ¬ 272567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 272567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp272581 : Nat.Prime 272581 := by norm_num
theorem hc1272581 : (K28Cubic.c1 : ZMod 272581) ≠ 0 := by decide
theorem hpExp272581 : ¬ 272581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 272581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp272603 : Nat.Prime 272603 := by norm_num
theorem hc1272603 : (K28Cubic.c1 : ZMod 272603) ≠ 0 := by decide
theorem hpExp272603 : ¬ 272603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 272603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp272683 : Nat.Prime 272683 := by norm_num
theorem hc1272683 : (K28Cubic.c1 : ZMod 272683) ≠ 0 := by decide
theorem hpExp272683 : ¬ 272683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 272683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp272693 : Nat.Prime 272693 := by norm_num
theorem hc1272693 : (K28Cubic.c1 : ZMod 272693) ≠ 0 := by decide
theorem hpExp272693 : ¬ 272693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 272693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp272759 : Nat.Prime 272759 := by norm_num
theorem hc1272759 : (K28Cubic.c1 : ZMod 272759) ≠ 0 := by decide
theorem hpExp272759 : ¬ 272759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 272759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp272761 : Nat.Prime 272761 := by norm_num
theorem hc1272761 : (K28Cubic.c1 : ZMod 272761) ≠ 0 := by decide
theorem hpExp272761 : ¬ 272761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 272761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp272771 : Nat.Prime 272771 := by norm_num
theorem hc1272771 : (K28Cubic.c1 : ZMod 272771) ≠ 0 := by decide
theorem hpExp272771 : ¬ 272771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 272771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp272777 : Nat.Prime 272777 := by norm_num
theorem hc1272777 : (K28Cubic.c1 : ZMod 272777) ≠ 0 := by decide
theorem hpExp272777 : ¬ 272777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 272777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp272863 : Nat.Prime 272863 := by norm_num
theorem hc1272863 : (K28Cubic.c1 : ZMod 272863) ≠ 0 := by decide
theorem hpExp272863 : ¬ 272863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 272863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp272879 : Nat.Prime 272879 := by norm_num
theorem hc1272879 : (K28Cubic.c1 : ZMod 272879) ≠ 0 := by decide
theorem hpExp272879 : ¬ 272879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 272879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp272887 : Nat.Prime 272887 := by norm_num
theorem hc1272887 : (K28Cubic.c1 : ZMod 272887) ≠ 0 := by decide
theorem hpExp272887 : ¬ 272887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 272887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp272903 : Nat.Prime 272903 := by norm_num
theorem hc1272903 : (K28Cubic.c1 : ZMod 272903) ≠ 0 := by decide
theorem hpExp272903 : ¬ 272903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 272903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp272917 : Nat.Prime 272917 := by norm_num
theorem hc1272917 : (K28Cubic.c1 : ZMod 272917) ≠ 0 := by decide
theorem hpExp272917 : ¬ 272917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 272917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp272927 : Nat.Prime 272927 := by norm_num
theorem hc1272927 : (K28Cubic.c1 : ZMod 272927) ≠ 0 := by decide
theorem hpExp272927 : ¬ 272927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 272927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp272933 : Nat.Prime 272933 := by norm_num
theorem hc1272933 : (K28Cubic.c1 : ZMod 272933) ≠ 0 := by decide
theorem hpExp272933 : ¬ 272933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 272933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp272959 : Nat.Prime 272959 := by norm_num
theorem hc1272959 : (K28Cubic.c1 : ZMod 272959) ≠ 0 := by decide
theorem hpExp272959 : ¬ 272959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 272959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp272971 : Nat.Prime 272971 := by norm_num
theorem hc1272971 : (K28Cubic.c1 : ZMod 272971) ≠ 0 := by decide
theorem hpExp272971 : ¬ 272971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 272971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp272981 : Nat.Prime 272981 := by norm_num
theorem hc1272981 : (K28Cubic.c1 : ZMod 272981) ≠ 0 := by decide
theorem hpExp272981 : ¬ 272981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 272981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp272983 : Nat.Prime 272983 := by norm_num
theorem hc1272983 : (K28Cubic.c1 : ZMod 272983) ≠ 0 := by decide
theorem hpExp272983 : ¬ 272983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 272983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp272999 : Nat.Prime 272999 := by norm_num
theorem hc1272999 : (K28Cubic.c1 : ZMod 272999) ≠ 0 := by decide
theorem hpExp272999 : ¬ 272999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 272999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp273043 : Nat.Prime 273043 := by norm_num
theorem hc1273043 : (K28Cubic.c1 : ZMod 273043) ≠ 0 := by decide
theorem hpExp273043 : ¬ 273043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 273043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp273059 : Nat.Prime 273059 := by norm_num
theorem hc1273059 : (K28Cubic.c1 : ZMod 273059) ≠ 0 := by decide
theorem hpExp273059 : ¬ 273059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 273059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp273061 : Nat.Prime 273061 := by norm_num
theorem hc1273061 : (K28Cubic.c1 : ZMod 273061) ≠ 0 := by decide
theorem hpExp273061 : ¬ 273061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 273061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp273067 : Nat.Prime 273067 := by norm_num
theorem hc1273067 : (K28Cubic.c1 : ZMod 273067) ≠ 0 := by decide
theorem hpExp273067 : ¬ 273067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 273067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp273073 : Nat.Prime 273073 := by norm_num
theorem hc1273073 : (K28Cubic.c1 : ZMod 273073) ≠ 0 := by decide
theorem hpExp273073 : ¬ 273073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 273073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp273083 : Nat.Prime 273083 := by norm_num
theorem hc1273083 : (K28Cubic.c1 : ZMod 273083) ≠ 0 := by decide
theorem hpExp273083 : ¬ 273083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 273083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp273113 : Nat.Prime 273113 := by norm_num
theorem hc1273113 : (K28Cubic.c1 : ZMod 273113) ≠ 0 := by decide
theorem hpExp273113 : ¬ 273113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 273113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp273157 : Nat.Prime 273157 := by norm_num
theorem hc1273157 : (K28Cubic.c1 : ZMod 273157) ≠ 0 := by decide
theorem hpExp273157 : ¬ 273157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 273157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp273233 : Nat.Prime 273233 := by norm_num
theorem hc1273233 : (K28Cubic.c1 : ZMod 273233) ≠ 0 := by decide
theorem hpExp273233 : ¬ 273233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 273233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp273253 : Nat.Prime 273253 := by norm_num
theorem hc1273253 : (K28Cubic.c1 : ZMod 273253) ≠ 0 := by decide
theorem hpExp273253 : ¬ 273253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 273253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp273271 : Nat.Prime 273271 := by norm_num
theorem hc1273271 : (K28Cubic.c1 : ZMod 273271) ≠ 0 := by decide
theorem hpExp273271 : ¬ 273271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 273271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp273281 : Nat.Prime 273281 := by norm_num
theorem hc1273281 : (K28Cubic.c1 : ZMod 273281) ≠ 0 := by decide
theorem hpExp273281 : ¬ 273281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 273281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp273283 : Nat.Prime 273283 := by norm_num
theorem hc1273283 : (K28Cubic.c1 : ZMod 273283) ≠ 0 := by decide
theorem hpExp273283 : ¬ 273283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 273283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp273289 : Nat.Prime 273289 := by norm_num
theorem hc1273289 : (K28Cubic.c1 : ZMod 273289) ≠ 0 := by decide
theorem hpExp273289 : ¬ 273289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 273289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp273311 : Nat.Prime 273311 := by norm_num
theorem hc1273311 : (K28Cubic.c1 : ZMod 273311) ≠ 0 := by decide
theorem hpExp273311 : ¬ 273311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 273311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp273313 : Nat.Prime 273313 := by norm_num
theorem hc1273313 : (K28Cubic.c1 : ZMod 273313) ≠ 0 := by decide
theorem hpExp273313 : ¬ 273313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 273313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp273323 : Nat.Prime 273323 := by norm_num
theorem hc1273323 : (K28Cubic.c1 : ZMod 273323) ≠ 0 := by decide
theorem hpExp273323 : ¬ 273323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 273323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp273349 : Nat.Prime 273349 := by norm_num
theorem hc1273349 : (K28Cubic.c1 : ZMod 273349) ≠ 0 := by decide
theorem hpExp273349 : ¬ 273349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 273349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp273367 : Nat.Prime 273367 := by norm_num
theorem hc1273367 : (K28Cubic.c1 : ZMod 273367) ≠ 0 := by decide
theorem hpExp273367 : ¬ 273367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 273367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp273433 : Nat.Prime 273433 := by norm_num
theorem hc1273433 : (K28Cubic.c1 : ZMod 273433) ≠ 0 := by decide
theorem hpExp273433 : ¬ 273433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 273433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp273457 : Nat.Prime 273457 := by norm_num
theorem hc1273457 : (K28Cubic.c1 : ZMod 273457) ≠ 0 := by decide
theorem hpExp273457 : ¬ 273457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 273457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp273503 : Nat.Prime 273503 := by norm_num
theorem hc1273503 : (K28Cubic.c1 : ZMod 273503) ≠ 0 := by decide
theorem hpExp273503 : ¬ 273503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 273503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp273517 : Nat.Prime 273517 := by norm_num
theorem hc1273517 : (K28Cubic.c1 : ZMod 273517) ≠ 0 := by decide
theorem hpExp273517 : ¬ 273517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 273517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp273601 : Nat.Prime 273601 := by norm_num
theorem hc1273601 : (K28Cubic.c1 : ZMod 273601) ≠ 0 := by decide
theorem hpExp273601 : ¬ 273601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 273601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp273613 : Nat.Prime 273613 := by norm_num
theorem hc1273613 : (K28Cubic.c1 : ZMod 273613) ≠ 0 := by decide
theorem hpExp273613 : ¬ 273613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 273613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp273617 : Nat.Prime 273617 := by norm_num
theorem hc1273617 : (K28Cubic.c1 : ZMod 273617) ≠ 0 := by decide
theorem hpExp273617 : ¬ 273617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 273617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp273643 : Nat.Prime 273643 := by norm_num
theorem hc1273643 : (K28Cubic.c1 : ZMod 273643) ≠ 0 := by decide
theorem hpExp273643 : ¬ 273643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 273643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp273653 : Nat.Prime 273653 := by norm_num
theorem hc1273653 : (K28Cubic.c1 : ZMod 273653) ≠ 0 := by decide
theorem hpExp273653 : ¬ 273653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 273653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp273697 : Nat.Prime 273697 := by norm_num
theorem hc1273697 : (K28Cubic.c1 : ZMod 273697) ≠ 0 := by decide
theorem hpExp273697 : ¬ 273697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 273697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp273719 : Nat.Prime 273719 := by norm_num
theorem hc1273719 : (K28Cubic.c1 : ZMod 273719) ≠ 0 := by decide
theorem hpExp273719 : ¬ 273719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 273719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp273739 : Nat.Prime 273739 := by norm_num
theorem hc1273739 : (K28Cubic.c1 : ZMod 273739) ≠ 0 := by decide
theorem hpExp273739 : ¬ 273739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 273739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp273787 : Nat.Prime 273787 := by norm_num
theorem hc1273787 : (K28Cubic.c1 : ZMod 273787) ≠ 0 := by decide
theorem hpExp273787 : ¬ 273787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 273787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp273797 : Nat.Prime 273797 := by norm_num
theorem hc1273797 : (K28Cubic.c1 : ZMod 273797) ≠ 0 := by decide
theorem hpExp273797 : ¬ 273797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 273797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp273803 : Nat.Prime 273803 := by norm_num
theorem hc1273803 : (K28Cubic.c1 : ZMod 273803) ≠ 0 := by decide
theorem hpExp273803 : ¬ 273803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 273803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp273827 : Nat.Prime 273827 := by norm_num
theorem hc1273827 : (K28Cubic.c1 : ZMod 273827) ≠ 0 := by decide
theorem hpExp273827 : ¬ 273827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 273827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp273857 : Nat.Prime 273857 := by norm_num
theorem hc1273857 : (K28Cubic.c1 : ZMod 273857) ≠ 0 := by decide
theorem hpExp273857 : ¬ 273857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 273857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp273881 : Nat.Prime 273881 := by norm_num
theorem hc1273881 : (K28Cubic.c1 : ZMod 273881) ≠ 0 := by decide
theorem hpExp273881 : ¬ 273881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 273881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp273919 : Nat.Prime 273919 := by norm_num
theorem hc1273919 : (K28Cubic.c1 : ZMod 273919) ≠ 0 := by decide
theorem hpExp273919 : ¬ 273919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 273919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp273929 : Nat.Prime 273929 := by norm_num
theorem hc1273929 : (K28Cubic.c1 : ZMod 273929) ≠ 0 := by decide
theorem hpExp273929 : ¬ 273929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 273929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp273941 : Nat.Prime 273941 := by norm_num
theorem hc1273941 : (K28Cubic.c1 : ZMod 273941) ≠ 0 := by decide
theorem hpExp273941 : ¬ 273941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 273941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp273943 : Nat.Prime 273943 := by norm_num
theorem hc1273943 : (K28Cubic.c1 : ZMod 273943) ≠ 0 := by decide
theorem hpExp273943 : ¬ 273943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 273943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp273967 : Nat.Prime 273967 := by norm_num
theorem hc1273967 : (K28Cubic.c1 : ZMod 273967) ≠ 0 := by decide
theorem hpExp273967 : ¬ 273967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 273967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp273971 : Nat.Prime 273971 := by norm_num
theorem hc1273971 : (K28Cubic.c1 : ZMod 273971) ≠ 0 := by decide
theorem hpExp273971 : ¬ 273971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 273971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp273979 : Nat.Prime 273979 := by norm_num
theorem hc1273979 : (K28Cubic.c1 : ZMod 273979) ≠ 0 := by decide
theorem hpExp273979 : ¬ 273979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 273979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp273997 : Nat.Prime 273997 := by norm_num
theorem hc1273997 : (K28Cubic.c1 : ZMod 273997) ≠ 0 := by decide
theorem hpExp273997 : ¬ 273997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 273997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp274061 : Nat.Prime 274061 := by norm_num
theorem hc1274061 : (K28Cubic.c1 : ZMod 274061) ≠ 0 := by decide
theorem hpExp274061 : ¬ 274061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 274061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp274081 : Nat.Prime 274081 := by norm_num
theorem hc1274081 : (K28Cubic.c1 : ZMod 274081) ≠ 0 := by decide
theorem hpExp274081 : ¬ 274081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 274081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp274093 : Nat.Prime 274093 := by norm_num
theorem hc1274093 : (K28Cubic.c1 : ZMod 274093) ≠ 0 := by decide
theorem hpExp274093 : ¬ 274093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 274093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp274121 : Nat.Prime 274121 := by norm_num
theorem hc1274121 : (K28Cubic.c1 : ZMod 274121) ≠ 0 := by decide
theorem hpExp274121 : ¬ 274121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 274121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp274123 : Nat.Prime 274123 := by norm_num
theorem hc1274123 : (K28Cubic.c1 : ZMod 274123) ≠ 0 := by decide
theorem hpExp274123 : ¬ 274123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 274123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp274139 : Nat.Prime 274139 := by norm_num
theorem hc1274139 : (K28Cubic.c1 : ZMod 274139) ≠ 0 := by decide
theorem hpExp274139 : ¬ 274139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 274139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp274147 : Nat.Prime 274147 := by norm_num
theorem hc1274147 : (K28Cubic.c1 : ZMod 274147) ≠ 0 := by decide
theorem hpExp274147 : ¬ 274147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 274147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp274163 : Nat.Prime 274163 := by norm_num
theorem hc1274163 : (K28Cubic.c1 : ZMod 274163) ≠ 0 := by decide
theorem hpExp274163 : ¬ 274163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 274163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp274199 : Nat.Prime 274199 := by norm_num
theorem hc1274199 : (K28Cubic.c1 : ZMod 274199) ≠ 0 := by decide
theorem hpExp274199 : ¬ 274199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 274199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp274237 : Nat.Prime 274237 := by norm_num
theorem hc1274237 : (K28Cubic.c1 : ZMod 274237) ≠ 0 := by decide
theorem hpExp274237 : ¬ 274237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 274237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp274243 : Nat.Prime 274243 := by norm_num
theorem hc1274243 : (K28Cubic.c1 : ZMod 274243) ≠ 0 := by decide
theorem hpExp274243 : ¬ 274243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 274243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp274271 : Nat.Prime 274271 := by norm_num
theorem hc1274271 : (K28Cubic.c1 : ZMod 274271) ≠ 0 := by decide
theorem hpExp274271 : ¬ 274271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 274271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp274277 : Nat.Prime 274277 := by norm_num
theorem hc1274277 : (K28Cubic.c1 : ZMod 274277) ≠ 0 := by decide
theorem hpExp274277 : ¬ 274277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 274277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp274283 : Nat.Prime 274283 := by norm_num
theorem hc1274283 : (K28Cubic.c1 : ZMod 274283) ≠ 0 := by decide
theorem hpExp274283 : ¬ 274283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 274283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp274301 : Nat.Prime 274301 := by norm_num
theorem hc1274301 : (K28Cubic.c1 : ZMod 274301) ≠ 0 := by decide
theorem hpExp274301 : ¬ 274301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 274301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp274333 : Nat.Prime 274333 := by norm_num
theorem hc1274333 : (K28Cubic.c1 : ZMod 274333) ≠ 0 := by decide
theorem hpExp274333 : ¬ 274333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 274333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp274349 : Nat.Prime 274349 := by norm_num
theorem hc1274349 : (K28Cubic.c1 : ZMod 274349) ≠ 0 := by decide
theorem hpExp274349 : ¬ 274349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 274349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp274357 : Nat.Prime 274357 := by norm_num
theorem hc1274357 : (K28Cubic.c1 : ZMod 274357) ≠ 0 := by decide
theorem hpExp274357 : ¬ 274357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 274357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp274361 : Nat.Prime 274361 := by norm_num
theorem hc1274361 : (K28Cubic.c1 : ZMod 274361) ≠ 0 := by decide
theorem hpExp274361 : ¬ 274361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 274361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp274403 : Nat.Prime 274403 := by norm_num
theorem hc1274403 : (K28Cubic.c1 : ZMod 274403) ≠ 0 := by decide
theorem hpExp274403 : ¬ 274403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 274403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp274423 : Nat.Prime 274423 := by norm_num
theorem hc1274423 : (K28Cubic.c1 : ZMod 274423) ≠ 0 := by decide
theorem hpExp274423 : ¬ 274423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 274423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp274441 : Nat.Prime 274441 := by norm_num
theorem hc1274441 : (K28Cubic.c1 : ZMod 274441) ≠ 0 := by decide
theorem hpExp274441 : ¬ 274441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 274441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp274451 : Nat.Prime 274451 := by norm_num
theorem hc1274451 : (K28Cubic.c1 : ZMod 274451) ≠ 0 := by decide
theorem hpExp274451 : ¬ 274451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 274451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp274471 : Nat.Prime 274471 := by norm_num
theorem hc1274471 : (K28Cubic.c1 : ZMod 274471) ≠ 0 := by decide
theorem hpExp274471 : ¬ 274471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 274471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp274489 : Nat.Prime 274489 := by norm_num
theorem hc1274489 : (K28Cubic.c1 : ZMod 274489) ≠ 0 := by decide
theorem hpExp274489 : ¬ 274489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 274489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp274517 : Nat.Prime 274517 := by norm_num
theorem hc1274517 : (K28Cubic.c1 : ZMod 274517) ≠ 0 := by decide
theorem hpExp274517 : ¬ 274517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 274517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp274529 : Nat.Prime 274529 := by norm_num
theorem hc1274529 : (K28Cubic.c1 : ZMod 274529) ≠ 0 := by decide
theorem hpExp274529 : ¬ 274529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 274529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp274579 : Nat.Prime 274579 := by norm_num
theorem hc1274579 : (K28Cubic.c1 : ZMod 274579) ≠ 0 := by decide
theorem hpExp274579 : ¬ 274579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 274579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp274583 : Nat.Prime 274583 := by norm_num
theorem hc1274583 : (K28Cubic.c1 : ZMod 274583) ≠ 0 := by decide
theorem hpExp274583 : ¬ 274583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 274583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp274591 : Nat.Prime 274591 := by norm_num
theorem hc1274591 : (K28Cubic.c1 : ZMod 274591) ≠ 0 := by decide
theorem hpExp274591 : ¬ 274591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 274591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp274609 : Nat.Prime 274609 := by norm_num
theorem hc1274609 : (K28Cubic.c1 : ZMod 274609) ≠ 0 := by decide
theorem hpExp274609 : ¬ 274609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 274609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp274627 : Nat.Prime 274627 := by norm_num
theorem hc1274627 : (K28Cubic.c1 : ZMod 274627) ≠ 0 := by decide
theorem hpExp274627 : ¬ 274627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 274627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp274667 : Nat.Prime 274667 := by norm_num
theorem hc1274667 : (K28Cubic.c1 : ZMod 274667) ≠ 0 := by decide
theorem hpExp274667 : ¬ 274667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 274667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp274697 : Nat.Prime 274697 := by norm_num
theorem hc1274697 : (K28Cubic.c1 : ZMod 274697) ≠ 0 := by decide
theorem hpExp274697 : ¬ 274697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 274697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp274709 : Nat.Prime 274709 := by norm_num
theorem hc1274709 : (K28Cubic.c1 : ZMod 274709) ≠ 0 := by decide
theorem hpExp274709 : ¬ 274709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 274709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp274711 : Nat.Prime 274711 := by norm_num
theorem hc1274711 : (K28Cubic.c1 : ZMod 274711) ≠ 0 := by decide
theorem hpExp274711 : ¬ 274711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 274711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp274723 : Nat.Prime 274723 := by norm_num
theorem hc1274723 : (K28Cubic.c1 : ZMod 274723) ≠ 0 := by decide
theorem hpExp274723 : ¬ 274723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 274723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp274739 : Nat.Prime 274739 := by norm_num
theorem hc1274739 : (K28Cubic.c1 : ZMod 274739) ≠ 0 := by decide
theorem hpExp274739 : ¬ 274739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 274739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp274777 : Nat.Prime 274777 := by norm_num
theorem hc1274777 : (K28Cubic.c1 : ZMod 274777) ≠ 0 := by decide
theorem hpExp274777 : ¬ 274777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 274777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp274783 : Nat.Prime 274783 := by norm_num
theorem hc1274783 : (K28Cubic.c1 : ZMod 274783) ≠ 0 := by decide
theorem hpExp274783 : ¬ 274783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 274783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp274837 : Nat.Prime 274837 := by norm_num
theorem hc1274837 : (K28Cubic.c1 : ZMod 274837) ≠ 0 := by decide
theorem hpExp274837 : ¬ 274837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 274837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp274843 : Nat.Prime 274843 := by norm_num
theorem hc1274843 : (K28Cubic.c1 : ZMod 274843) ≠ 0 := by decide
theorem hpExp274843 : ¬ 274843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 274843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp274847 : Nat.Prime 274847 := by norm_num
theorem hc1274847 : (K28Cubic.c1 : ZMod 274847) ≠ 0 := by decide
theorem hpExp274847 : ¬ 274847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 274847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp274853 : Nat.Prime 274853 := by norm_num
theorem hc1274853 : (K28Cubic.c1 : ZMod 274853) ≠ 0 := by decide
theorem hpExp274853 : ¬ 274853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 274853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp274861 : Nat.Prime 274861 := by norm_num
theorem hc1274861 : (K28Cubic.c1 : ZMod 274861) ≠ 0 := by decide
theorem hpExp274861 : ¬ 274861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 274861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp274867 : Nat.Prime 274867 := by norm_num
theorem hc1274867 : (K28Cubic.c1 : ZMod 274867) ≠ 0 := by decide
theorem hpExp274867 : ¬ 274867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 274867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp274871 : Nat.Prime 274871 := by norm_num
theorem hc1274871 : (K28Cubic.c1 : ZMod 274871) ≠ 0 := by decide
theorem hpExp274871 : ¬ 274871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 274871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp274943 : Nat.Prime 274943 := by norm_num
theorem hc1274943 : (K28Cubic.c1 : ZMod 274943) ≠ 0 := by decide
theorem hpExp274943 : ¬ 274943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 274943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp274951 : Nat.Prime 274951 := by norm_num
theorem hc1274951 : (K28Cubic.c1 : ZMod 274951) ≠ 0 := by decide
theorem hpExp274951 : ¬ 274951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 274951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp274961 : Nat.Prime 274961 := by norm_num
theorem hc1274961 : (K28Cubic.c1 : ZMod 274961) ≠ 0 := by decide
theorem hpExp274961 : ¬ 274961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 274961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp274993 : Nat.Prime 274993 := by norm_num
theorem hc1274993 : (K28Cubic.c1 : ZMod 274993) ≠ 0 := by decide
theorem hpExp274993 : ¬ 274993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 274993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp275003 : Nat.Prime 275003 := by norm_num
theorem hc1275003 : (K28Cubic.c1 : ZMod 275003) ≠ 0 := by decide
theorem hpExp275003 : ¬ 275003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 275003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp275039 : Nat.Prime 275039 := by norm_num
theorem hc1275039 : (K28Cubic.c1 : ZMod 275039) ≠ 0 := by decide
theorem hpExp275039 : ¬ 275039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 275039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp275053 : Nat.Prime 275053 := by norm_num
theorem hc1275053 : (K28Cubic.c1 : ZMod 275053) ≠ 0 := by decide
theorem hpExp275053 : ¬ 275053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 275053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp275059 : Nat.Prime 275059 := by norm_num
theorem hc1275059 : (K28Cubic.c1 : ZMod 275059) ≠ 0 := by decide
theorem hpExp275059 : ¬ 275059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 275059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp275083 : Nat.Prime 275083 := by norm_num
theorem hc1275083 : (K28Cubic.c1 : ZMod 275083) ≠ 0 := by decide
theorem hpExp275083 : ¬ 275083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 275083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp275087 : Nat.Prime 275087 := by norm_num
theorem hc1275087 : (K28Cubic.c1 : ZMod 275087) ≠ 0 := by decide
theorem hpExp275087 : ¬ 275087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 275087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp275129 : Nat.Prime 275129 := by norm_num
theorem hc1275129 : (K28Cubic.c1 : ZMod 275129) ≠ 0 := by decide
theorem hpExp275129 : ¬ 275129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 275129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp275131 : Nat.Prime 275131 := by norm_num
theorem hc1275131 : (K28Cubic.c1 : ZMod 275131) ≠ 0 := by decide
theorem hpExp275131 : ¬ 275131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 275131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp275161 : Nat.Prime 275161 := by norm_num
theorem hc1275161 : (K28Cubic.c1 : ZMod 275161) ≠ 0 := by decide
theorem hpExp275161 : ¬ 275161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 275161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp275167 : Nat.Prime 275167 := by norm_num
theorem hc1275167 : (K28Cubic.c1 : ZMod 275167) ≠ 0 := by decide
theorem hpExp275167 : ¬ 275167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 275167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp275183 : Nat.Prime 275183 := by norm_num
theorem hc1275183 : (K28Cubic.c1 : ZMod 275183) ≠ 0 := by decide
theorem hpExp275183 : ¬ 275183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 275183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp275201 : Nat.Prime 275201 := by norm_num
theorem hc1275201 : (K28Cubic.c1 : ZMod 275201) ≠ 0 := by decide
theorem hpExp275201 : ¬ 275201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 275201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp275207 : Nat.Prime 275207 := by norm_num
theorem hc1275207 : (K28Cubic.c1 : ZMod 275207) ≠ 0 := by decide
theorem hpExp275207 : ¬ 275207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 275207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp275251 : Nat.Prime 275251 := by norm_num
theorem hc1275251 : (K28Cubic.c1 : ZMod 275251) ≠ 0 := by decide
theorem hpExp275251 : ¬ 275251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 275251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp275263 : Nat.Prime 275263 := by norm_num
theorem hc1275263 : (K28Cubic.c1 : ZMod 275263) ≠ 0 := by decide
theorem hpExp275263 : ¬ 275263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 275263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp275269 : Nat.Prime 275269 := by norm_num
theorem hc1275269 : (K28Cubic.c1 : ZMod 275269) ≠ 0 := by decide
theorem hpExp275269 : ¬ 275269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 275269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp275299 : Nat.Prime 275299 := by norm_num
theorem hc1275299 : (K28Cubic.c1 : ZMod 275299) ≠ 0 := by decide
theorem hpExp275299 : ¬ 275299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 275299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp275309 : Nat.Prime 275309 := by norm_num
theorem hc1275309 : (K28Cubic.c1 : ZMod 275309) ≠ 0 := by decide
theorem hpExp275309 : ¬ 275309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 275309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp275321 : Nat.Prime 275321 := by norm_num
theorem hc1275321 : (K28Cubic.c1 : ZMod 275321) ≠ 0 := by decide
theorem hpExp275321 : ¬ 275321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 275321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp275323 : Nat.Prime 275323 := by norm_num
theorem hc1275323 : (K28Cubic.c1 : ZMod 275323) ≠ 0 := by decide
theorem hpExp275323 : ¬ 275323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 275323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp275339 : Nat.Prime 275339 := by norm_num
theorem hc1275339 : (K28Cubic.c1 : ZMod 275339) ≠ 0 := by decide
theorem hpExp275339 : ¬ 275339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 275339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp275357 : Nat.Prime 275357 := by norm_num
theorem hc1275357 : (K28Cubic.c1 : ZMod 275357) ≠ 0 := by decide
theorem hpExp275357 : ¬ 275357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 275357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp275371 : Nat.Prime 275371 := by norm_num
theorem hc1275371 : (K28Cubic.c1 : ZMod 275371) ≠ 0 := by decide
theorem hpExp275371 : ¬ 275371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 275371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp275419 : Nat.Prime 275419 := by norm_num
theorem hc1275419 : (K28Cubic.c1 : ZMod 275419) ≠ 0 := by decide
theorem hpExp275419 : ¬ 275419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 275419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp275423 : Nat.Prime 275423 := by norm_num
theorem hc1275423 : (K28Cubic.c1 : ZMod 275423) ≠ 0 := by decide
theorem hpExp275423 : ¬ 275423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 275423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp275449 : Nat.Prime 275449 := by norm_num
theorem hc1275449 : (K28Cubic.c1 : ZMod 275449) ≠ 0 := by decide
theorem hpExp275449 : ¬ 275449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 275449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block23808

/-- Raw-root certificates 23808 through 24063; original columns are stored explicitly. -/
def cert23808 : Fin 256 → RootCert := ![
  { original := ⟨23825, by norm_num⟩, p := 271969, hp := Block23808.hp271969, r := 70793, t := 13643, hrt := by decide, hc1 := Block23808.hc1271969, hpExp := Block23808.hpExp271969, ht := by decide },
  { original := ⟨23826, by norm_num⟩, p := 271969, hp := Block23808.hp271969, r := 92790, t := 123503, hrt := by decide, hc1 := Block23808.hc1271969, hpExp := Block23808.hpExp271969, ht := by decide },
  { original := ⟨23827, by norm_num⟩, p := 271981, hp := Block23808.hp271981, r := 157979, t := 33013, hrt := by decide, hc1 := Block23808.hc1271981, hpExp := Block23808.hpExp271981, ht := by decide },
  { original := ⟨23828, by norm_num⟩, p := 272011, hp := Block23808.hp272011, r := 127125, t := 212982, hrt := by decide, hc1 := Block23808.hc1272011, hpExp := Block23808.hpExp272011, ht := by decide },
  { original := ⟨23829, by norm_num⟩, p := 272039, hp := Block23808.hp272039, r := 54928, t := 137123, hrt := by decide, hc1 := Block23808.hc1272039, hpExp := Block23808.hpExp272039, ht := by decide },
  { original := ⟨23830, by norm_num⟩, p := 272039, hp := Block23808.hp272039, r := 99726, t := 40979, hrt := by decide, hc1 := Block23808.hc1272039, hpExp := Block23808.hpExp272039, ht := by decide },
  { original := ⟨23831, by norm_num⟩, p := 272039, hp := Block23808.hp272039, r := 207052, t := 93937, hrt := by decide, hc1 := Block23808.hc1272039, hpExp := Block23808.hpExp272039, ht := by decide },
  { original := ⟨23832, by norm_num⟩, p := 272053, hp := Block23808.hp272053, r := 224350, t := 238017, hrt := by decide, hc1 := Block23808.hc1272053, hpExp := Block23808.hpExp272053, ht := by decide },
  { original := ⟨23833, by norm_num⟩, p := 272093, hp := Block23808.hp272093, r := 121591, t := 68361, hrt := by decide, hc1 := Block23808.hc1272093, hpExp := Block23808.hpExp272093, ht := by decide },
  { original := ⟨23834, by norm_num⟩, p := 272131, hp := Block23808.hp272131, r := 252429, t := 74981, hrt := by decide, hc1 := Block23808.hc1272131, hpExp := Block23808.hpExp272131, ht := by decide },
  { original := ⟨23835, by norm_num⟩, p := 272183, hp := Block23808.hp272183, r := 189657, t := 231095, hrt := by decide, hc1 := Block23808.hc1272183, hpExp := Block23808.hpExp272183, ht := by decide },
  { original := ⟨23836, by norm_num⟩, p := 272201, hp := Block23808.hp272201, r := 225306, t := 249647, hrt := by decide, hc1 := Block23808.hc1272201, hpExp := Block23808.hpExp272201, ht := by decide },
  { original := ⟨23837, by norm_num⟩, p := 272203, hp := Block23808.hp272203, r := 15171, t := 32120, hrt := by decide, hc1 := Block23808.hc1272203, hpExp := Block23808.hpExp272203, ht := by decide },
  { original := ⟨23838, by norm_num⟩, p := 272203, hp := Block23808.hp272203, r := 91349, t := 197669, hrt := by decide, hc1 := Block23808.hc1272203, hpExp := Block23808.hpExp272203, ht := by decide },
  { original := ⟨23839, by norm_num⟩, p := 272203, hp := Block23808.hp272203, r := 136026, t := 42414, hrt := by decide, hc1 := Block23808.hc1272203, hpExp := Block23808.hpExp272203, ht := by decide },
  { original := ⟨23840, by norm_num⟩, p := 272231, hp := Block23808.hp272231, r := 183484, t := 192146, hrt := by decide, hc1 := Block23808.hc1272231, hpExp := Block23808.hpExp272231, ht := by decide },
  { original := ⟨23841, by norm_num⟩, p := 272249, hp := Block23808.hp272249, r := 157318, t := 210576, hrt := by decide, hc1 := Block23808.hc1272249, hpExp := Block23808.hpExp272249, ht := by decide },
  { original := ⟨23842, by norm_num⟩, p := 272263, hp := Block23808.hp272263, r := 263063, t := 195023, hrt := by decide, hc1 := Block23808.hc1272263, hpExp := Block23808.hpExp272263, ht := by decide },
  { original := ⟨23843, by norm_num⟩, p := 272299, hp := Block23808.hp272299, r := 119771, t := 239377, hrt := by decide, hc1 := Block23808.hc1272299, hpExp := Block23808.hpExp272299, ht := by decide },
  { original := ⟨23844, by norm_num⟩, p := 272299, hp := Block23808.hp272299, r := 157003, t := 21538, hrt := by decide, hc1 := Block23808.hc1272299, hpExp := Block23808.hpExp272299, ht := by decide },
  { original := ⟨23845, by norm_num⟩, p := 272299, hp := Block23808.hp272299, r := 188021, t := 11384, hrt := by decide, hc1 := Block23808.hc1272299, hpExp := Block23808.hpExp272299, ht := by decide },
  { original := ⟨23846, by norm_num⟩, p := 272317, hp := Block23808.hp272317, r := 69317, t := 231070, hrt := by decide, hc1 := Block23808.hc1272317, hpExp := Block23808.hpExp272317, ht := by decide },
  { original := ⟨23847, by norm_num⟩, p := 272329, hp := Block23808.hp272329, r := 26002, t := 48019, hrt := by decide, hc1 := Block23808.hc1272329, hpExp := Block23808.hpExp272329, ht := by decide },
  { original := ⟨23848, by norm_num⟩, p := 272329, hp := Block23808.hp272329, r := 87505, t := 189124, hrt := by decide, hc1 := Block23808.hc1272329, hpExp := Block23808.hpExp272329, ht := by decide },
  { original := ⟨23849, by norm_num⟩, p := 272329, hp := Block23808.hp272329, r := 225586, t := 35186, hrt := by decide, hc1 := Block23808.hc1272329, hpExp := Block23808.hpExp272329, ht := by decide },
  { original := ⟨23850, by norm_num⟩, p := 272333, hp := Block23808.hp272333, r := 118411, t := 78373, hrt := by decide, hc1 := Block23808.hc1272333, hpExp := Block23808.hpExp272333, ht := by decide },
  { original := ⟨23851, by norm_num⟩, p := 272333, hp := Block23808.hp272333, r := 164993, t := 193965, hrt := by decide, hc1 := Block23808.hc1272333, hpExp := Block23808.hpExp272333, ht := by decide },
  { original := ⟨23852, by norm_num⟩, p := 272333, hp := Block23808.hp272333, r := 255731, t := 272328, hrt := by decide, hc1 := Block23808.hc1272333, hpExp := Block23808.hpExp272333, ht := by decide },
  { original := ⟨23853, by norm_num⟩, p := 272341, hp := Block23808.hp272341, r := 220768, t := 185107, hrt := by decide, hc1 := Block23808.hc1272341, hpExp := Block23808.hpExp272341, ht := by decide },
  { original := ⟨23854, by norm_num⟩, p := 272347, hp := Block23808.hp272347, r := 182794, t := 21886, hrt := by decide, hc1 := Block23808.hc1272347, hpExp := Block23808.hpExp272347, ht := by decide },
  { original := ⟨23855, by norm_num⟩, p := 272359, hp := Block23808.hp272359, r := 256599, t := 88658, hrt := by decide, hc1 := Block23808.hc1272359, hpExp := Block23808.hpExp272359, ht := by decide },
  { original := ⟨23856, by norm_num⟩, p := 272369, hp := Block23808.hp272369, r := 116166, t := 141235, hrt := by decide, hc1 := Block23808.hc1272369, hpExp := Block23808.hpExp272369, ht := by decide },
  { original := ⟨23857, by norm_num⟩, p := 272383, hp := Block23808.hp272383, r := 87337, t := 43052, hrt := by decide, hc1 := Block23808.hc1272383, hpExp := Block23808.hpExp272383, ht := by decide },
  { original := ⟨23858, by norm_num⟩, p := 272399, hp := Block23808.hp272399, r := 150867, t := 121450, hrt := by decide, hc1 := Block23808.hc1272399, hpExp := Block23808.hpExp272399, ht := by decide },
  { original := ⟨23859, by norm_num⟩, p := 272411, hp := Block23808.hp272411, r := 82325, t := 162865, hrt := by decide, hc1 := Block23808.hc1272411, hpExp := Block23808.hpExp272411, ht := by decide },
  { original := ⟨23860, by norm_num⟩, p := 272411, hp := Block23808.hp272411, r := 111261, t := 207434, hrt := by decide, hc1 := Block23808.hc1272411, hpExp := Block23808.hpExp272411, ht := by decide },
  { original := ⟨23861, by norm_num⟩, p := 272411, hp := Block23808.hp272411, r := 160281, t := 174523, hrt := by decide, hc1 := Block23808.hc1272411, hpExp := Block23808.hpExp272411, ht := by decide },
  { original := ⟨23862, by norm_num⟩, p := 272417, hp := Block23808.hp272417, r := 129153, t := 264244, hrt := by decide, hc1 := Block23808.hc1272417, hpExp := Block23808.hpExp272417, ht := by decide },
  { original := ⟨23863, by norm_num⟩, p := 272423, hp := Block23808.hp272423, r := 141294, t := 93701, hrt := by decide, hc1 := Block23808.hc1272423, hpExp := Block23808.hpExp272423, ht := by decide },
  { original := ⟨23864, by norm_num⟩, p := 272453, hp := Block23808.hp272453, r := 96589, t := 20277, hrt := by decide, hc1 := Block23808.hc1272453, hpExp := Block23808.hpExp272453, ht := by decide },
  { original := ⟨23865, by norm_num⟩, p := 272477, hp := Block23808.hp272477, r := 32024, t := 195261, hrt := by decide, hc1 := Block23808.hc1272477, hpExp := Block23808.hpExp272477, ht := by decide },
  { original := ⟨23866, by norm_num⟩, p := 272533, hp := Block23808.hp272533, r := 215626, t := 113232, hrt := by decide, hc1 := Block23808.hc1272533, hpExp := Block23808.hpExp272533, ht := by decide },
  { original := ⟨23867, by norm_num⟩, p := 272539, hp := Block23808.hp272539, r := 50310, t := 4969, hrt := by decide, hc1 := Block23808.hc1272539, hpExp := Block23808.hpExp272539, ht := by decide },
  { original := ⟨23868, by norm_num⟩, p := 272539, hp := Block23808.hp272539, r := 223645, t := 152388, hrt := by decide, hc1 := Block23808.hc1272539, hpExp := Block23808.hpExp272539, ht := by decide },
  { original := ⟨23869, by norm_num⟩, p := 272539, hp := Block23808.hp272539, r := 269721, t := 115182, hrt := by decide, hc1 := Block23808.hc1272539, hpExp := Block23808.hpExp272539, ht := by decide },
  { original := ⟨23870, by norm_num⟩, p := 272549, hp := Block23808.hp272549, r := 25562, t := 120320, hrt := by decide, hc1 := Block23808.hc1272549, hpExp := Block23808.hpExp272549, ht := by decide },
  { original := ⟨23871, by norm_num⟩, p := 272549, hp := Block23808.hp272549, r := 177855, t := 31995, hrt := by decide, hc1 := Block23808.hc1272549, hpExp := Block23808.hpExp272549, ht := by decide },
  { original := ⟨23872, by norm_num⟩, p := 272549, hp := Block23808.hp272549, r := 194109, t := 120234, hrt := by decide, hc1 := Block23808.hc1272549, hpExp := Block23808.hpExp272549, ht := by decide },
  { original := ⟨23873, by norm_num⟩, p := 272563, hp := Block23808.hp272563, r := 79713, t := 85607, hrt := by decide, hc1 := Block23808.hc1272563, hpExp := Block23808.hpExp272563, ht := by decide },
  { original := ⟨23874, by norm_num⟩, p := 272563, hp := Block23808.hp272563, r := 224426, t := 30269, hrt := by decide, hc1 := Block23808.hc1272563, hpExp := Block23808.hpExp272563, ht := by decide },
  { original := ⟨23875, by norm_num⟩, p := 272563, hp := Block23808.hp272563, r := 261004, t := 156687, hrt := by decide, hc1 := Block23808.hc1272563, hpExp := Block23808.hpExp272563, ht := by decide },
  { original := ⟨23876, by norm_num⟩, p := 272567, hp := Block23808.hp272567, r := 8386, t := 200228, hrt := by decide, hc1 := Block23808.hc1272567, hpExp := Block23808.hpExp272567, ht := by decide },
  { original := ⟨23877, by norm_num⟩, p := 272581, hp := Block23808.hp272581, r := 28165, t := 26868, hrt := by decide, hc1 := Block23808.hc1272581, hpExp := Block23808.hpExp272581, ht := by decide },
  { original := ⟨23878, by norm_num⟩, p := 272603, hp := Block23808.hp272603, r := 134336, t := 30883, hrt := by decide, hc1 := Block23808.hc1272603, hpExp := Block23808.hpExp272603, ht := by decide },
  { original := ⟨23879, by norm_num⟩, p := 272603, hp := Block23808.hp272603, r := 168468, t := 247964, hrt := by decide, hc1 := Block23808.hc1272603, hpExp := Block23808.hpExp272603, ht := by decide },
  { original := ⟨23880, by norm_num⟩, p := 272603, hp := Block23808.hp272603, r := 240499, t := 266359, hrt := by decide, hc1 := Block23808.hc1272603, hpExp := Block23808.hpExp272603, ht := by decide },
  { original := ⟨23881, by norm_num⟩, p := 272683, hp := Block23808.hp272683, r := 63471, t := 82369, hrt := by decide, hc1 := Block23808.hc1272683, hpExp := Block23808.hpExp272683, ht := by decide },
  { original := ⟨23882, by norm_num⟩, p := 272693, hp := Block23808.hp272693, r := 77812, t := 148607, hrt := by decide, hc1 := Block23808.hc1272693, hpExp := Block23808.hpExp272693, ht := by decide },
  { original := ⟨23883, by norm_num⟩, p := 272759, hp := Block23808.hp272759, r := 66470, t := 40169, hrt := by decide, hc1 := Block23808.hc1272759, hpExp := Block23808.hpExp272759, ht := by decide },
  { original := ⟨23884, by norm_num⟩, p := 272759, hp := Block23808.hp272759, r := 165167, t := 11988, hrt := by decide, hc1 := Block23808.hc1272759, hpExp := Block23808.hpExp272759, ht := by decide },
  { original := ⟨23885, by norm_num⟩, p := 272759, hp := Block23808.hp272759, r := 213345, t := 220602, hrt := by decide, hc1 := Block23808.hc1272759, hpExp := Block23808.hpExp272759, ht := by decide },
  { original := ⟨23886, by norm_num⟩, p := 272761, hp := Block23808.hp272761, r := 103381, t := 179145, hrt := by decide, hc1 := Block23808.hc1272761, hpExp := Block23808.hpExp272761, ht := by decide },
  { original := ⟨23887, by norm_num⟩, p := 272771, hp := Block23808.hp272771, r := 51809, t := 114912, hrt := by decide, hc1 := Block23808.hc1272771, hpExp := Block23808.hpExp272771, ht := by decide },
  { original := ⟨23888, by norm_num⟩, p := 272771, hp := Block23808.hp272771, r := 74054, t := 259550, hrt := by decide, hc1 := Block23808.hc1272771, hpExp := Block23808.hpExp272771, ht := by decide },
  { original := ⟨23889, by norm_num⟩, p := 272771, hp := Block23808.hp272771, r := 165284, t := 171080, hrt := by decide, hc1 := Block23808.hc1272771, hpExp := Block23808.hpExp272771, ht := by decide },
  { original := ⟨23890, by norm_num⟩, p := 272777, hp := Block23808.hp272777, r := 198291, t := 86468, hrt := by decide, hc1 := Block23808.hc1272777, hpExp := Block23808.hpExp272777, ht := by decide },
  { original := ⟨23891, by norm_num⟩, p := 272863, hp := Block23808.hp272863, r := 38212, t := 22113, hrt := by decide, hc1 := Block23808.hc1272863, hpExp := Block23808.hpExp272863, ht := by decide },
  { original := ⟨23892, by norm_num⟩, p := 272863, hp := Block23808.hp272863, r := 125884, t := 168892, hrt := by decide, hc1 := Block23808.hc1272863, hpExp := Block23808.hpExp272863, ht := by decide },
  { original := ⟨23893, by norm_num⟩, p := 272863, hp := Block23808.hp272863, r := 219540, t := 81858, hrt := by decide, hc1 := Block23808.hc1272863, hpExp := Block23808.hpExp272863, ht := by decide },
  { original := ⟨23894, by norm_num⟩, p := 272879, hp := Block23808.hp272879, r := 126938, t := 91476, hrt := by decide, hc1 := Block23808.hc1272879, hpExp := Block23808.hpExp272879, ht := by decide },
  { original := ⟨23895, by norm_num⟩, p := 272887, hp := Block23808.hp272887, r := 135377, t := 67537, hrt := by decide, hc1 := Block23808.hc1272887, hpExp := Block23808.hpExp272887, ht := by decide },
  { original := ⟨23896, by norm_num⟩, p := 272903, hp := Block23808.hp272903, r := 126295, t := 24038, hrt := by decide, hc1 := Block23808.hc1272903, hpExp := Block23808.hpExp272903, ht := by decide },
  { original := ⟨23897, by norm_num⟩, p := 272917, hp := Block23808.hp272917, r := 71543, t := 17147, hrt := by decide, hc1 := Block23808.hc1272917, hpExp := Block23808.hpExp272917, ht := by decide },
  { original := ⟨23898, by norm_num⟩, p := 272917, hp := Block23808.hp272917, r := 138385, t := 63396, hrt := by decide, hc1 := Block23808.hc1272917, hpExp := Block23808.hpExp272917, ht := by decide },
  { original := ⟨23899, by norm_num⟩, p := 272917, hp := Block23808.hp272917, r := 216998, t := 192374, hrt := by decide, hc1 := Block23808.hc1272917, hpExp := Block23808.hpExp272917, ht := by decide },
  { original := ⟨23900, by norm_num⟩, p := 272927, hp := Block23808.hp272927, r := 254824, t := 43396, hrt := by decide, hc1 := Block23808.hc1272927, hpExp := Block23808.hpExp272927, ht := by decide },
  { original := ⟨23901, by norm_num⟩, p := 272933, hp := Block23808.hp272933, r := 27099, t := 20016, hrt := by decide, hc1 := Block23808.hc1272933, hpExp := Block23808.hpExp272933, ht := by decide },
  { original := ⟨23902, by norm_num⟩, p := 272959, hp := Block23808.hp272959, r := 265317, t := 91064, hrt := by decide, hc1 := Block23808.hc1272959, hpExp := Block23808.hpExp272959, ht := by decide },
  { original := ⟨23903, by norm_num⟩, p := 272971, hp := Block23808.hp272971, r := 3055, t := 224634, hrt := by decide, hc1 := Block23808.hc1272971, hpExp := Block23808.hpExp272971, ht := by decide },
  { original := ⟨23904, by norm_num⟩, p := 272981, hp := Block23808.hp272981, r := 15796, t := 157701, hrt := by decide, hc1 := Block23808.hc1272981, hpExp := Block23808.hpExp272981, ht := by decide },
  { original := ⟨23905, by norm_num⟩, p := 272983, hp := Block23808.hp272983, r := 170527, t := 76870, hrt := by decide, hc1 := Block23808.hc1272983, hpExp := Block23808.hpExp272983, ht := by decide },
  { original := ⟨23906, by norm_num⟩, p := 272999, hp := Block23808.hp272999, r := 61914, t := 142828, hrt := by decide, hc1 := Block23808.hc1272999, hpExp := Block23808.hpExp272999, ht := by decide },
  { original := ⟨23907, by norm_num⟩, p := 273043, hp := Block23808.hp273043, r := 88855, t := 185932, hrt := by decide, hc1 := Block23808.hc1273043, hpExp := Block23808.hpExp273043, ht := by decide },
  { original := ⟨23908, by norm_num⟩, p := 273059, hp := Block23808.hp273059, r := 64768, t := 42005, hrt := by decide, hc1 := Block23808.hc1273059, hpExp := Block23808.hpExp273059, ht := by decide },
  { original := ⟨23909, by norm_num⟩, p := 273059, hp := Block23808.hp273059, r := 149457, t := 5103, hrt := by decide, hc1 := Block23808.hc1273059, hpExp := Block23808.hpExp273059, ht := by decide },
  { original := ⟨23910, by norm_num⟩, p := 273059, hp := Block23808.hp273059, r := 267600, t := 225951, hrt := by decide, hc1 := Block23808.hc1273059, hpExp := Block23808.hpExp273059, ht := by decide },
  { original := ⟨23911, by norm_num⟩, p := 273061, hp := Block23808.hp273061, r := 226592, t := 146121, hrt := by decide, hc1 := Block23808.hc1273061, hpExp := Block23808.hpExp273061, ht := by decide },
  { original := ⟨23912, by norm_num⟩, p := 273067, hp := Block23808.hp273067, r := 109052, t := 193777, hrt := by decide, hc1 := Block23808.hc1273067, hpExp := Block23808.hpExp273067, ht := by decide },
  { original := ⟨23913, by norm_num⟩, p := 273073, hp := Block23808.hp273073, r := 260446, t := 1282, hrt := by decide, hc1 := Block23808.hc1273073, hpExp := Block23808.hpExp273073, ht := by decide },
  { original := ⟨23914, by norm_num⟩, p := 273083, hp := Block23808.hp273083, r := 189227, t := 10074, hrt := by decide, hc1 := Block23808.hc1273083, hpExp := Block23808.hpExp273083, ht := by decide },
  { original := ⟨23915, by norm_num⟩, p := 273113, hp := Block23808.hp273113, r := 138330, t := 270978, hrt := by decide, hc1 := Block23808.hc1273113, hpExp := Block23808.hpExp273113, ht := by decide },
  { original := ⟨23916, by norm_num⟩, p := 273157, hp := Block23808.hp273157, r := 248753, t := 112083, hrt := by decide, hc1 := Block23808.hc1273157, hpExp := Block23808.hpExp273157, ht := by decide },
  { original := ⟨23917, by norm_num⟩, p := 273233, hp := Block23808.hp273233, r := 126278, t := 142843, hrt := by decide, hc1 := Block23808.hc1273233, hpExp := Block23808.hpExp273233, ht := by decide },
  { original := ⟨23918, by norm_num⟩, p := 273253, hp := Block23808.hp273253, r := 163479, t := 218528, hrt := by decide, hc1 := Block23808.hc1273253, hpExp := Block23808.hpExp273253, ht := by decide },
  { original := ⟨23919, by norm_num⟩, p := 273271, hp := Block23808.hp273271, r := 120584, t := 33883, hrt := by decide, hc1 := Block23808.hc1273271, hpExp := Block23808.hpExp273271, ht := by decide },
  { original := ⟨23920, by norm_num⟩, p := 273271, hp := Block23808.hp273271, r := 186560, t := 225265, hrt := by decide, hc1 := Block23808.hc1273271, hpExp := Block23808.hpExp273271, ht := by decide },
  { original := ⟨23921, by norm_num⟩, p := 273271, hp := Block23808.hp273271, r := 225481, t := 14123, hrt := by decide, hc1 := Block23808.hc1273271, hpExp := Block23808.hpExp273271, ht := by decide },
  { original := ⟨23922, by norm_num⟩, p := 273281, hp := Block23808.hp273281, r := 154906, t := 40861, hrt := by decide, hc1 := Block23808.hc1273281, hpExp := Block23808.hpExp273281, ht := by decide },
  { original := ⟨23923, by norm_num⟩, p := 273283, hp := Block23808.hp273283, r := 228736, t := 112480, hrt := by decide, hc1 := Block23808.hc1273283, hpExp := Block23808.hpExp273283, ht := by decide },
  { original := ⟨23924, by norm_num⟩, p := 273289, hp := Block23808.hp273289, r := 85049, t := 69706, hrt := by decide, hc1 := Block23808.hc1273289, hpExp := Block23808.hpExp273289, ht := by decide },
  { original := ⟨23925, by norm_num⟩, p := 273311, hp := Block23808.hp273311, r := 44397, t := 135883, hrt := by decide, hc1 := Block23808.hc1273311, hpExp := Block23808.hpExp273311, ht := by decide },
  { original := ⟨23926, by norm_num⟩, p := 273313, hp := Block23808.hp273313, r := 57803, t := 96362, hrt := by decide, hc1 := Block23808.hc1273313, hpExp := Block23808.hpExp273313, ht := by decide },
  { original := ⟨23927, by norm_num⟩, p := 273323, hp := Block23808.hp273323, r := 258232, t := 63456, hrt := by decide, hc1 := Block23808.hc1273323, hpExp := Block23808.hpExp273323, ht := by decide },
  { original := ⟨23928, by norm_num⟩, p := 273349, hp := Block23808.hp273349, r := 268904, t := 73708, hrt := by decide, hc1 := Block23808.hc1273349, hpExp := Block23808.hpExp273349, ht := by decide },
  { original := ⟨23929, by norm_num⟩, p := 273367, hp := Block23808.hp273367, r := 73056, t := 101144, hrt := by decide, hc1 := Block23808.hc1273367, hpExp := Block23808.hpExp273367, ht := by decide },
  { original := ⟨23930, by norm_num⟩, p := 273433, hp := Block23808.hp273433, r := 150934, t := 124197, hrt := by decide, hc1 := Block23808.hc1273433, hpExp := Block23808.hpExp273433, ht := by decide },
  { original := ⟨23931, by norm_num⟩, p := 273457, hp := Block23808.hp273457, r := 267787, t := 147569, hrt := by decide, hc1 := Block23808.hc1273457, hpExp := Block23808.hpExp273457, ht := by decide },
  { original := ⟨23932, by norm_num⟩, p := 273503, hp := Block23808.hp273503, r := 7880, t := 200717, hrt := by decide, hc1 := Block23808.hc1273503, hpExp := Block23808.hpExp273503, ht := by decide },
  { original := ⟨23933, by norm_num⟩, p := 273503, hp := Block23808.hp273503, r := 211260, t := 46803, hrt := by decide, hc1 := Block23808.hc1273503, hpExp := Block23808.hpExp273503, ht := by decide },
  { original := ⟨23934, by norm_num⟩, p := 273503, hp := Block23808.hp273503, r := 241650, t := 25983, hrt := by decide, hc1 := Block23808.hc1273503, hpExp := Block23808.hpExp273503, ht := by decide },
  { original := ⟨23935, by norm_num⟩, p := 273517, hp := Block23808.hp273517, r := 158060, t := 218212, hrt := by decide, hc1 := Block23808.hc1273517, hpExp := Block23808.hpExp273517, ht := by decide },
  { original := ⟨23936, by norm_num⟩, p := 273601, hp := Block23808.hp273601, r := 247694, t := 246086, hrt := by decide, hc1 := Block23808.hc1273601, hpExp := Block23808.hpExp273601, ht := by decide },
  { original := ⟨23937, by norm_num⟩, p := 273613, hp := Block23808.hp273613, r := 25132, t := 181221, hrt := by decide, hc1 := Block23808.hc1273613, hpExp := Block23808.hpExp273613, ht := by decide },
  { original := ⟨23938, by norm_num⟩, p := 273617, hp := Block23808.hp273617, r := 114094, t := 168055, hrt := by decide, hc1 := Block23808.hc1273617, hpExp := Block23808.hpExp273617, ht := by decide },
  { original := ⟨23939, by norm_num⟩, p := 273643, hp := Block23808.hp273643, r := 145365, t := 5131, hrt := by decide, hc1 := Block23808.hc1273643, hpExp := Block23808.hpExp273643, ht := by decide },
  { original := ⟨23940, by norm_num⟩, p := 273653, hp := Block23808.hp273653, r := 124309, t := 163461, hrt := by decide, hc1 := Block23808.hc1273653, hpExp := Block23808.hpExp273653, ht := by decide },
  { original := ⟨23941, by norm_num⟩, p := 273697, hp := Block23808.hp273697, r := 84157, t := 55307, hrt := by decide, hc1 := Block23808.hc1273697, hpExp := Block23808.hpExp273697, ht := by decide },
  { original := ⟨23942, by norm_num⟩, p := 273719, hp := Block23808.hp273719, r := 225068, t := 8013, hrt := by decide, hc1 := Block23808.hc1273719, hpExp := Block23808.hpExp273719, ht := by decide },
  { original := ⟨23943, by norm_num⟩, p := 273739, hp := Block23808.hp273739, r := 10427, t := 24680, hrt := by decide, hc1 := Block23808.hc1273739, hpExp := Block23808.hpExp273739, ht := by decide },
  { original := ⟨23944, by norm_num⟩, p := 273787, hp := Block23808.hp273787, r := 252421, t := 132764, hrt := by decide, hc1 := Block23808.hc1273787, hpExp := Block23808.hpExp273787, ht := by decide },
  { original := ⟨23945, by norm_num⟩, p := 273797, hp := Block23808.hp273797, r := 146462, t := 81764, hrt := by decide, hc1 := Block23808.hc1273797, hpExp := Block23808.hpExp273797, ht := by decide },
  { original := ⟨23946, by norm_num⟩, p := 273803, hp := Block23808.hp273803, r := 150834, t := 253224, hrt := by decide, hc1 := Block23808.hc1273803, hpExp := Block23808.hpExp273803, ht := by decide },
  { original := ⟨23947, by norm_num⟩, p := 273827, hp := Block23808.hp273827, r := 7719, t := 5981, hrt := by decide, hc1 := Block23808.hc1273827, hpExp := Block23808.hpExp273827, ht := by decide },
  { original := ⟨23948, by norm_num⟩, p := 273857, hp := Block23808.hp273857, r := 187551, t := 173397, hrt := by decide, hc1 := Block23808.hc1273857, hpExp := Block23808.hpExp273857, ht := by decide },
  { original := ⟨23949, by norm_num⟩, p := 273881, hp := Block23808.hp273881, r := 157272, t := 32385, hrt := by decide, hc1 := Block23808.hc1273881, hpExp := Block23808.hpExp273881, ht := by decide },
  { original := ⟨23950, by norm_num⟩, p := 273919, hp := Block23808.hp273919, r := 23845, t := 32661, hrt := by decide, hc1 := Block23808.hc1273919, hpExp := Block23808.hpExp273919, ht := by decide },
  { original := ⟨23951, by norm_num⟩, p := 273929, hp := Block23808.hp273929, r := 68027, t := 145844, hrt := by decide, hc1 := Block23808.hc1273929, hpExp := Block23808.hpExp273929, ht := by decide },
  { original := ⟨23952, by norm_num⟩, p := 273929, hp := Block23808.hp273929, r := 232198, t := 7137, hrt := by decide, hc1 := Block23808.hc1273929, hpExp := Block23808.hpExp273929, ht := by decide },
  { original := ⟨23953, by norm_num⟩, p := 273929, hp := Block23808.hp273929, r := 245929, t := 120948, hrt := by decide, hc1 := Block23808.hc1273929, hpExp := Block23808.hpExp273929, ht := by decide },
  { original := ⟨23954, by norm_num⟩, p := 273941, hp := Block23808.hp273941, r := 269725, t := 207508, hrt := by decide, hc1 := Block23808.hc1273941, hpExp := Block23808.hpExp273941, ht := by decide },
  { original := ⟨23955, by norm_num⟩, p := 273943, hp := Block23808.hp273943, r := 109716, t := 64561, hrt := by decide, hc1 := Block23808.hc1273943, hpExp := Block23808.hpExp273943, ht := by decide },
  { original := ⟨23956, by norm_num⟩, p := 273943, hp := Block23808.hp273943, r := 149068, t := 246821, hrt := by decide, hc1 := Block23808.hc1273943, hpExp := Block23808.hpExp273943, ht := by decide },
  { original := ⟨23957, by norm_num⟩, p := 273943, hp := Block23808.hp273943, r := 261053, t := 236504, hrt := by decide, hc1 := Block23808.hc1273943, hpExp := Block23808.hpExp273943, ht := by decide },
  { original := ⟨23958, by norm_num⟩, p := 273967, hp := Block23808.hp273967, r := 97778, t := 22811, hrt := by decide, hc1 := Block23808.hc1273967, hpExp := Block23808.hpExp273967, ht := by decide },
  { original := ⟨23959, by norm_num⟩, p := 273971, hp := Block23808.hp273971, r := 4471, t := 112713, hrt := by decide, hc1 := Block23808.hc1273971, hpExp := Block23808.hpExp273971, ht := by decide },
  { original := ⟨23960, by norm_num⟩, p := 273971, hp := Block23808.hp273971, r := 104208, t := 157553, hrt := by decide, hc1 := Block23808.hc1273971, hpExp := Block23808.hpExp273971, ht := by decide },
  { original := ⟨23961, by norm_num⟩, p := 273971, hp := Block23808.hp273971, r := 222551, t := 3705, hrt := by decide, hc1 := Block23808.hc1273971, hpExp := Block23808.hpExp273971, ht := by decide },
  { original := ⟨23962, by norm_num⟩, p := 273979, hp := Block23808.hp273979, r := 48612, t := 166969, hrt := by decide, hc1 := Block23808.hc1273979, hpExp := Block23808.hpExp273979, ht := by decide },
  { original := ⟨23963, by norm_num⟩, p := 273997, hp := Block23808.hp273997, r := 43733, t := 38820, hrt := by decide, hc1 := Block23808.hc1273997, hpExp := Block23808.hpExp273997, ht := by decide },
  { original := ⟨23964, by norm_num⟩, p := 273997, hp := Block23808.hp273997, r := 128554, t := 10610, hrt := by decide, hc1 := Block23808.hc1273997, hpExp := Block23808.hpExp273997, ht := by decide },
  { original := ⟨23965, by norm_num⟩, p := 273997, hp := Block23808.hp273997, r := 215838, t := 224567, hrt := by decide, hc1 := Block23808.hc1273997, hpExp := Block23808.hpExp273997, ht := by decide },
  { original := ⟨23966, by norm_num⟩, p := 274061, hp := Block23808.hp274061, r := 73111, t := 239915, hrt := by decide, hc1 := Block23808.hc1274061, hpExp := Block23808.hpExp274061, ht := by decide },
  { original := ⟨23967, by norm_num⟩, p := 274061, hp := Block23808.hp274061, r := 81334, t := 228552, hrt := by decide, hc1 := Block23808.hc1274061, hpExp := Block23808.hpExp274061, ht := by decide },
  { original := ⟨23968, by norm_num⟩, p := 274061, hp := Block23808.hp274061, r := 166438, t := 79655, hrt := by decide, hc1 := Block23808.hc1274061, hpExp := Block23808.hpExp274061, ht := by decide },
  { original := ⟨23969, by norm_num⟩, p := 274081, hp := Block23808.hp274081, r := 94095, t := 264630, hrt := by decide, hc1 := Block23808.hc1274081, hpExp := Block23808.hpExp274081, ht := by decide },
  { original := ⟨23970, by norm_num⟩, p := 274081, hp := Block23808.hp274081, r := 97976, t := 134408, hrt := by decide, hc1 := Block23808.hc1274081, hpExp := Block23808.hpExp274081, ht := by decide },
  { original := ⟨23971, by norm_num⟩, p := 274081, hp := Block23808.hp274081, r := 162527, t := 149124, hrt := by decide, hc1 := Block23808.hc1274081, hpExp := Block23808.hpExp274081, ht := by decide },
  { original := ⟨23972, by norm_num⟩, p := 274093, hp := Block23808.hp274093, r := 208189, t := 36004, hrt := by decide, hc1 := Block23808.hc1274093, hpExp := Block23808.hpExp274093, ht := by decide },
  { original := ⟨23973, by norm_num⟩, p := 274121, hp := Block23808.hp274121, r := 46697, t := 80851, hrt := by decide, hc1 := Block23808.hc1274121, hpExp := Block23808.hpExp274121, ht := by decide },
  { original := ⟨23974, by norm_num⟩, p := 274123, hp := Block23808.hp274123, r := 225668, t := 217107, hrt := by decide, hc1 := Block23808.hc1274123, hpExp := Block23808.hpExp274123, ht := by decide },
  { original := ⟨23975, by norm_num⟩, p := 274139, hp := Block23808.hp274139, r := 178514, t := 43915, hrt := by decide, hc1 := Block23808.hc1274139, hpExp := Block23808.hpExp274139, ht := by decide },
  { original := ⟨23976, by norm_num⟩, p := 274139, hp := Block23808.hp274139, r := 260454, t := 85932, hrt := by decide, hc1 := Block23808.hc1274139, hpExp := Block23808.hpExp274139, ht := by decide },
  { original := ⟨23977, by norm_num⟩, p := 274139, hp := Block23808.hp274139, r := 261914, t := 144292, hrt := by decide, hc1 := Block23808.hc1274139, hpExp := Block23808.hpExp274139, ht := by decide },
  { original := ⟨23978, by norm_num⟩, p := 274147, hp := Block23808.hp274147, r := 3019, t := 167294, hrt := by decide, hc1 := Block23808.hc1274147, hpExp := Block23808.hpExp274147, ht := by decide },
  { original := ⟨23979, by norm_num⟩, p := 274163, hp := Block23808.hp274163, r := 170863, t := 59928, hrt := by decide, hc1 := Block23808.hc1274163, hpExp := Block23808.hpExp274163, ht := by decide },
  { original := ⟨23980, by norm_num⟩, p := 274199, hp := Block23808.hp274199, r := 25459, t := 228085, hrt := by decide, hc1 := Block23808.hc1274199, hpExp := Block23808.hpExp274199, ht := by decide },
  { original := ⟨23981, by norm_num⟩, p := 274237, hp := Block23808.hp274237, r := 244060, t := 147004, hrt := by decide, hc1 := Block23808.hc1274237, hpExp := Block23808.hpExp274237, ht := by decide },
  { original := ⟨23982, by norm_num⟩, p := 274243, hp := Block23808.hp274243, r := 60739, t := 270471, hrt := by decide, hc1 := Block23808.hc1274243, hpExp := Block23808.hpExp274243, ht := by decide },
  { original := ⟨23983, by norm_num⟩, p := 274271, hp := Block23808.hp274271, r := 270527, t := 58508, hrt := by decide, hc1 := Block23808.hc1274271, hpExp := Block23808.hpExp274271, ht := by decide },
  { original := ⟨23984, by norm_num⟩, p := 274277, hp := Block23808.hp274277, r := 44130, t := 190164, hrt := by decide, hc1 := Block23808.hc1274277, hpExp := Block23808.hpExp274277, ht := by decide },
  { original := ⟨23985, by norm_num⟩, p := 274277, hp := Block23808.hp274277, r := 115629, t := 202745, hrt := by decide, hc1 := Block23808.hc1274277, hpExp := Block23808.hpExp274277, ht := by decide },
  { original := ⟨23986, by norm_num⟩, p := 274277, hp := Block23808.hp274277, r := 261976, t := 155645, hrt := by decide, hc1 := Block23808.hc1274277, hpExp := Block23808.hpExp274277, ht := by decide },
  { original := ⟨23987, by norm_num⟩, p := 274283, hp := Block23808.hp274283, r := 116581, t := 175484, hrt := by decide, hc1 := Block23808.hc1274283, hpExp := Block23808.hpExp274283, ht := by decide },
  { original := ⟨23988, by norm_num⟩, p := 274301, hp := Block23808.hp274301, r := 191290, t := 25912, hrt := by decide, hc1 := Block23808.hc1274301, hpExp := Block23808.hpExp274301, ht := by decide },
  { original := ⟨23989, by norm_num⟩, p := 274333, hp := Block23808.hp274333, r := 11969, t := 40271, hrt := by decide, hc1 := Block23808.hc1274333, hpExp := Block23808.hpExp274333, ht := by decide },
  { original := ⟨23990, by norm_num⟩, p := 274349, hp := Block23808.hp274349, r := 180767, t := 181749, hrt := by decide, hc1 := Block23808.hc1274349, hpExp := Block23808.hpExp274349, ht := by decide },
  { original := ⟨23991, by norm_num⟩, p := 274357, hp := Block23808.hp274357, r := 30085, t := 194711, hrt := by decide, hc1 := Block23808.hc1274357, hpExp := Block23808.hpExp274357, ht := by decide },
  { original := ⟨23992, by norm_num⟩, p := 274361, hp := Block23808.hp274361, r := 264122, t := 2046, hrt := by decide, hc1 := Block23808.hc1274361, hpExp := Block23808.hpExp274361, ht := by decide },
  { original := ⟨23993, by norm_num⟩, p := 274403, hp := Block23808.hp274403, r := 116932, t := 213593, hrt := by decide, hc1 := Block23808.hc1274403, hpExp := Block23808.hpExp274403, ht := by decide },
  { original := ⟨23994, by norm_num⟩, p := 274423, hp := Block23808.hp274423, r := 171631, t := 8197, hrt := by decide, hc1 := Block23808.hc1274423, hpExp := Block23808.hpExp274423, ht := by decide },
  { original := ⟨23995, by norm_num⟩, p := 274441, hp := Block23808.hp274441, r := 135856, t := 232909, hrt := by decide, hc1 := Block23808.hc1274441, hpExp := Block23808.hpExp274441, ht := by decide },
  { original := ⟨23996, by norm_num⟩, p := 274451, hp := Block23808.hp274451, r := 63331, t := 64617, hrt := by decide, hc1 := Block23808.hc1274451, hpExp := Block23808.hpExp274451, ht := by decide },
  { original := ⟨23997, by norm_num⟩, p := 274451, hp := Block23808.hp274451, r := 93475, t := 54597, hrt := by decide, hc1 := Block23808.hc1274451, hpExp := Block23808.hpExp274451, ht := by decide },
  { original := ⟨23998, by norm_num⟩, p := 274451, hp := Block23808.hp274451, r := 244295, t := 155237, hrt := by decide, hc1 := Block23808.hc1274451, hpExp := Block23808.hpExp274451, ht := by decide },
  { original := ⟨23999, by norm_num⟩, p := 274471, hp := Block23808.hp274471, r := 12258, t := 237940, hrt := by decide, hc1 := Block23808.hc1274471, hpExp := Block23808.hpExp274471, ht := by decide },
  { original := ⟨24000, by norm_num⟩, p := 274489, hp := Block23808.hp274489, r := 88167, t := 55176, hrt := by decide, hc1 := Block23808.hc1274489, hpExp := Block23808.hpExp274489, ht := by decide },
  { original := ⟨24001, by norm_num⟩, p := 274517, hp := Block23808.hp274517, r := 85460, t := 39278, hrt := by decide, hc1 := Block23808.hc1274517, hpExp := Block23808.hpExp274517, ht := by decide },
  { original := ⟨24002, by norm_num⟩, p := 274529, hp := Block23808.hp274529, r := 168296, t := 12567, hrt := by decide, hc1 := Block23808.hc1274529, hpExp := Block23808.hpExp274529, ht := by decide },
  { original := ⟨24003, by norm_num⟩, p := 274529, hp := Block23808.hp274529, r := 177054, t := 265799, hrt := by decide, hc1 := Block23808.hc1274529, hpExp := Block23808.hpExp274529, ht := by decide },
  { original := ⟨24004, by norm_num⟩, p := 274529, hp := Block23808.hp274529, r := 256252, t := 270692, hrt := by decide, hc1 := Block23808.hc1274529, hpExp := Block23808.hpExp274529, ht := by decide },
  { original := ⟨24005, by norm_num⟩, p := 274579, hp := Block23808.hp274579, r := 226699, t := 232119, hrt := by decide, hc1 := Block23808.hc1274579, hpExp := Block23808.hpExp274579, ht := by decide },
  { original := ⟨24006, by norm_num⟩, p := 274583, hp := Block23808.hp274583, r := 183090, t := 107975, hrt := by decide, hc1 := Block23808.hc1274583, hpExp := Block23808.hpExp274583, ht := by decide },
  { original := ⟨24007, by norm_num⟩, p := 274591, hp := Block23808.hp274591, r := 104376, t := 165988, hrt := by decide, hc1 := Block23808.hc1274591, hpExp := Block23808.hpExp274591, ht := by decide },
  { original := ⟨24008, by norm_num⟩, p := 274609, hp := Block23808.hp274609, r := 236699, t := 55761, hrt := by decide, hc1 := Block23808.hc1274609, hpExp := Block23808.hpExp274609, ht := by decide },
  { original := ⟨24009, by norm_num⟩, p := 274627, hp := Block23808.hp274627, r := 72872, t := 244575, hrt := by decide, hc1 := Block23808.hc1274627, hpExp := Block23808.hpExp274627, ht := by decide },
  { original := ⟨24010, by norm_num⟩, p := 274667, hp := Block23808.hp274667, r := 37244, t := 237672, hrt := by decide, hc1 := Block23808.hc1274667, hpExp := Block23808.hpExp274667, ht := by decide },
  { original := ⟨24011, by norm_num⟩, p := 274667, hp := Block23808.hp274667, r := 224120, t := 144792, hrt := by decide, hc1 := Block23808.hc1274667, hpExp := Block23808.hpExp274667, ht := by decide },
  { original := ⟨24012, by norm_num⟩, p := 274667, hp := Block23808.hp274667, r := 232290, t := 166870, hrt := by decide, hc1 := Block23808.hc1274667, hpExp := Block23808.hpExp274667, ht := by decide },
  { original := ⟨24013, by norm_num⟩, p := 274697, hp := Block23808.hp274697, r := 184440, t := 234891, hrt := by decide, hc1 := Block23808.hc1274697, hpExp := Block23808.hpExp274697, ht := by decide },
  { original := ⟨24014, by norm_num⟩, p := 274709, hp := Block23808.hp274709, r := 127141, t := 129956, hrt := by decide, hc1 := Block23808.hc1274709, hpExp := Block23808.hpExp274709, ht := by decide },
  { original := ⟨24015, by norm_num⟩, p := 274711, hp := Block23808.hp274711, r := 176907, t := 19915, hrt := by decide, hc1 := Block23808.hc1274711, hpExp := Block23808.hpExp274711, ht := by decide },
  { original := ⟨24016, by norm_num⟩, p := 274723, hp := Block23808.hp274723, r := 259709, t := 220496, hrt := by decide, hc1 := Block23808.hc1274723, hpExp := Block23808.hpExp274723, ht := by decide },
  { original := ⟨24017, by norm_num⟩, p := 274739, hp := Block23808.hp274739, r := 39684, t := 150921, hrt := by decide, hc1 := Block23808.hc1274739, hpExp := Block23808.hpExp274739, ht := by decide },
  { original := ⟨24018, by norm_num⟩, p := 274739, hp := Block23808.hp274739, r := 54021, t := 12263, hrt := by decide, hc1 := Block23808.hc1274739, hpExp := Block23808.hpExp274739, ht := by decide },
  { original := ⟨24019, by norm_num⟩, p := 274739, hp := Block23808.hp274739, r := 238468, t := 111555, hrt := by decide, hc1 := Block23808.hc1274739, hpExp := Block23808.hpExp274739, ht := by decide },
  { original := ⟨24020, by norm_num⟩, p := 274777, hp := Block23808.hp274777, r := 197810, t := 140052, hrt := by decide, hc1 := Block23808.hc1274777, hpExp := Block23808.hpExp274777, ht := by decide },
  { original := ⟨24021, by norm_num⟩, p := 274783, hp := Block23808.hp274783, r := 64165, t := 272219, hrt := by decide, hc1 := Block23808.hc1274783, hpExp := Block23808.hpExp274783, ht := by decide },
  { original := ⟨24022, by norm_num⟩, p := 274837, hp := Block23808.hp274837, r := 31947, t := 182044, hrt := by decide, hc1 := Block23808.hc1274837, hpExp := Block23808.hpExp274837, ht := by decide },
  { original := ⟨24023, by norm_num⟩, p := 274843, hp := Block23808.hp274843, r := 30814, t := 243047, hrt := by decide, hc1 := Block23808.hc1274843, hpExp := Block23808.hpExp274843, ht := by decide },
  { original := ⟨24024, by norm_num⟩, p := 274843, hp := Block23808.hp274843, r := 123107, t := 146850, hrt := by decide, hc1 := Block23808.hc1274843, hpExp := Block23808.hpExp274843, ht := by decide },
  { original := ⟨24025, by norm_num⟩, p := 274843, hp := Block23808.hp274843, r := 137184, t := 159789, hrt := by decide, hc1 := Block23808.hc1274843, hpExp := Block23808.hpExp274843, ht := by decide },
  { original := ⟨24026, by norm_num⟩, p := 274847, hp := Block23808.hp274847, r := 63904, t := 8528, hrt := by decide, hc1 := Block23808.hc1274847, hpExp := Block23808.hpExp274847, ht := by decide },
  { original := ⟨24027, by norm_num⟩, p := 274847, hp := Block23808.hp274847, r := 153300, t := 95669, hrt := by decide, hc1 := Block23808.hc1274847, hpExp := Block23808.hpExp274847, ht := by decide },
  { original := ⟨24028, by norm_num⟩, p := 274847, hp := Block23808.hp274847, r := 231095, t := 170650, hrt := by decide, hc1 := Block23808.hc1274847, hpExp := Block23808.hpExp274847, ht := by decide },
  { original := ⟨24029, by norm_num⟩, p := 274853, hp := Block23808.hp274853, r := 15693, t := 18211, hrt := by decide, hc1 := Block23808.hc1274853, hpExp := Block23808.hpExp274853, ht := by decide },
  { original := ⟨24030, by norm_num⟩, p := 274861, hp := Block23808.hp274861, r := 86639, t := 102472, hrt := by decide, hc1 := Block23808.hc1274861, hpExp := Block23808.hpExp274861, ht := by decide },
  { original := ⟨24031, by norm_num⟩, p := 274867, hp := Block23808.hp274867, r := 245132, t := 177455, hrt := by decide, hc1 := Block23808.hc1274867, hpExp := Block23808.hpExp274867, ht := by decide },
  { original := ⟨24032, by norm_num⟩, p := 274871, hp := Block23808.hp274871, r := 119869, t := 257196, hrt := by decide, hc1 := Block23808.hc1274871, hpExp := Block23808.hpExp274871, ht := by decide },
  { original := ⟨24033, by norm_num⟩, p := 274943, hp := Block23808.hp274943, r := 17378, t := 157788, hrt := by decide, hc1 := Block23808.hc1274943, hpExp := Block23808.hpExp274943, ht := by decide },
  { original := ⟨24034, by norm_num⟩, p := 274951, hp := Block23808.hp274951, r := 151895, t := 110154, hrt := by decide, hc1 := Block23808.hc1274951, hpExp := Block23808.hpExp274951, ht := by decide },
  { original := ⟨24035, by norm_num⟩, p := 274951, hp := Block23808.hp274951, r := 194312, t := 172552, hrt := by decide, hc1 := Block23808.hc1274951, hpExp := Block23808.hpExp274951, ht := by decide },
  { original := ⟨24036, by norm_num⟩, p := 274951, hp := Block23808.hp274951, r := 259178, t := 267196, hrt := by decide, hc1 := Block23808.hc1274951, hpExp := Block23808.hpExp274951, ht := by decide },
  { original := ⟨24037, by norm_num⟩, p := 274961, hp := Block23808.hp274961, r := 143893, t := 87032, hrt := by decide, hc1 := Block23808.hc1274961, hpExp := Block23808.hpExp274961, ht := by decide },
  { original := ⟨24038, by norm_num⟩, p := 274993, hp := Block23808.hp274993, r := 230291, t := 141337, hrt := by decide, hc1 := Block23808.hc1274993, hpExp := Block23808.hpExp274993, ht := by decide },
  { original := ⟨24039, by norm_num⟩, p := 275003, hp := Block23808.hp275003, r := 18773, t := 146793, hrt := by decide, hc1 := Block23808.hc1275003, hpExp := Block23808.hpExp275003, ht := by decide },
  { original := ⟨24040, by norm_num⟩, p := 275039, hp := Block23808.hp275039, r := 143244, t := 72290, hrt := by decide, hc1 := Block23808.hc1275039, hpExp := Block23808.hpExp275039, ht := by decide },
  { original := ⟨24041, by norm_num⟩, p := 275053, hp := Block23808.hp275053, r := 31712, t := 22461, hrt := by decide, hc1 := Block23808.hc1275053, hpExp := Block23808.hpExp275053, ht := by decide },
  { original := ⟨24042, by norm_num⟩, p := 275053, hp := Block23808.hp275053, r := 129829, t := 198948, hrt := by decide, hc1 := Block23808.hc1275053, hpExp := Block23808.hpExp275053, ht := by decide },
  { original := ⟨24043, by norm_num⟩, p := 275053, hp := Block23808.hp275053, r := 166343, t := 53644, hrt := by decide, hc1 := Block23808.hc1275053, hpExp := Block23808.hpExp275053, ht := by decide },
  { original := ⟨24044, by norm_num⟩, p := 275059, hp := Block23808.hp275059, r := 99359, t := 31932, hrt := by decide, hc1 := Block23808.hc1275059, hpExp := Block23808.hpExp275059, ht := by decide },
  { original := ⟨24045, by norm_num⟩, p := 275083, hp := Block23808.hp275083, r := 124649, t := 270077, hrt := by decide, hc1 := Block23808.hc1275083, hpExp := Block23808.hpExp275083, ht := by decide },
  { original := ⟨24046, by norm_num⟩, p := 275087, hp := Block23808.hp275087, r := 221669, t := 212440, hrt := by decide, hc1 := Block23808.hc1275087, hpExp := Block23808.hpExp275087, ht := by decide },
  { original := ⟨24047, by norm_num⟩, p := 275129, hp := Block23808.hp275129, r := 162895, t := 175247, hrt := by decide, hc1 := Block23808.hc1275129, hpExp := Block23808.hpExp275129, ht := by decide },
  { original := ⟨24048, by norm_num⟩, p := 275131, hp := Block23808.hp275131, r := 128976, t := 102750, hrt := by decide, hc1 := Block23808.hc1275131, hpExp := Block23808.hpExp275131, ht := by decide },
  { original := ⟨24049, by norm_num⟩, p := 275161, hp := Block23808.hp275161, r := 230572, t := 33065, hrt := by decide, hc1 := Block23808.hc1275161, hpExp := Block23808.hpExp275161, ht := by decide },
  { original := ⟨24050, by norm_num⟩, p := 275167, hp := Block23808.hp275167, r := 192561, t := 72649, hrt := by decide, hc1 := Block23808.hc1275167, hpExp := Block23808.hpExp275167, ht := by decide },
  { original := ⟨24051, by norm_num⟩, p := 275183, hp := Block23808.hp275183, r := 11136, t := 236865, hrt := by decide, hc1 := Block23808.hc1275183, hpExp := Block23808.hpExp275183, ht := by decide },
  { original := ⟨24052, by norm_num⟩, p := 275201, hp := Block23808.hp275201, r := 77421, t := 78268, hrt := by decide, hc1 := Block23808.hc1275201, hpExp := Block23808.hpExp275201, ht := by decide },
  { original := ⟨24053, by norm_num⟩, p := 275207, hp := Block23808.hp275207, r := 84202, t := 251501, hrt := by decide, hc1 := Block23808.hc1275207, hpExp := Block23808.hpExp275207, ht := by decide },
  { original := ⟨24054, by norm_num⟩, p := 275207, hp := Block23808.hp275207, r := 196624, t := 103391, hrt := by decide, hc1 := Block23808.hc1275207, hpExp := Block23808.hpExp275207, ht := by decide },
  { original := ⟨24055, by norm_num⟩, p := 275207, hp := Block23808.hp275207, r := 219963, t := 195522, hrt := by decide, hc1 := Block23808.hc1275207, hpExp := Block23808.hpExp275207, ht := by decide },
  { original := ⟨24056, by norm_num⟩, p := 275251, hp := Block23808.hp275251, r := 134574, t := 59697, hrt := by decide, hc1 := Block23808.hc1275251, hpExp := Block23808.hpExp275251, ht := by decide },
  { original := ⟨24057, by norm_num⟩, p := 275263, hp := Block23808.hp275263, r := 199667, t := 69008, hrt := by decide, hc1 := Block23808.hc1275263, hpExp := Block23808.hpExp275263, ht := by decide },
  { original := ⟨24058, by norm_num⟩, p := 275269, hp := Block23808.hp275269, r := 7509, t := 119751, hrt := by decide, hc1 := Block23808.hc1275269, hpExp := Block23808.hpExp275269, ht := by decide },
  { original := ⟨24059, by norm_num⟩, p := 275269, hp := Block23808.hp275269, r := 114083, t := 159133, hrt := by decide, hc1 := Block23808.hc1275269, hpExp := Block23808.hpExp275269, ht := by decide },
  { original := ⟨24060, by norm_num⟩, p := 275269, hp := Block23808.hp275269, r := 196226, t := 271654, hrt := by decide, hc1 := Block23808.hc1275269, hpExp := Block23808.hpExp275269, ht := by decide },
  { original := ⟨24061, by norm_num⟩, p := 275299, hp := Block23808.hp275299, r := 108, t := 207051, hrt := by decide, hc1 := Block23808.hc1275299, hpExp := Block23808.hpExp275299, ht := by decide },
  { original := ⟨24062, by norm_num⟩, p := 275299, hp := Block23808.hp275299, r := 21108, t := 18125, hrt := by decide, hc1 := Block23808.hc1275299, hpExp := Block23808.hpExp275299, ht := by decide },
  { original := ⟨24063, by norm_num⟩, p := 275299, hp := Block23808.hp275299, r := 113626, t := 50123, hrt := by decide, hc1 := Block23808.hc1275299, hpExp := Block23808.hpExp275299, ht := by decide },
  { original := ⟨24064, by norm_num⟩, p := 275309, hp := Block23808.hp275309, r := 58532, t := 26766, hrt := by decide, hc1 := Block23808.hc1275309, hpExp := Block23808.hpExp275309, ht := by decide },
  { original := ⟨24065, by norm_num⟩, p := 275321, hp := Block23808.hp275321, r := 53043, t := 244993, hrt := by decide, hc1 := Block23808.hc1275321, hpExp := Block23808.hpExp275321, ht := by decide },
  { original := ⟨24066, by norm_num⟩, p := 275323, hp := Block23808.hp275323, r := 267110, t := 15273, hrt := by decide, hc1 := Block23808.hc1275323, hpExp := Block23808.hpExp275323, ht := by decide },
  { original := ⟨24067, by norm_num⟩, p := 275339, hp := Block23808.hp275339, r := 177376, t := 176217, hrt := by decide, hc1 := Block23808.hc1275339, hpExp := Block23808.hpExp275339, ht := by decide },
  { original := ⟨24068, by norm_num⟩, p := 275357, hp := Block23808.hp275357, r := 17241, t := 13829, hrt := by decide, hc1 := Block23808.hc1275357, hpExp := Block23808.hpExp275357, ht := by decide },
  { original := ⟨24069, by norm_num⟩, p := 275357, hp := Block23808.hp275357, r := 150509, t := 181447, hrt := by decide, hc1 := Block23808.hc1275357, hpExp := Block23808.hpExp275357, ht := by decide },
  { original := ⟨24070, by norm_num⟩, p := 275357, hp := Block23808.hp275357, r := 163547, t := 80081, hrt := by decide, hc1 := Block23808.hc1275357, hpExp := Block23808.hpExp275357, ht := by decide },
  { original := ⟨24071, by norm_num⟩, p := 275371, hp := Block23808.hp275371, r := 6423, t := 207963, hrt := by decide, hc1 := Block23808.hc1275371, hpExp := Block23808.hpExp275371, ht := by decide },
  { original := ⟨24072, by norm_num⟩, p := 275371, hp := Block23808.hp275371, r := 46111, t := 54029, hrt := by decide, hc1 := Block23808.hc1275371, hpExp := Block23808.hpExp275371, ht := by decide },
  { original := ⟨24073, by norm_num⟩, p := 275371, hp := Block23808.hp275371, r := 263720, t := 13379, hrt := by decide, hc1 := Block23808.hc1275371, hpExp := Block23808.hpExp275371, ht := by decide },
  { original := ⟨24074, by norm_num⟩, p := 275419, hp := Block23808.hp275419, r := 190344, t := 202550, hrt := by decide, hc1 := Block23808.hc1275419, hpExp := Block23808.hpExp275419, ht := by decide },
  { original := ⟨24075, by norm_num⟩, p := 275423, hp := Block23808.hp275423, r := 48455, t := 6136, hrt := by decide, hc1 := Block23808.hc1275423, hpExp := Block23808.hpExp275423, ht := by decide },
  { original := ⟨24076, by norm_num⟩, p := 275423, hp := Block23808.hp275423, r := 183572, t := 29964, hrt := by decide, hc1 := Block23808.hc1275423, hpExp := Block23808.hpExp275423, ht := by decide },
  { original := ⟨24077, by norm_num⟩, p := 275423, hp := Block23808.hp275423, r := 237879, t := 239323, hrt := by decide, hc1 := Block23808.hc1275423, hpExp := Block23808.hpExp275423, ht := by decide },
  { original := ⟨24078, by norm_num⟩, p := 275449, hp := Block23808.hp275449, r := 90385, t := 209597, hrt := by decide, hc1 := Block23808.hc1275449, hpExp := Block23808.hpExp275449, ht := by decide },
  { original := ⟨24079, by norm_num⟩, p := 275449, hp := Block23808.hp275449, r := 145085, t := 206500, hrt := by decide, hc1 := Block23808.hc1275449, hpExp := Block23808.hpExp275449, ht := by decide },
  { original := ⟨24080, by norm_num⟩, p := 275449, hp := Block23808.hp275449, r := 228719, t := 134801, hrt := by decide, hc1 := Block23808.hc1275449, hpExp := Block23808.hpExp275449, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime23808 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert23808 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert23808_original : CertSeq 23808 cert23808 := by intro i; fin_cases i <;> rfl

theorem cert23808_rawRoot (i : Fin 256) : rawEval (cert23808 i).p (cert23808 i).r = 0 := by
  exact cert_rawRoot (cert23808 i)

@[simp] theorem prime23808_absNorm (i : Fin 256) :
    (prime23808 i).asIdeal.absNorm = (cert23808 i).p := by
  simp [prime23808]

@[simp] theorem prime23808_inertiaDeg (i : Fin 256) :
    (prime23808 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime23808]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert23808_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert23808_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime23808_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime23808_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
