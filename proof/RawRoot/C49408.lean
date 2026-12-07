import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block49408
theorem hp605329 : Nat.Prime 605329 := by norm_num
theorem hc1605329 : (K28Cubic.c1 : ZMod 605329) ≠ 0 := by decide
theorem hpExp605329 : ¬ 605329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 605329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp605347 : Nat.Prime 605347 := by norm_num
theorem hc1605347 : (K28Cubic.c1 : ZMod 605347) ≠ 0 := by decide
theorem hpExp605347 : ¬ 605347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 605347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp605369 : Nat.Prime 605369 := by norm_num
theorem hc1605369 : (K28Cubic.c1 : ZMod 605369) ≠ 0 := by decide
theorem hpExp605369 : ¬ 605369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 605369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp605413 : Nat.Prime 605413 := by norm_num
theorem hc1605413 : (K28Cubic.c1 : ZMod 605413) ≠ 0 := by decide
theorem hpExp605413 : ¬ 605413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 605413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp605443 : Nat.Prime 605443 := by norm_num
theorem hc1605443 : (K28Cubic.c1 : ZMod 605443) ≠ 0 := by decide
theorem hpExp605443 : ¬ 605443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 605443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp605471 : Nat.Prime 605471 := by norm_num
theorem hc1605471 : (K28Cubic.c1 : ZMod 605471) ≠ 0 := by decide
theorem hpExp605471 : ¬ 605471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 605471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp605477 : Nat.Prime 605477 := by norm_num
theorem hc1605477 : (K28Cubic.c1 : ZMod 605477) ≠ 0 := by decide
theorem hpExp605477 : ¬ 605477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 605477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp605503 : Nat.Prime 605503 := by norm_num
theorem hc1605503 : (K28Cubic.c1 : ZMod 605503) ≠ 0 := by decide
theorem hpExp605503 : ¬ 605503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 605503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp605509 : Nat.Prime 605509 := by norm_num
theorem hc1605509 : (K28Cubic.c1 : ZMod 605509) ≠ 0 := by decide
theorem hpExp605509 : ¬ 605509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 605509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp605531 : Nat.Prime 605531 := by norm_num
theorem hc1605531 : (K28Cubic.c1 : ZMod 605531) ≠ 0 := by decide
theorem hpExp605531 : ¬ 605531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 605531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp605543 : Nat.Prime 605543 := by norm_num
theorem hc1605543 : (K28Cubic.c1 : ZMod 605543) ≠ 0 := by decide
theorem hpExp605543 : ¬ 605543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 605543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp605573 : Nat.Prime 605573 := by norm_num
theorem hc1605573 : (K28Cubic.c1 : ZMod 605573) ≠ 0 := by decide
theorem hpExp605573 : ¬ 605573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 605573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp605593 : Nat.Prime 605593 := by norm_num
theorem hc1605593 : (K28Cubic.c1 : ZMod 605593) ≠ 0 := by decide
theorem hpExp605593 : ¬ 605593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 605593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp605597 : Nat.Prime 605597 := by norm_num
theorem hc1605597 : (K28Cubic.c1 : ZMod 605597) ≠ 0 := by decide
theorem hpExp605597 : ¬ 605597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 605597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp605599 : Nat.Prime 605599 := by norm_num
theorem hc1605599 : (K28Cubic.c1 : ZMod 605599) ≠ 0 := by decide
theorem hpExp605599 : ¬ 605599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 605599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp605609 : Nat.Prime 605609 := by norm_num
theorem hc1605609 : (K28Cubic.c1 : ZMod 605609) ≠ 0 := by decide
theorem hpExp605609 : ¬ 605609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 605609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp605617 : Nat.Prime 605617 := by norm_num
theorem hc1605617 : (K28Cubic.c1 : ZMod 605617) ≠ 0 := by decide
theorem hpExp605617 : ¬ 605617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 605617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp605639 : Nat.Prime 605639 := by norm_num
theorem hc1605639 : (K28Cubic.c1 : ZMod 605639) ≠ 0 := by decide
theorem hpExp605639 : ¬ 605639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 605639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp605641 : Nat.Prime 605641 := by norm_num
theorem hc1605641 : (K28Cubic.c1 : ZMod 605641) ≠ 0 := by decide
theorem hpExp605641 : ¬ 605641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 605641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp605687 : Nat.Prime 605687 := by norm_num
theorem hc1605687 : (K28Cubic.c1 : ZMod 605687) ≠ 0 := by decide
theorem hpExp605687 : ¬ 605687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 605687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp605707 : Nat.Prime 605707 := by norm_num
theorem hc1605707 : (K28Cubic.c1 : ZMod 605707) ≠ 0 := by decide
theorem hpExp605707 : ¬ 605707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 605707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp605779 : Nat.Prime 605779 := by norm_num
theorem hc1605779 : (K28Cubic.c1 : ZMod 605779) ≠ 0 := by decide
theorem hpExp605779 : ¬ 605779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 605779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp605789 : Nat.Prime 605789 := by norm_num
theorem hc1605789 : (K28Cubic.c1 : ZMod 605789) ≠ 0 := by decide
theorem hpExp605789 : ¬ 605789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 605789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp605809 : Nat.Prime 605809 := by norm_num
theorem hc1605809 : (K28Cubic.c1 : ZMod 605809) ≠ 0 := by decide
theorem hpExp605809 : ¬ 605809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 605809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp605849 : Nat.Prime 605849 := by norm_num
theorem hc1605849 : (K28Cubic.c1 : ZMod 605849) ≠ 0 := by decide
theorem hpExp605849 : ¬ 605849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 605849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp605861 : Nat.Prime 605861 := by norm_num
theorem hc1605861 : (K28Cubic.c1 : ZMod 605861) ≠ 0 := by decide
theorem hpExp605861 : ¬ 605861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 605861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp605867 : Nat.Prime 605867 := by norm_num
theorem hc1605867 : (K28Cubic.c1 : ZMod 605867) ≠ 0 := by decide
theorem hpExp605867 : ¬ 605867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 605867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp605879 : Nat.Prime 605879 := by norm_num
theorem hc1605879 : (K28Cubic.c1 : ZMod 605879) ≠ 0 := by decide
theorem hpExp605879 : ¬ 605879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 605879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp605909 : Nat.Prime 605909 := by norm_num
theorem hc1605909 : (K28Cubic.c1 : ZMod 605909) ≠ 0 := by decide
theorem hpExp605909 : ¬ 605909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 605909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp605921 : Nat.Prime 605921 := by norm_num
theorem hc1605921 : (K28Cubic.c1 : ZMod 605921) ≠ 0 := by decide
theorem hpExp605921 : ¬ 605921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 605921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp605933 : Nat.Prime 605933 := by norm_num
theorem hc1605933 : (K28Cubic.c1 : ZMod 605933) ≠ 0 := by decide
theorem hpExp605933 : ¬ 605933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 605933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp605953 : Nat.Prime 605953 := by norm_num
theorem hc1605953 : (K28Cubic.c1 : ZMod 605953) ≠ 0 := by decide
theorem hpExp605953 : ¬ 605953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 605953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp605977 : Nat.Prime 605977 := by norm_num
theorem hc1605977 : (K28Cubic.c1 : ZMod 605977) ≠ 0 := by decide
theorem hpExp605977 : ¬ 605977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 605977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp605987 : Nat.Prime 605987 := by norm_num
theorem hc1605987 : (K28Cubic.c1 : ZMod 605987) ≠ 0 := by decide
theorem hpExp605987 : ¬ 605987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 605987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp605993 : Nat.Prime 605993 := by norm_num
theorem hc1605993 : (K28Cubic.c1 : ZMod 605993) ≠ 0 := by decide
theorem hpExp605993 : ¬ 605993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 605993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp606029 : Nat.Prime 606029 := by norm_num
theorem hc1606029 : (K28Cubic.c1 : ZMod 606029) ≠ 0 := by decide
theorem hpExp606029 : ¬ 606029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 606029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp606031 : Nat.Prime 606031 := by norm_num
theorem hc1606031 : (K28Cubic.c1 : ZMod 606031) ≠ 0 := by decide
theorem hpExp606031 : ¬ 606031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 606031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp606037 : Nat.Prime 606037 := by norm_num
theorem hc1606037 : (K28Cubic.c1 : ZMod 606037) ≠ 0 := by decide
theorem hpExp606037 : ¬ 606037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 606037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp606041 : Nat.Prime 606041 := by norm_num
theorem hc1606041 : (K28Cubic.c1 : ZMod 606041) ≠ 0 := by decide
theorem hpExp606041 : ¬ 606041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 606041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp606079 : Nat.Prime 606079 := by norm_num
theorem hc1606079 : (K28Cubic.c1 : ZMod 606079) ≠ 0 := by decide
theorem hpExp606079 : ¬ 606079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 606079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp606083 : Nat.Prime 606083 := by norm_num
theorem hc1606083 : (K28Cubic.c1 : ZMod 606083) ≠ 0 := by decide
theorem hpExp606083 : ¬ 606083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 606083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp606091 : Nat.Prime 606091 := by norm_num
theorem hc1606091 : (K28Cubic.c1 : ZMod 606091) ≠ 0 := by decide
theorem hpExp606091 : ¬ 606091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 606091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp606131 : Nat.Prime 606131 := by norm_num
theorem hc1606131 : (K28Cubic.c1 : ZMod 606131) ≠ 0 := by decide
theorem hpExp606131 : ¬ 606131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 606131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp606173 : Nat.Prime 606173 := by norm_num
theorem hc1606173 : (K28Cubic.c1 : ZMod 606173) ≠ 0 := by decide
theorem hpExp606173 : ¬ 606173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 606173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp606181 : Nat.Prime 606181 := by norm_num
theorem hc1606181 : (K28Cubic.c1 : ZMod 606181) ≠ 0 := by decide
theorem hpExp606181 : ¬ 606181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 606181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp606223 : Nat.Prime 606223 := by norm_num
theorem hc1606223 : (K28Cubic.c1 : ZMod 606223) ≠ 0 := by decide
theorem hpExp606223 : ¬ 606223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 606223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp606241 : Nat.Prime 606241 := by norm_num
theorem hc1606241 : (K28Cubic.c1 : ZMod 606241) ≠ 0 := by decide
theorem hpExp606241 : ¬ 606241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 606241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp606247 : Nat.Prime 606247 := by norm_num
theorem hc1606247 : (K28Cubic.c1 : ZMod 606247) ≠ 0 := by decide
theorem hpExp606247 : ¬ 606247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 606247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp606251 : Nat.Prime 606251 := by norm_num
theorem hc1606251 : (K28Cubic.c1 : ZMod 606251) ≠ 0 := by decide
theorem hpExp606251 : ¬ 606251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 606251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp606301 : Nat.Prime 606301 := by norm_num
theorem hc1606301 : (K28Cubic.c1 : ZMod 606301) ≠ 0 := by decide
theorem hpExp606301 : ¬ 606301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 606301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp606313 : Nat.Prime 606313 := by norm_num
theorem hc1606313 : (K28Cubic.c1 : ZMod 606313) ≠ 0 := by decide
theorem hpExp606313 : ¬ 606313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 606313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp606323 : Nat.Prime 606323 := by norm_num
theorem hc1606323 : (K28Cubic.c1 : ZMod 606323) ≠ 0 := by decide
theorem hpExp606323 : ¬ 606323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 606323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp606379 : Nat.Prime 606379 := by norm_num
theorem hc1606379 : (K28Cubic.c1 : ZMod 606379) ≠ 0 := by decide
theorem hpExp606379 : ¬ 606379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 606379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp606497 : Nat.Prime 606497 := by norm_num
theorem hc1606497 : (K28Cubic.c1 : ZMod 606497) ≠ 0 := by decide
theorem hpExp606497 : ¬ 606497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 606497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp606503 : Nat.Prime 606503 := by norm_num
theorem hc1606503 : (K28Cubic.c1 : ZMod 606503) ≠ 0 := by decide
theorem hpExp606503 : ¬ 606503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 606503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp606521 : Nat.Prime 606521 := by norm_num
theorem hc1606521 : (K28Cubic.c1 : ZMod 606521) ≠ 0 := by decide
theorem hpExp606521 : ¬ 606521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 606521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp606559 : Nat.Prime 606559 := by norm_num
theorem hc1606559 : (K28Cubic.c1 : ZMod 606559) ≠ 0 := by decide
theorem hpExp606559 : ¬ 606559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 606559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp606569 : Nat.Prime 606569 := by norm_num
theorem hc1606569 : (K28Cubic.c1 : ZMod 606569) ≠ 0 := by decide
theorem hpExp606569 : ¬ 606569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 606569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp606581 : Nat.Prime 606581 := by norm_num
theorem hc1606581 : (K28Cubic.c1 : ZMod 606581) ≠ 0 := by decide
theorem hpExp606581 : ¬ 606581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 606581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp606589 : Nat.Prime 606589 := by norm_num
theorem hc1606589 : (K28Cubic.c1 : ZMod 606589) ≠ 0 := by decide
theorem hpExp606589 : ¬ 606589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 606589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp606643 : Nat.Prime 606643 := by norm_num
theorem hc1606643 : (K28Cubic.c1 : ZMod 606643) ≠ 0 := by decide
theorem hpExp606643 : ¬ 606643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 606643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp606721 : Nat.Prime 606721 := by norm_num
theorem hc1606721 : (K28Cubic.c1 : ZMod 606721) ≠ 0 := by decide
theorem hpExp606721 : ¬ 606721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 606721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp606733 : Nat.Prime 606733 := by norm_num
theorem hc1606733 : (K28Cubic.c1 : ZMod 606733) ≠ 0 := by decide
theorem hpExp606733 : ¬ 606733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 606733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp606811 : Nat.Prime 606811 := by norm_num
theorem hc1606811 : (K28Cubic.c1 : ZMod 606811) ≠ 0 := by decide
theorem hpExp606811 : ¬ 606811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 606811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp606829 : Nat.Prime 606829 := by norm_num
theorem hc1606829 : (K28Cubic.c1 : ZMod 606829) ≠ 0 := by decide
theorem hpExp606829 : ¬ 606829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 606829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp606833 : Nat.Prime 606833 := by norm_num
theorem hc1606833 : (K28Cubic.c1 : ZMod 606833) ≠ 0 := by decide
theorem hpExp606833 : ¬ 606833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 606833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp606839 : Nat.Prime 606839 := by norm_num
theorem hc1606839 : (K28Cubic.c1 : ZMod 606839) ≠ 0 := by decide
theorem hpExp606839 : ¬ 606839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 606839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp606847 : Nat.Prime 606847 := by norm_num
theorem hc1606847 : (K28Cubic.c1 : ZMod 606847) ≠ 0 := by decide
theorem hpExp606847 : ¬ 606847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 606847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp606857 : Nat.Prime 606857 := by norm_num
theorem hc1606857 : (K28Cubic.c1 : ZMod 606857) ≠ 0 := by decide
theorem hpExp606857 : ¬ 606857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 606857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp606863 : Nat.Prime 606863 := by norm_num
theorem hc1606863 : (K28Cubic.c1 : ZMod 606863) ≠ 0 := by decide
theorem hpExp606863 : ¬ 606863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 606863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp606899 : Nat.Prime 606899 := by norm_num
theorem hc1606899 : (K28Cubic.c1 : ZMod 606899) ≠ 0 := by decide
theorem hpExp606899 : ¬ 606899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 606899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp606913 : Nat.Prime 606913 := by norm_num
theorem hc1606913 : (K28Cubic.c1 : ZMod 606913) ≠ 0 := by decide
theorem hpExp606913 : ¬ 606913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 606913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp606959 : Nat.Prime 606959 := by norm_num
theorem hc1606959 : (K28Cubic.c1 : ZMod 606959) ≠ 0 := by decide
theorem hpExp606959 : ¬ 606959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 606959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp606961 : Nat.Prime 606961 := by norm_num
theorem hc1606961 : (K28Cubic.c1 : ZMod 606961) ≠ 0 := by decide
theorem hpExp606961 : ¬ 606961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 606961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp607001 : Nat.Prime 607001 := by norm_num
theorem hc1607001 : (K28Cubic.c1 : ZMod 607001) ≠ 0 := by decide
theorem hpExp607001 : ¬ 607001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 607001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp607003 : Nat.Prime 607003 := by norm_num
theorem hc1607003 : (K28Cubic.c1 : ZMod 607003) ≠ 0 := by decide
theorem hpExp607003 : ¬ 607003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 607003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp607007 : Nat.Prime 607007 := by norm_num
theorem hc1607007 : (K28Cubic.c1 : ZMod 607007) ≠ 0 := by decide
theorem hpExp607007 : ¬ 607007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 607007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp607037 : Nat.Prime 607037 := by norm_num
theorem hc1607037 : (K28Cubic.c1 : ZMod 607037) ≠ 0 := by decide
theorem hpExp607037 : ¬ 607037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 607037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp607043 : Nat.Prime 607043 := by norm_num
theorem hc1607043 : (K28Cubic.c1 : ZMod 607043) ≠ 0 := by decide
theorem hpExp607043 : ¬ 607043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 607043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp607049 : Nat.Prime 607049 := by norm_num
theorem hc1607049 : (K28Cubic.c1 : ZMod 607049) ≠ 0 := by decide
theorem hpExp607049 : ¬ 607049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 607049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp607063 : Nat.Prime 607063 := by norm_num
theorem hc1607063 : (K28Cubic.c1 : ZMod 607063) ≠ 0 := by decide
theorem hpExp607063 : ¬ 607063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 607063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp607081 : Nat.Prime 607081 := by norm_num
theorem hc1607081 : (K28Cubic.c1 : ZMod 607081) ≠ 0 := by decide
theorem hpExp607081 : ¬ 607081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 607081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp607093 : Nat.Prime 607093 := by norm_num
theorem hc1607093 : (K28Cubic.c1 : ZMod 607093) ≠ 0 := by decide
theorem hpExp607093 : ¬ 607093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 607093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp607097 : Nat.Prime 607097 := by norm_num
theorem hc1607097 : (K28Cubic.c1 : ZMod 607097) ≠ 0 := by decide
theorem hpExp607097 : ¬ 607097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 607097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp607129 : Nat.Prime 607129 := by norm_num
theorem hc1607129 : (K28Cubic.c1 : ZMod 607129) ≠ 0 := by decide
theorem hpExp607129 : ¬ 607129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 607129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp607153 : Nat.Prime 607153 := by norm_num
theorem hc1607153 : (K28Cubic.c1 : ZMod 607153) ≠ 0 := by decide
theorem hpExp607153 : ¬ 607153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 607153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp607157 : Nat.Prime 607157 := by norm_num
theorem hc1607157 : (K28Cubic.c1 : ZMod 607157) ≠ 0 := by decide
theorem hpExp607157 : ¬ 607157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 607157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp607181 : Nat.Prime 607181 := by norm_num
theorem hc1607181 : (K28Cubic.c1 : ZMod 607181) ≠ 0 := by decide
theorem hpExp607181 : ¬ 607181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 607181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp607199 : Nat.Prime 607199 := by norm_num
theorem hc1607199 : (K28Cubic.c1 : ZMod 607199) ≠ 0 := by decide
theorem hpExp607199 : ¬ 607199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 607199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp607219 : Nat.Prime 607219 := by norm_num
theorem hc1607219 : (K28Cubic.c1 : ZMod 607219) ≠ 0 := by decide
theorem hpExp607219 : ¬ 607219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 607219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp607253 : Nat.Prime 607253 := by norm_num
theorem hc1607253 : (K28Cubic.c1 : ZMod 607253) ≠ 0 := by decide
theorem hpExp607253 : ¬ 607253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 607253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp607261 : Nat.Prime 607261 := by norm_num
theorem hc1607261 : (K28Cubic.c1 : ZMod 607261) ≠ 0 := by decide
theorem hpExp607261 : ¬ 607261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 607261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp607301 : Nat.Prime 607301 := by norm_num
theorem hc1607301 : (K28Cubic.c1 : ZMod 607301) ≠ 0 := by decide
theorem hpExp607301 : ¬ 607301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 607301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp607307 : Nat.Prime 607307 := by norm_num
theorem hc1607307 : (K28Cubic.c1 : ZMod 607307) ≠ 0 := by decide
theorem hpExp607307 : ¬ 607307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 607307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp607319 : Nat.Prime 607319 := by norm_num
theorem hc1607319 : (K28Cubic.c1 : ZMod 607319) ≠ 0 := by decide
theorem hpExp607319 : ¬ 607319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 607319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp607331 : Nat.Prime 607331 := by norm_num
theorem hc1607331 : (K28Cubic.c1 : ZMod 607331) ≠ 0 := by decide
theorem hpExp607331 : ¬ 607331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 607331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp607337 : Nat.Prime 607337 := by norm_num
theorem hc1607337 : (K28Cubic.c1 : ZMod 607337) ≠ 0 := by decide
theorem hpExp607337 : ¬ 607337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 607337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp607339 : Nat.Prime 607339 := by norm_num
theorem hc1607339 : (K28Cubic.c1 : ZMod 607339) ≠ 0 := by decide
theorem hpExp607339 : ¬ 607339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 607339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp607363 : Nat.Prime 607363 := by norm_num
theorem hc1607363 : (K28Cubic.c1 : ZMod 607363) ≠ 0 := by decide
theorem hpExp607363 : ¬ 607363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 607363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp607417 : Nat.Prime 607417 := by norm_num
theorem hc1607417 : (K28Cubic.c1 : ZMod 607417) ≠ 0 := by decide
theorem hpExp607417 : ¬ 607417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 607417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp607421 : Nat.Prime 607421 := by norm_num
theorem hc1607421 : (K28Cubic.c1 : ZMod 607421) ≠ 0 := by decide
theorem hpExp607421 : ¬ 607421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 607421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp607423 : Nat.Prime 607423 := by norm_num
theorem hc1607423 : (K28Cubic.c1 : ZMod 607423) ≠ 0 := by decide
theorem hpExp607423 : ¬ 607423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 607423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp607471 : Nat.Prime 607471 := by norm_num
theorem hc1607471 : (K28Cubic.c1 : ZMod 607471) ≠ 0 := by decide
theorem hpExp607471 : ¬ 607471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 607471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp607517 : Nat.Prime 607517 := by norm_num
theorem hc1607517 : (K28Cubic.c1 : ZMod 607517) ≠ 0 := by decide
theorem hpExp607517 : ¬ 607517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 607517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp607549 : Nat.Prime 607549 := by norm_num
theorem hc1607549 : (K28Cubic.c1 : ZMod 607549) ≠ 0 := by decide
theorem hpExp607549 : ¬ 607549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 607549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp607619 : Nat.Prime 607619 := by norm_num
theorem hc1607619 : (K28Cubic.c1 : ZMod 607619) ≠ 0 := by decide
theorem hpExp607619 : ¬ 607619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 607619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp607627 : Nat.Prime 607627 := by norm_num
theorem hc1607627 : (K28Cubic.c1 : ZMod 607627) ≠ 0 := by decide
theorem hpExp607627 : ¬ 607627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 607627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp607667 : Nat.Prime 607667 := by norm_num
theorem hc1607667 : (K28Cubic.c1 : ZMod 607667) ≠ 0 := by decide
theorem hpExp607667 : ¬ 607667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 607667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp607669 : Nat.Prime 607669 := by norm_num
theorem hc1607669 : (K28Cubic.c1 : ZMod 607669) ≠ 0 := by decide
theorem hpExp607669 : ¬ 607669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 607669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp607681 : Nat.Prime 607681 := by norm_num
theorem hc1607681 : (K28Cubic.c1 : ZMod 607681) ≠ 0 := by decide
theorem hpExp607681 : ¬ 607681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 607681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp607697 : Nat.Prime 607697 := by norm_num
theorem hc1607697 : (K28Cubic.c1 : ZMod 607697) ≠ 0 := by decide
theorem hpExp607697 : ¬ 607697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 607697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp607721 : Nat.Prime 607721 := by norm_num
theorem hc1607721 : (K28Cubic.c1 : ZMod 607721) ≠ 0 := by decide
theorem hpExp607721 : ¬ 607721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 607721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp607723 : Nat.Prime 607723 := by norm_num
theorem hc1607723 : (K28Cubic.c1 : ZMod 607723) ≠ 0 := by decide
theorem hpExp607723 : ¬ 607723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 607723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp607727 : Nat.Prime 607727 := by norm_num
theorem hc1607727 : (K28Cubic.c1 : ZMod 607727) ≠ 0 := by decide
theorem hpExp607727 : ¬ 607727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 607727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp607819 : Nat.Prime 607819 := by norm_num
theorem hc1607819 : (K28Cubic.c1 : ZMod 607819) ≠ 0 := by decide
theorem hpExp607819 : ¬ 607819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 607819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp607823 : Nat.Prime 607823 := by norm_num
theorem hc1607823 : (K28Cubic.c1 : ZMod 607823) ≠ 0 := by decide
theorem hpExp607823 : ¬ 607823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 607823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp607843 : Nat.Prime 607843 := by norm_num
theorem hc1607843 : (K28Cubic.c1 : ZMod 607843) ≠ 0 := by decide
theorem hpExp607843 : ¬ 607843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 607843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp607861 : Nat.Prime 607861 := by norm_num
theorem hc1607861 : (K28Cubic.c1 : ZMod 607861) ≠ 0 := by decide
theorem hpExp607861 : ¬ 607861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 607861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp607883 : Nat.Prime 607883 := by norm_num
theorem hc1607883 : (K28Cubic.c1 : ZMod 607883) ≠ 0 := by decide
theorem hpExp607883 : ¬ 607883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 607883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp607889 : Nat.Prime 607889 := by norm_num
theorem hc1607889 : (K28Cubic.c1 : ZMod 607889) ≠ 0 := by decide
theorem hpExp607889 : ¬ 607889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 607889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp607909 : Nat.Prime 607909 := by norm_num
theorem hc1607909 : (K28Cubic.c1 : ZMod 607909) ≠ 0 := by decide
theorem hpExp607909 : ¬ 607909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 607909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp607921 : Nat.Prime 607921 := by norm_num
theorem hc1607921 : (K28Cubic.c1 : ZMod 607921) ≠ 0 := by decide
theorem hpExp607921 : ¬ 607921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 607921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp607931 : Nat.Prime 607931 := by norm_num
theorem hc1607931 : (K28Cubic.c1 : ZMod 607931) ≠ 0 := by decide
theorem hpExp607931 : ¬ 607931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 607931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp607933 : Nat.Prime 607933 := by norm_num
theorem hc1607933 : (K28Cubic.c1 : ZMod 607933) ≠ 0 := by decide
theorem hpExp607933 : ¬ 607933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 607933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp607939 : Nat.Prime 607939 := by norm_num
theorem hc1607939 : (K28Cubic.c1 : ZMod 607939) ≠ 0 := by decide
theorem hpExp607939 : ¬ 607939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 607939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp607951 : Nat.Prime 607951 := by norm_num
theorem hc1607951 : (K28Cubic.c1 : ZMod 607951) ≠ 0 := by decide
theorem hpExp607951 : ¬ 607951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 607951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp607967 : Nat.Prime 607967 := by norm_num
theorem hc1607967 : (K28Cubic.c1 : ZMod 607967) ≠ 0 := by decide
theorem hpExp607967 : ¬ 607967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 607967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp607993 : Nat.Prime 607993 := by norm_num
theorem hc1607993 : (K28Cubic.c1 : ZMod 607993) ≠ 0 := by decide
theorem hpExp607993 : ¬ 607993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 607993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp608029 : Nat.Prime 608029 := by norm_num
theorem hc1608029 : (K28Cubic.c1 : ZMod 608029) ≠ 0 := by decide
theorem hpExp608029 : ¬ 608029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 608029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp608033 : Nat.Prime 608033 := by norm_num
theorem hc1608033 : (K28Cubic.c1 : ZMod 608033) ≠ 0 := by decide
theorem hpExp608033 : ¬ 608033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 608033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp608087 : Nat.Prime 608087 := by norm_num
theorem hc1608087 : (K28Cubic.c1 : ZMod 608087) ≠ 0 := by decide
theorem hpExp608087 : ¬ 608087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 608087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp608099 : Nat.Prime 608099 := by norm_num
theorem hc1608099 : (K28Cubic.c1 : ZMod 608099) ≠ 0 := by decide
theorem hpExp608099 : ¬ 608099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 608099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp608117 : Nat.Prime 608117 := by norm_num
theorem hc1608117 : (K28Cubic.c1 : ZMod 608117) ≠ 0 := by decide
theorem hpExp608117 : ¬ 608117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 608117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp608131 : Nat.Prime 608131 := by norm_num
theorem hc1608131 : (K28Cubic.c1 : ZMod 608131) ≠ 0 := by decide
theorem hpExp608131 : ¬ 608131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 608131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp608161 : Nat.Prime 608161 := by norm_num
theorem hc1608161 : (K28Cubic.c1 : ZMod 608161) ≠ 0 := by decide
theorem hpExp608161 : ¬ 608161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 608161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp608177 : Nat.Prime 608177 := by norm_num
theorem hc1608177 : (K28Cubic.c1 : ZMod 608177) ≠ 0 := by decide
theorem hpExp608177 : ¬ 608177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 608177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp608269 : Nat.Prime 608269 := by norm_num
theorem hc1608269 : (K28Cubic.c1 : ZMod 608269) ≠ 0 := by decide
theorem hpExp608269 : ¬ 608269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 608269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp608297 : Nat.Prime 608297 := by norm_num
theorem hc1608297 : (K28Cubic.c1 : ZMod 608297) ≠ 0 := by decide
theorem hpExp608297 : ¬ 608297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 608297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp608339 : Nat.Prime 608339 := by norm_num
theorem hc1608339 : (K28Cubic.c1 : ZMod 608339) ≠ 0 := by decide
theorem hpExp608339 : ¬ 608339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 608339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp608357 : Nat.Prime 608357 := by norm_num
theorem hc1608357 : (K28Cubic.c1 : ZMod 608357) ≠ 0 := by decide
theorem hpExp608357 : ¬ 608357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 608357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp608359 : Nat.Prime 608359 := by norm_num
theorem hc1608359 : (K28Cubic.c1 : ZMod 608359) ≠ 0 := by decide
theorem hpExp608359 : ¬ 608359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 608359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp608383 : Nat.Prime 608383 := by norm_num
theorem hc1608383 : (K28Cubic.c1 : ZMod 608383) ≠ 0 := by decide
theorem hpExp608383 : ¬ 608383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 608383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp608389 : Nat.Prime 608389 := by norm_num
theorem hc1608389 : (K28Cubic.c1 : ZMod 608389) ≠ 0 := by decide
theorem hpExp608389 : ¬ 608389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 608389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp608393 : Nat.Prime 608393 := by norm_num
theorem hc1608393 : (K28Cubic.c1 : ZMod 608393) ≠ 0 := by decide
theorem hpExp608393 : ¬ 608393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 608393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp608411 : Nat.Prime 608411 := by norm_num
theorem hc1608411 : (K28Cubic.c1 : ZMod 608411) ≠ 0 := by decide
theorem hpExp608411 : ¬ 608411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 608411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp608423 : Nat.Prime 608423 := by norm_num
theorem hc1608423 : (K28Cubic.c1 : ZMod 608423) ≠ 0 := by decide
theorem hpExp608423 : ¬ 608423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 608423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp608431 : Nat.Prime 608431 := by norm_num
theorem hc1608431 : (K28Cubic.c1 : ZMod 608431) ≠ 0 := by decide
theorem hpExp608431 : ¬ 608431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 608431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp608459 : Nat.Prime 608459 := by norm_num
theorem hc1608459 : (K28Cubic.c1 : ZMod 608459) ≠ 0 := by decide
theorem hpExp608459 : ¬ 608459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 608459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp608471 : Nat.Prime 608471 := by norm_num
theorem hc1608471 : (K28Cubic.c1 : ZMod 608471) ≠ 0 := by decide
theorem hpExp608471 : ¬ 608471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 608471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp608497 : Nat.Prime 608497 := by norm_num
theorem hc1608497 : (K28Cubic.c1 : ZMod 608497) ≠ 0 := by decide
theorem hpExp608497 : ¬ 608497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 608497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp608519 : Nat.Prime 608519 := by norm_num
theorem hc1608519 : (K28Cubic.c1 : ZMod 608519) ≠ 0 := by decide
theorem hpExp608519 : ¬ 608519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 608519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp608521 : Nat.Prime 608521 := by norm_num
theorem hc1608521 : (K28Cubic.c1 : ZMod 608521) ≠ 0 := by decide
theorem hpExp608521 : ¬ 608521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 608521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp608527 : Nat.Prime 608527 := by norm_num
theorem hc1608527 : (K28Cubic.c1 : ZMod 608527) ≠ 0 := by decide
theorem hpExp608527 : ¬ 608527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 608527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp608581 : Nat.Prime 608581 := by norm_num
theorem hc1608581 : (K28Cubic.c1 : ZMod 608581) ≠ 0 := by decide
theorem hpExp608581 : ¬ 608581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 608581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp608591 : Nat.Prime 608591 := by norm_num
theorem hc1608591 : (K28Cubic.c1 : ZMod 608591) ≠ 0 := by decide
theorem hpExp608591 : ¬ 608591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 608591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp608593 : Nat.Prime 608593 := by norm_num
theorem hc1608593 : (K28Cubic.c1 : ZMod 608593) ≠ 0 := by decide
theorem hpExp608593 : ¬ 608593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 608593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp608611 : Nat.Prime 608611 := by norm_num
theorem hc1608611 : (K28Cubic.c1 : ZMod 608611) ≠ 0 := by decide
theorem hpExp608611 : ¬ 608611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 608611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp608633 : Nat.Prime 608633 := by norm_num
theorem hc1608633 : (K28Cubic.c1 : ZMod 608633) ≠ 0 := by decide
theorem hpExp608633 : ¬ 608633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 608633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp608653 : Nat.Prime 608653 := by norm_num
theorem hc1608653 : (K28Cubic.c1 : ZMod 608653) ≠ 0 := by decide
theorem hpExp608653 : ¬ 608653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 608653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp608659 : Nat.Prime 608659 := by norm_num
theorem hc1608659 : (K28Cubic.c1 : ZMod 608659) ≠ 0 := by decide
theorem hpExp608659 : ¬ 608659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 608659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp608669 : Nat.Prime 608669 := by norm_num
theorem hc1608669 : (K28Cubic.c1 : ZMod 608669) ≠ 0 := by decide
theorem hpExp608669 : ¬ 608669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 608669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp608677 : Nat.Prime 608677 := by norm_num
theorem hc1608677 : (K28Cubic.c1 : ZMod 608677) ≠ 0 := by decide
theorem hpExp608677 : ¬ 608677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 608677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp608737 : Nat.Prime 608737 := by norm_num
theorem hc1608737 : (K28Cubic.c1 : ZMod 608737) ≠ 0 := by decide
theorem hpExp608737 : ¬ 608737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 608737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp608759 : Nat.Prime 608759 := by norm_num
theorem hc1608759 : (K28Cubic.c1 : ZMod 608759) ≠ 0 := by decide
theorem hpExp608759 : ¬ 608759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 608759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp608767 : Nat.Prime 608767 := by norm_num
theorem hc1608767 : (K28Cubic.c1 : ZMod 608767) ≠ 0 := by decide
theorem hpExp608767 : ¬ 608767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 608767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp608819 : Nat.Prime 608819 := by norm_num
theorem hc1608819 : (K28Cubic.c1 : ZMod 608819) ≠ 0 := by decide
theorem hpExp608819 : ¬ 608819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 608819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp608843 : Nat.Prime 608843 := by norm_num
theorem hc1608843 : (K28Cubic.c1 : ZMod 608843) ≠ 0 := by decide
theorem hpExp608843 : ¬ 608843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 608843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp608851 : Nat.Prime 608851 := by norm_num
theorem hc1608851 : (K28Cubic.c1 : ZMod 608851) ≠ 0 := by decide
theorem hpExp608851 : ¬ 608851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 608851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp608857 : Nat.Prime 608857 := by norm_num
theorem hc1608857 : (K28Cubic.c1 : ZMod 608857) ≠ 0 := by decide
theorem hpExp608857 : ¬ 608857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 608857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp608863 : Nat.Prime 608863 := by norm_num
theorem hc1608863 : (K28Cubic.c1 : ZMod 608863) ≠ 0 := by decide
theorem hpExp608863 : ¬ 608863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 608863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp608897 : Nat.Prime 608897 := by norm_num
theorem hc1608897 : (K28Cubic.c1 : ZMod 608897) ≠ 0 := by decide
theorem hpExp608897 : ¬ 608897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 608897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp608899 : Nat.Prime 608899 := by norm_num
theorem hc1608899 : (K28Cubic.c1 : ZMod 608899) ≠ 0 := by decide
theorem hpExp608899 : ¬ 608899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 608899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp608953 : Nat.Prime 608953 := by norm_num
theorem hc1608953 : (K28Cubic.c1 : ZMod 608953) ≠ 0 := by decide
theorem hpExp608953 : ¬ 608953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 608953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp608977 : Nat.Prime 608977 := by norm_num
theorem hc1608977 : (K28Cubic.c1 : ZMod 608977) ≠ 0 := by decide
theorem hpExp608977 : ¬ 608977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 608977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp608987 : Nat.Prime 608987 := by norm_num
theorem hc1608987 : (K28Cubic.c1 : ZMod 608987) ≠ 0 := by decide
theorem hpExp608987 : ¬ 608987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 608987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp609043 : Nat.Prime 609043 := by norm_num
theorem hc1609043 : (K28Cubic.c1 : ZMod 609043) ≠ 0 := by decide
theorem hpExp609043 : ¬ 609043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 609043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp609067 : Nat.Prime 609067 := by norm_num
theorem hc1609067 : (K28Cubic.c1 : ZMod 609067) ≠ 0 := by decide
theorem hpExp609067 : ¬ 609067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 609067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp609071 : Nat.Prime 609071 := by norm_num
theorem hc1609071 : (K28Cubic.c1 : ZMod 609071) ≠ 0 := by decide
theorem hpExp609071 : ¬ 609071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 609071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp609079 : Nat.Prime 609079 := by norm_num
theorem hc1609079 : (K28Cubic.c1 : ZMod 609079) ≠ 0 := by decide
theorem hpExp609079 : ¬ 609079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 609079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp609107 : Nat.Prime 609107 := by norm_num
theorem hc1609107 : (K28Cubic.c1 : ZMod 609107) ≠ 0 := by decide
theorem hpExp609107 : ¬ 609107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 609107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block49408

/-- Raw-root certificates 49408 through 49663; original columns are stored explicitly. -/
def cert49408 : Fin 256 → RootCert := ![
  { original := ⟨49425, by norm_num⟩, p := 605329, hp := Block49408.hp605329, r := 243076, t := 506288, hrt := by decide, hc1 := Block49408.hc1605329, hpExp := Block49408.hpExp605329, ht := by decide },
  { original := ⟨49426, by norm_num⟩, p := 605329, hp := Block49408.hp605329, r := 518945, t := 442224, hrt := by decide, hc1 := Block49408.hc1605329, hpExp := Block49408.hpExp605329, ht := by decide },
  { original := ⟨49427, by norm_num⟩, p := 605347, hp := Block49408.hp605347, r := 170999, t := 355962, hrt := by decide, hc1 := Block49408.hc1605347, hpExp := Block49408.hpExp605347, ht := by decide },
  { original := ⟨49428, by norm_num⟩, p := 605369, hp := Block49408.hp605369, r := 458325, t := 412484, hrt := by decide, hc1 := Block49408.hc1605369, hpExp := Block49408.hpExp605369, ht := by decide },
  { original := ⟨49429, by norm_num⟩, p := 605413, hp := Block49408.hp605413, r := 112335, t := 318088, hrt := by decide, hc1 := Block49408.hc1605413, hpExp := Block49408.hpExp605413, ht := by decide },
  { original := ⟨49430, by norm_num⟩, p := 605443, hp := Block49408.hp605443, r := 11523, t := 462787, hrt := by decide, hc1 := Block49408.hc1605443, hpExp := Block49408.hpExp605443, ht := by decide },
  { original := ⟨49431, by norm_num⟩, p := 605471, hp := Block49408.hp605471, r := 589696, t := 131957, hrt := by decide, hc1 := Block49408.hc1605471, hpExp := Block49408.hpExp605471, ht := by decide },
  { original := ⟨49432, by norm_num⟩, p := 605477, hp := Block49408.hp605477, r := 86511, t := 358972, hrt := by decide, hc1 := Block49408.hc1605477, hpExp := Block49408.hpExp605477, ht := by decide },
  { original := ⟨49433, by norm_num⟩, p := 605477, hp := Block49408.hp605477, r := 522276, t := 115414, hrt := by decide, hc1 := Block49408.hc1605477, hpExp := Block49408.hpExp605477, ht := by decide },
  { original := ⟨49434, by norm_num⟩, p := 605477, hp := Block49408.hp605477, r := 601539, t := 131091, hrt := by decide, hc1 := Block49408.hc1605477, hpExp := Block49408.hpExp605477, ht := by decide },
  { original := ⟨49435, by norm_num⟩, p := 605503, hp := Block49408.hp605503, r := 375888, t := 433863, hrt := by decide, hc1 := Block49408.hc1605503, hpExp := Block49408.hpExp605503, ht := by decide },
  { original := ⟨49436, by norm_num⟩, p := 605509, hp := Block49408.hp605509, r := 432967, t := 384891, hrt := by decide, hc1 := Block49408.hc1605509, hpExp := Block49408.hpExp605509, ht := by decide },
  { original := ⟨49437, by norm_num⟩, p := 605531, hp := Block49408.hp605531, r := 328162, t := 233249, hrt := by decide, hc1 := Block49408.hc1605531, hpExp := Block49408.hpExp605531, ht := by decide },
  { original := ⟨49438, by norm_num⟩, p := 605543, hp := Block49408.hp605543, r := 357304, t := 51878, hrt := by decide, hc1 := Block49408.hc1605543, hpExp := Block49408.hpExp605543, ht := by decide },
  { original := ⟨49439, by norm_num⟩, p := 605573, hp := Block49408.hp605573, r := 278666, t := 336072, hrt := by decide, hc1 := Block49408.hc1605573, hpExp := Block49408.hpExp605573, ht := by decide },
  { original := ⟨49440, by norm_num⟩, p := 605573, hp := Block49408.hp605573, r := 383569, t := 139355, hrt := by decide, hc1 := Block49408.hc1605573, hpExp := Block49408.hpExp605573, ht := by decide },
  { original := ⟨49441, by norm_num⟩, p := 605573, hp := Block49408.hp605573, r := 481940, t := 130146, hrt := by decide, hc1 := Block49408.hc1605573, hpExp := Block49408.hpExp605573, ht := by decide },
  { original := ⟨49442, by norm_num⟩, p := 605593, hp := Block49408.hp605593, r := 339977, t := 21027, hrt := by decide, hc1 := Block49408.hc1605593, hpExp := Block49408.hpExp605593, ht := by decide },
  { original := ⟨49443, by norm_num⟩, p := 605597, hp := Block49408.hp605597, r := 350814, t := 316012, hrt := by decide, hc1 := Block49408.hc1605597, hpExp := Block49408.hpExp605597, ht := by decide },
  { original := ⟨49444, by norm_num⟩, p := 605599, hp := Block49408.hp605599, r := 238709, t := 304851, hrt := by decide, hc1 := Block49408.hc1605599, hpExp := Block49408.hpExp605599, ht := by decide },
  { original := ⟨49445, by norm_num⟩, p := 605609, hp := Block49408.hp605609, r := 119863, t := 290368, hrt := by decide, hc1 := Block49408.hc1605609, hpExp := Block49408.hpExp605609, ht := by decide },
  { original := ⟨49446, by norm_num⟩, p := 605609, hp := Block49408.hp605609, r := 156665, t := 562145, hrt := by decide, hc1 := Block49408.hc1605609, hpExp := Block49408.hpExp605609, ht := by decide },
  { original := ⟨49447, by norm_num⟩, p := 605609, hp := Block49408.hp605609, r := 433881, t := 358705, hrt := by decide, hc1 := Block49408.hc1605609, hpExp := Block49408.hpExp605609, ht := by decide },
  { original := ⟨49448, by norm_num⟩, p := 605617, hp := Block49408.hp605617, r := 129650, t := 173601, hrt := by decide, hc1 := Block49408.hc1605617, hpExp := Block49408.hpExp605617, ht := by decide },
  { original := ⟨49449, by norm_num⟩, p := 605639, hp := Block49408.hp605639, r := 254886, t := 587062, hrt := by decide, hc1 := Block49408.hc1605639, hpExp := Block49408.hpExp605639, ht := by decide },
  { original := ⟨49450, by norm_num⟩, p := 605641, hp := Block49408.hp605641, r := 445335, t := 298564, hrt := by decide, hc1 := Block49408.hc1605641, hpExp := Block49408.hpExp605641, ht := by decide },
  { original := ⟨49451, by norm_num⟩, p := 605687, hp := Block49408.hp605687, r := 470934, t := 287635, hrt := by decide, hc1 := Block49408.hc1605687, hpExp := Block49408.hpExp605687, ht := by decide },
  { original := ⟨49452, by norm_num⟩, p := 605707, hp := Block49408.hp605707, r := 120411, t := 454154, hrt := by decide, hc1 := Block49408.hc1605707, hpExp := Block49408.hpExp605707, ht := by decide },
  { original := ⟨49453, by norm_num⟩, p := 605707, hp := Block49408.hp605707, r := 170000, t := 136744, hrt := by decide, hc1 := Block49408.hc1605707, hpExp := Block49408.hpExp605707, ht := by decide },
  { original := ⟨49454, by norm_num⟩, p := 605707, hp := Block49408.hp605707, r := 258559, t := 14809, hrt := by decide, hc1 := Block49408.hc1605707, hpExp := Block49408.hpExp605707, ht := by decide },
  { original := ⟨49455, by norm_num⟩, p := 605779, hp := Block49408.hp605779, r := 23789, t := 36218, hrt := by decide, hc1 := Block49408.hc1605779, hpExp := Block49408.hpExp605779, ht := by decide },
  { original := ⟨49456, by norm_num⟩, p := 605779, hp := Block49408.hp605779, r := 25865, t := 262742, hrt := by decide, hc1 := Block49408.hc1605779, hpExp := Block49408.hpExp605779, ht := by decide },
  { original := ⟨49457, by norm_num⟩, p := 605779, hp := Block49408.hp605779, r := 451569, t := 306819, hrt := by decide, hc1 := Block49408.hc1605779, hpExp := Block49408.hpExp605779, ht := by decide },
  { original := ⟨49458, by norm_num⟩, p := 605789, hp := Block49408.hp605789, r := 361851, t := 549883, hrt := by decide, hc1 := Block49408.hc1605789, hpExp := Block49408.hpExp605789, ht := by decide },
  { original := ⟨49459, by norm_num⟩, p := 605809, hp := Block49408.hp605809, r := 17585, t := 177672, hrt := by decide, hc1 := Block49408.hc1605809, hpExp := Block49408.hpExp605809, ht := by decide },
  { original := ⟨49460, by norm_num⟩, p := 605849, hp := Block49408.hp605849, r := 582900, t := 345794, hrt := by decide, hc1 := Block49408.hc1605849, hpExp := Block49408.hpExp605849, ht := by decide },
  { original := ⟨49461, by norm_num⟩, p := 605861, hp := Block49408.hp605861, r := 161153, t := 165105, hrt := by decide, hc1 := Block49408.hc1605861, hpExp := Block49408.hpExp605861, ht := by decide },
  { original := ⟨49462, by norm_num⟩, p := 605861, hp := Block49408.hp605861, r := 184615, t := 62437, hrt := by decide, hc1 := Block49408.hc1605861, hpExp := Block49408.hpExp605861, ht := by decide },
  { original := ⟨49463, by norm_num⟩, p := 605861, hp := Block49408.hp605861, r := 451793, t := 378319, hrt := by decide, hc1 := Block49408.hc1605861, hpExp := Block49408.hpExp605861, ht := by decide },
  { original := ⟨49464, by norm_num⟩, p := 605867, hp := Block49408.hp605867, r := 384674, t := 139698, hrt := by decide, hc1 := Block49408.hc1605867, hpExp := Block49408.hpExp605867, ht := by decide },
  { original := ⟨49465, by norm_num⟩, p := 605879, hp := Block49408.hp605879, r := 250635, t := 373757, hrt := by decide, hc1 := Block49408.hc1605879, hpExp := Block49408.hpExp605879, ht := by decide },
  { original := ⟨49466, by norm_num⟩, p := 605909, hp := Block49408.hp605909, r := 392795, t := 513051, hrt := by decide, hc1 := Block49408.hc1605909, hpExp := Block49408.hpExp605909, ht := by decide },
  { original := ⟨49467, by norm_num⟩, p := 605921, hp := Block49408.hp605921, r := 158674, t := 512350, hrt := by decide, hc1 := Block49408.hc1605921, hpExp := Block49408.hpExp605921, ht := by decide },
  { original := ⟨49468, by norm_num⟩, p := 605921, hp := Block49408.hp605921, r := 274850, t := 356577, hrt := by decide, hc1 := Block49408.hc1605921, hpExp := Block49408.hpExp605921, ht := by decide },
  { original := ⟨49469, by norm_num⟩, p := 605921, hp := Block49408.hp605921, r := 280881, t := 342915, hrt := by decide, hc1 := Block49408.hc1605921, hpExp := Block49408.hpExp605921, ht := by decide },
  { original := ⟨49470, by norm_num⟩, p := 605933, hp := Block49408.hp605933, r := 238213, t := 346524, hrt := by decide, hc1 := Block49408.hc1605933, hpExp := Block49408.hpExp605933, ht := by decide },
  { original := ⟨49471, by norm_num⟩, p := 605953, hp := Block49408.hp605953, r := 521796, t := 2259, hrt := by decide, hc1 := Block49408.hc1605953, hpExp := Block49408.hpExp605953, ht := by decide },
  { original := ⟨49472, by norm_num⟩, p := 605977, hp := Block49408.hp605977, r := 30918, t := 544814, hrt := by decide, hc1 := Block49408.hc1605977, hpExp := Block49408.hpExp605977, ht := by decide },
  { original := ⟨49473, by norm_num⟩, p := 605987, hp := Block49408.hp605987, r := 522346, t := 8054, hrt := by decide, hc1 := Block49408.hc1605987, hpExp := Block49408.hpExp605987, ht := by decide },
  { original := ⟨49474, by norm_num⟩, p := 605993, hp := Block49408.hp605993, r := 509195, t := 272395, hrt := by decide, hc1 := Block49408.hc1605993, hpExp := Block49408.hpExp605993, ht := by decide },
  { original := ⟨49475, by norm_num⟩, p := 606029, hp := Block49408.hp606029, r := 600475, t := 310752, hrt := by decide, hc1 := Block49408.hc1606029, hpExp := Block49408.hpExp606029, ht := by decide },
  { original := ⟨49476, by norm_num⟩, p := 606031, hp := Block49408.hp606031, r := 323920, t := 442385, hrt := by decide, hc1 := Block49408.hc1606031, hpExp := Block49408.hpExp606031, ht := by decide },
  { original := ⟨49477, by norm_num⟩, p := 606037, hp := Block49408.hp606037, r := 170952, t := 393229, hrt := by decide, hc1 := Block49408.hc1606037, hpExp := Block49408.hpExp606037, ht := by decide },
  { original := ⟨49478, by norm_num⟩, p := 606041, hp := Block49408.hp606041, r := 357945, t := 525314, hrt := by decide, hc1 := Block49408.hc1606041, hpExp := Block49408.hpExp606041, ht := by decide },
  { original := ⟨49479, by norm_num⟩, p := 606079, hp := Block49408.hp606079, r := 175988, t := 420165, hrt := by decide, hc1 := Block49408.hc1606079, hpExp := Block49408.hpExp606079, ht := by decide },
  { original := ⟨49480, by norm_num⟩, p := 606083, hp := Block49408.hp606083, r := 309390, t := 294965, hrt := by decide, hc1 := Block49408.hc1606083, hpExp := Block49408.hpExp606083, ht := by decide },
  { original := ⟨49481, by norm_num⟩, p := 606091, hp := Block49408.hp606091, r := 394817, t := 435463, hrt := by decide, hc1 := Block49408.hc1606091, hpExp := Block49408.hpExp606091, ht := by decide },
  { original := ⟨49482, by norm_num⟩, p := 606131, hp := Block49408.hp606131, r := 299208, t := 161749, hrt := by decide, hc1 := Block49408.hc1606131, hpExp := Block49408.hpExp606131, ht := by decide },
  { original := ⟨49483, by norm_num⟩, p := 606173, hp := Block49408.hp606173, r := 307884, t := 136843, hrt := by decide, hc1 := Block49408.hc1606173, hpExp := Block49408.hpExp606173, ht := by decide },
  { original := ⟨49484, by norm_num⟩, p := 606173, hp := Block49408.hp606173, r := 588896, t := 294490, hrt := by decide, hc1 := Block49408.hc1606173, hpExp := Block49408.hpExp606173, ht := by decide },
  { original := ⟨49485, by norm_num⟩, p := 606173, hp := Block49408.hp606173, r := 598921, t := 174840, hrt := by decide, hc1 := Block49408.hc1606173, hpExp := Block49408.hpExp606173, ht := by decide },
  { original := ⟨49486, by norm_num⟩, p := 606181, hp := Block49408.hp606181, r := 181913, t := 225352, hrt := by decide, hc1 := Block49408.hc1606181, hpExp := Block49408.hpExp606181, ht := by decide },
  { original := ⟨49487, by norm_num⟩, p := 606223, hp := Block49408.hp606223, r := 66737, t := 139243, hrt := by decide, hc1 := Block49408.hc1606223, hpExp := Block49408.hpExp606223, ht := by decide },
  { original := ⟨49488, by norm_num⟩, p := 606223, hp := Block49408.hp606223, r := 235089, t := 235344, hrt := by decide, hc1 := Block49408.hc1606223, hpExp := Block49408.hpExp606223, ht := by decide },
  { original := ⟨49489, by norm_num⟩, p := 606223, hp := Block49408.hp606223, r := 425989, t := 231636, hrt := by decide, hc1 := Block49408.hc1606223, hpExp := Block49408.hpExp606223, ht := by decide },
  { original := ⟨49490, by norm_num⟩, p := 606241, hp := Block49408.hp606241, r := 55691, t := 22193, hrt := by decide, hc1 := Block49408.hc1606241, hpExp := Block49408.hpExp606241, ht := by decide },
  { original := ⟨49491, by norm_num⟩, p := 606241, hp := Block49408.hp606241, r := 200471, t := 157692, hrt := by decide, hc1 := Block49408.hc1606241, hpExp := Block49408.hpExp606241, ht := by decide },
  { original := ⟨49492, by norm_num⟩, p := 606241, hp := Block49408.hp606241, r := 278935, t := 426356, hrt := by decide, hc1 := Block49408.hc1606241, hpExp := Block49408.hpExp606241, ht := by decide },
  { original := ⟨49493, by norm_num⟩, p := 606247, hp := Block49408.hp606247, r := 547133, t := 151965, hrt := by decide, hc1 := Block49408.hc1606247, hpExp := Block49408.hpExp606247, ht := by decide },
  { original := ⟨49494, by norm_num⟩, p := 606251, hp := Block49408.hp606251, r := 148081, t := 584109, hrt := by decide, hc1 := Block49408.hc1606251, hpExp := Block49408.hpExp606251, ht := by decide },
  { original := ⟨49495, by norm_num⟩, p := 606251, hp := Block49408.hp606251, r := 239725, t := 241522, hrt := by decide, hc1 := Block49408.hc1606251, hpExp := Block49408.hpExp606251, ht := by decide },
  { original := ⟨49496, by norm_num⟩, p := 606251, hp := Block49408.hp606251, r := 447216, t := 386871, hrt := by decide, hc1 := Block49408.hc1606251, hpExp := Block49408.hpExp606251, ht := by decide },
  { original := ⟨49497, by norm_num⟩, p := 606301, hp := Block49408.hp606301, r := 243718, t := 61475, hrt := by decide, hc1 := Block49408.hc1606301, hpExp := Block49408.hpExp606301, ht := by decide },
  { original := ⟨49498, by norm_num⟩, p := 606313, hp := Block49408.hp606313, r := 516313, t := 54569, hrt := by decide, hc1 := Block49408.hc1606313, hpExp := Block49408.hpExp606313, ht := by decide },
  { original := ⟨49499, by norm_num⟩, p := 606323, hp := Block49408.hp606323, r := 265096, t := 257040, hrt := by decide, hc1 := Block49408.hc1606323, hpExp := Block49408.hpExp606323, ht := by decide },
  { original := ⟨49500, by norm_num⟩, p := 606379, hp := Block49408.hp606379, r := 391175, t := 475663, hrt := by decide, hc1 := Block49408.hc1606379, hpExp := Block49408.hpExp606379, ht := by decide },
  { original := ⟨49501, by norm_num⟩, p := 606497, hp := Block49408.hp606497, r := 196611, t := 533584, hrt := by decide, hc1 := Block49408.hc1606497, hpExp := Block49408.hpExp606497, ht := by decide },
  { original := ⟨49502, by norm_num⟩, p := 606503, hp := Block49408.hp606503, r := 35128, t := 337842, hrt := by decide, hc1 := Block49408.hc1606503, hpExp := Block49408.hpExp606503, ht := by decide },
  { original := ⟨49503, by norm_num⟩, p := 606503, hp := Block49408.hp606503, r := 414060, t := 537822, hrt := by decide, hc1 := Block49408.hc1606503, hpExp := Block49408.hpExp606503, ht := by decide },
  { original := ⟨49504, by norm_num⟩, p := 606503, hp := Block49408.hp606503, r := 453680, t := 337342, hrt := by decide, hc1 := Block49408.hc1606503, hpExp := Block49408.hpExp606503, ht := by decide },
  { original := ⟨49505, by norm_num⟩, p := 606521, hp := Block49408.hp606521, r := 481069, t := 371852, hrt := by decide, hc1 := Block49408.hc1606521, hpExp := Block49408.hpExp606521, ht := by decide },
  { original := ⟨49506, by norm_num⟩, p := 606559, hp := Block49408.hp606559, r := 500211, t := 203640, hrt := by decide, hc1 := Block49408.hc1606559, hpExp := Block49408.hpExp606559, ht := by decide },
  { original := ⟨49507, by norm_num⟩, p := 606569, hp := Block49408.hp606569, r := 95200, t := 99400, hrt := by decide, hc1 := Block49408.hc1606569, hpExp := Block49408.hpExp606569, ht := by decide },
  { original := ⟨49508, by norm_num⟩, p := 606581, hp := Block49408.hp606581, r := 296661, t := 372940, hrt := by decide, hc1 := Block49408.hc1606581, hpExp := Block49408.hpExp606581, ht := by decide },
  { original := ⟨49509, by norm_num⟩, p := 606581, hp := Block49408.hp606581, r := 482368, t := 17683, hrt := by decide, hc1 := Block49408.hc1606581, hpExp := Block49408.hpExp606581, ht := by decide },
  { original := ⟨49510, by norm_num⟩, p := 606581, hp := Block49408.hp606581, r := 487450, t := 215958, hrt := by decide, hc1 := Block49408.hc1606581, hpExp := Block49408.hpExp606581, ht := by decide },
  { original := ⟨49511, by norm_num⟩, p := 606589, hp := Block49408.hp606589, r := 452760, t := 593233, hrt := by decide, hc1 := Block49408.hc1606589, hpExp := Block49408.hpExp606589, ht := by decide },
  { original := ⟨49512, by norm_num⟩, p := 606643, hp := Block49408.hp606643, r := 215132, t := 117268, hrt := by decide, hc1 := Block49408.hc1606643, hpExp := Block49408.hpExp606643, ht := by decide },
  { original := ⟨49513, by norm_num⟩, p := 606721, hp := Block49408.hp606721, r := 598270, t := 483833, hrt := by decide, hc1 := Block49408.hc1606721, hpExp := Block49408.hpExp606721, ht := by decide },
  { original := ⟨49514, by norm_num⟩, p := 606733, hp := Block49408.hp606733, r := 271204, t := 340141, hrt := by decide, hc1 := Block49408.hc1606733, hpExp := Block49408.hpExp606733, ht := by decide },
  { original := ⟨49515, by norm_num⟩, p := 606811, hp := Block49408.hp606811, r := 297861, t := 358618, hrt := by decide, hc1 := Block49408.hc1606811, hpExp := Block49408.hpExp606811, ht := by decide },
  { original := ⟨49516, by norm_num⟩, p := 606829, hp := Block49408.hp606829, r := 366155, t := 52378, hrt := by decide, hc1 := Block49408.hc1606829, hpExp := Block49408.hpExp606829, ht := by decide },
  { original := ⟨49517, by norm_num⟩, p := 606833, hp := Block49408.hp606833, r := 125209, t := 53712, hrt := by decide, hc1 := Block49408.hc1606833, hpExp := Block49408.hpExp606833, ht := by decide },
  { original := ⟨49518, by norm_num⟩, p := 606839, hp := Block49408.hp606839, r := 571940, t := 207847, hrt := by decide, hc1 := Block49408.hc1606839, hpExp := Block49408.hpExp606839, ht := by decide },
  { original := ⟨49519, by norm_num⟩, p := 606847, hp := Block49408.hp606847, r := 21579, t := 291870, hrt := by decide, hc1 := Block49408.hc1606847, hpExp := Block49408.hpExp606847, ht := by decide },
  { original := ⟨49520, by norm_num⟩, p := 606857, hp := Block49408.hp606857, r := 434890, t := 486269, hrt := by decide, hc1 := Block49408.hc1606857, hpExp := Block49408.hpExp606857, ht := by decide },
  { original := ⟨49521, by norm_num⟩, p := 606857, hp := Block49408.hp606857, r := 546973, t := 311394, hrt := by decide, hc1 := Block49408.hc1606857, hpExp := Block49408.hpExp606857, ht := by decide },
  { original := ⟨49522, by norm_num⟩, p := 606857, hp := Block49408.hp606857, r := 573272, t := 416051, hrt := by decide, hc1 := Block49408.hc1606857, hpExp := Block49408.hpExp606857, ht := by decide },
  { original := ⟨49523, by norm_num⟩, p := 606863, hp := Block49408.hp606863, r := 386821, t := 284385, hrt := by decide, hc1 := Block49408.hc1606863, hpExp := Block49408.hpExp606863, ht := by decide },
  { original := ⟨49524, by norm_num⟩, p := 606899, hp := Block49408.hp606899, r := 564775, t := 468475, hrt := by decide, hc1 := Block49408.hc1606899, hpExp := Block49408.hpExp606899, ht := by decide },
  { original := ⟨49525, by norm_num⟩, p := 606913, hp := Block49408.hp606913, r := 249715, t := 23242, hrt := by decide, hc1 := Block49408.hc1606913, hpExp := Block49408.hpExp606913, ht := by decide },
  { original := ⟨49526, by norm_num⟩, p := 606959, hp := Block49408.hp606959, r := 491152, t := 420302, hrt := by decide, hc1 := Block49408.hc1606959, hpExp := Block49408.hpExp606959, ht := by decide },
  { original := ⟨49527, by norm_num⟩, p := 606961, hp := Block49408.hp606961, r := 176788, t := 66259, hrt := by decide, hc1 := Block49408.hc1606961, hpExp := Block49408.hpExp606961, ht := by decide },
  { original := ⟨49528, by norm_num⟩, p := 607001, hp := Block49408.hp607001, r := 87256, t := 272010, hrt := by decide, hc1 := Block49408.hc1607001, hpExp := Block49408.hpExp607001, ht := by decide },
  { original := ⟨49529, by norm_num⟩, p := 607003, hp := Block49408.hp607003, r := 51015, t := 596592, hrt := by decide, hc1 := Block49408.hc1607003, hpExp := Block49408.hpExp607003, ht := by decide },
  { original := ⟨49530, by norm_num⟩, p := 607003, hp := Block49408.hp607003, r := 273849, t := 390227, hrt := by decide, hc1 := Block49408.hc1607003, hpExp := Block49408.hpExp607003, ht := by decide },
  { original := ⟨49531, by norm_num⟩, p := 607003, hp := Block49408.hp607003, r := 407103, t := 227187, hrt := by decide, hc1 := Block49408.hc1607003, hpExp := Block49408.hpExp607003, ht := by decide },
  { original := ⟨49532, by norm_num⟩, p := 607007, hp := Block49408.hp607007, r := 514032, t := 152314, hrt := by decide, hc1 := Block49408.hc1607007, hpExp := Block49408.hpExp607007, ht := by decide },
  { original := ⟨49533, by norm_num⟩, p := 607037, hp := Block49408.hp607037, r := 344186, t := 358258, hrt := by decide, hc1 := Block49408.hc1607037, hpExp := Block49408.hpExp607037, ht := by decide },
  { original := ⟨49534, by norm_num⟩, p := 607043, hp := Block49408.hp607043, r := 300593, t := 20215, hrt := by decide, hc1 := Block49408.hc1607043, hpExp := Block49408.hpExp607043, ht := by decide },
  { original := ⟨49535, by norm_num⟩, p := 607049, hp := Block49408.hp607049, r := 161272, t := 198400, hrt := by decide, hc1 := Block49408.hc1607049, hpExp := Block49408.hpExp607049, ht := by decide },
  { original := ⟨49536, by norm_num⟩, p := 607063, hp := Block49408.hp607063, r := 61987, t := 373660, hrt := by decide, hc1 := Block49408.hc1607063, hpExp := Block49408.hpExp607063, ht := by decide },
  { original := ⟨49537, by norm_num⟩, p := 607081, hp := Block49408.hp607081, r := 530323, t := 289937, hrt := by decide, hc1 := Block49408.hc1607081, hpExp := Block49408.hpExp607081, ht := by decide },
  { original := ⟨49538, by norm_num⟩, p := 607093, hp := Block49408.hp607093, r := 556827, t := 562462, hrt := by decide, hc1 := Block49408.hc1607093, hpExp := Block49408.hpExp607093, ht := by decide },
  { original := ⟨49539, by norm_num⟩, p := 607097, hp := Block49408.hp607097, r := 368638, t := 586680, hrt := by decide, hc1 := Block49408.hc1607097, hpExp := Block49408.hpExp607097, ht := by decide },
  { original := ⟨49540, by norm_num⟩, p := 607129, hp := Block49408.hp607129, r := 140683, t := 146591, hrt := by decide, hc1 := Block49408.hc1607129, hpExp := Block49408.hpExp607129, ht := by decide },
  { original := ⟨49541, by norm_num⟩, p := 607129, hp := Block49408.hp607129, r := 273900, t := 178311, hrt := by decide, hc1 := Block49408.hc1607129, hpExp := Block49408.hpExp607129, ht := by decide },
  { original := ⟨49542, by norm_num⟩, p := 607129, hp := Block49408.hp607129, r := 551307, t := 282227, hrt := by decide, hc1 := Block49408.hc1607129, hpExp := Block49408.hpExp607129, ht := by decide },
  { original := ⟨49543, by norm_num⟩, p := 607153, hp := Block49408.hp607153, r := 25334, t := 251463, hrt := by decide, hc1 := Block49408.hc1607153, hpExp := Block49408.hpExp607153, ht := by decide },
  { original := ⟨49544, by norm_num⟩, p := 607153, hp := Block49408.hp607153, r := 407083, t := 113724, hrt := by decide, hc1 := Block49408.hc1607153, hpExp := Block49408.hpExp607153, ht := by decide },
  { original := ⟨49545, by norm_num⟩, p := 607153, hp := Block49408.hp607153, r := 432515, t := 241966, hrt := by decide, hc1 := Block49408.hc1607153, hpExp := Block49408.hpExp607153, ht := by decide },
  { original := ⟨49546, by norm_num⟩, p := 607157, hp := Block49408.hp607157, r := 567924, t := 16544, hrt := by decide, hc1 := Block49408.hc1607157, hpExp := Block49408.hpExp607157, ht := by decide },
  { original := ⟨49547, by norm_num⟩, p := 607181, hp := Block49408.hp607181, r := 299965, t := 401569, hrt := by decide, hc1 := Block49408.hc1607181, hpExp := Block49408.hpExp607181, ht := by decide },
  { original := ⟨49548, by norm_num⟩, p := 607199, hp := Block49408.hp607199, r := 101046, t := 573436, hrt := by decide, hc1 := Block49408.hc1607199, hpExp := Block49408.hpExp607199, ht := by decide },
  { original := ⟨49549, by norm_num⟩, p := 607219, hp := Block49408.hp607219, r := 425164, t := 477338, hrt := by decide, hc1 := Block49408.hc1607219, hpExp := Block49408.hpExp607219, ht := by decide },
  { original := ⟨49550, by norm_num⟩, p := 607253, hp := Block49408.hp607253, r := 63598, t := 445505, hrt := by decide, hc1 := Block49408.hc1607253, hpExp := Block49408.hpExp607253, ht := by decide },
  { original := ⟨49551, by norm_num⟩, p := 607253, hp := Block49408.hp607253, r := 251968, t := 580084, hrt := by decide, hc1 := Block49408.hc1607253, hpExp := Block49408.hpExp607253, ht := by decide },
  { original := ⟨49552, by norm_num⟩, p := 607253, hp := Block49408.hp607253, r := 338720, t := 188917, hrt := by decide, hc1 := Block49408.hc1607253, hpExp := Block49408.hpExp607253, ht := by decide },
  { original := ⟨49553, by norm_num⟩, p := 607261, hp := Block49408.hp607261, r := 413853, t := 180274, hrt := by decide, hc1 := Block49408.hc1607261, hpExp := Block49408.hpExp607261, ht := by decide },
  { original := ⟨49554, by norm_num⟩, p := 607301, hp := Block49408.hp607301, r := 328251, t := 451423, hrt := by decide, hc1 := Block49408.hc1607301, hpExp := Block49408.hpExp607301, ht := by decide },
  { original := ⟨49555, by norm_num⟩, p := 607301, hp := Block49408.hp607301, r := 465023, t := 277205, hrt := by decide, hc1 := Block49408.hc1607301, hpExp := Block49408.hpExp607301, ht := by decide },
  { original := ⟨49556, by norm_num⟩, p := 607301, hp := Block49408.hp607301, r := 597453, t := 485974, hrt := by decide, hc1 := Block49408.hc1607301, hpExp := Block49408.hpExp607301, ht := by decide },
  { original := ⟨49557, by norm_num⟩, p := 607307, hp := Block49408.hp607307, r := 430063, t := 549143, hrt := by decide, hc1 := Block49408.hc1607307, hpExp := Block49408.hpExp607307, ht := by decide },
  { original := ⟨49558, by norm_num⟩, p := 607319, hp := Block49408.hp607319, r := 92624, t := 557744, hrt := by decide, hc1 := Block49408.hc1607319, hpExp := Block49408.hpExp607319, ht := by decide },
  { original := ⟨49559, by norm_num⟩, p := 607331, hp := Block49408.hp607331, r := 104167, t := 360621, hrt := by decide, hc1 := Block49408.hc1607331, hpExp := Block49408.hpExp607331, ht := by decide },
  { original := ⟨49560, by norm_num⟩, p := 607337, hp := Block49408.hp607337, r := 532512, t := 547309, hrt := by decide, hc1 := Block49408.hc1607337, hpExp := Block49408.hpExp607337, ht := by decide },
  { original := ⟨49561, by norm_num⟩, p := 607339, hp := Block49408.hp607339, r := 283814, t := 485163, hrt := by decide, hc1 := Block49408.hc1607339, hpExp := Block49408.hpExp607339, ht := by decide },
  { original := ⟨49562, by norm_num⟩, p := 607363, hp := Block49408.hp607363, r := 561457, t := 290560, hrt := by decide, hc1 := Block49408.hc1607363, hpExp := Block49408.hpExp607363, ht := by decide },
  { original := ⟨49563, by norm_num⟩, p := 607417, hp := Block49408.hp607417, r := 186524, t := 431447, hrt := by decide, hc1 := Block49408.hc1607417, hpExp := Block49408.hpExp607417, ht := by decide },
  { original := ⟨49564, by norm_num⟩, p := 607421, hp := Block49408.hp607421, r := 131225, t := 577720, hrt := by decide, hc1 := Block49408.hc1607421, hpExp := Block49408.hpExp607421, ht := by decide },
  { original := ⟨49565, by norm_num⟩, p := 607423, hp := Block49408.hp607423, r := 368338, t := 117507, hrt := by decide, hc1 := Block49408.hc1607423, hpExp := Block49408.hpExp607423, ht := by decide },
  { original := ⟨49566, by norm_num⟩, p := 607471, hp := Block49408.hp607471, r := 139816, t := 548152, hrt := by decide, hc1 := Block49408.hc1607471, hpExp := Block49408.hpExp607471, ht := by decide },
  { original := ⟨49567, by norm_num⟩, p := 607471, hp := Block49408.hp607471, r := 368659, t := 214764, hrt := by decide, hc1 := Block49408.hc1607471, hpExp := Block49408.hpExp607471, ht := by decide },
  { original := ⟨49568, by norm_num⟩, p := 607471, hp := Block49408.hp607471, r := 428756, t := 452026, hrt := by decide, hc1 := Block49408.hc1607471, hpExp := Block49408.hpExp607471, ht := by decide },
  { original := ⟨49569, by norm_num⟩, p := 607517, hp := Block49408.hp607517, r := 39579, t := 536892, hrt := by decide, hc1 := Block49408.hc1607517, hpExp := Block49408.hpExp607517, ht := by decide },
  { original := ⟨49570, by norm_num⟩, p := 607549, hp := Block49408.hp607549, r := 167437, t := 102455, hrt := by decide, hc1 := Block49408.hc1607549, hpExp := Block49408.hpExp607549, ht := by decide },
  { original := ⟨49571, by norm_num⟩, p := 607549, hp := Block49408.hp607549, r := 356339, t := 205033, hrt := by decide, hc1 := Block49408.hc1607549, hpExp := Block49408.hpExp607549, ht := by decide },
  { original := ⟨49572, by norm_num⟩, p := 607549, hp := Block49408.hp607549, r := 591205, t := 300061, hrt := by decide, hc1 := Block49408.hc1607549, hpExp := Block49408.hpExp607549, ht := by decide },
  { original := ⟨49573, by norm_num⟩, p := 607619, hp := Block49408.hp607619, r := 104268, t := 261037, hrt := by decide, hc1 := Block49408.hc1607619, hpExp := Block49408.hpExp607619, ht := by decide },
  { original := ⟨49574, by norm_num⟩, p := 607627, hp := Block49408.hp607627, r := 164295, t := 180607, hrt := by decide, hc1 := Block49408.hc1607627, hpExp := Block49408.hpExp607627, ht := by decide },
  { original := ⟨49575, by norm_num⟩, p := 607627, hp := Block49408.hp607627, r := 289291, t := 502749, hrt := by decide, hc1 := Block49408.hc1607627, hpExp := Block49408.hpExp607627, ht := by decide },
  { original := ⟨49576, by norm_num⟩, p := 607627, hp := Block49408.hp607627, r := 541455, t := 531898, hrt := by decide, hc1 := Block49408.hc1607627, hpExp := Block49408.hpExp607627, ht := by decide },
  { original := ⟨49577, by norm_num⟩, p := 607667, hp := Block49408.hp607667, r := 459319, t := 486306, hrt := by decide, hc1 := Block49408.hc1607667, hpExp := Block49408.hpExp607667, ht := by decide },
  { original := ⟨49578, by norm_num⟩, p := 607669, hp := Block49408.hp607669, r := 231076, t := 105617, hrt := by decide, hc1 := Block49408.hc1607669, hpExp := Block49408.hpExp607669, ht := by decide },
  { original := ⟨49579, by norm_num⟩, p := 607681, hp := Block49408.hp607681, r := 337320, t := 284121, hrt := by decide, hc1 := Block49408.hc1607681, hpExp := Block49408.hpExp607681, ht := by decide },
  { original := ⟨49580, by norm_num⟩, p := 607697, hp := Block49408.hp607697, r := 316916, t := 312761, hrt := by decide, hc1 := Block49408.hc1607697, hpExp := Block49408.hpExp607697, ht := by decide },
  { original := ⟨49581, by norm_num⟩, p := 607721, hp := Block49408.hp607721, r := 149002, t := 205923, hrt := by decide, hc1 := Block49408.hc1607721, hpExp := Block49408.hpExp607721, ht := by decide },
  { original := ⟨49582, by norm_num⟩, p := 607723, hp := Block49408.hp607723, r := 284648, t := 437535, hrt := by decide, hc1 := Block49408.hc1607723, hpExp := Block49408.hpExp607723, ht := by decide },
  { original := ⟨49583, by norm_num⟩, p := 607727, hp := Block49408.hp607727, r := 566791, t := 86328, hrt := by decide, hc1 := Block49408.hc1607727, hpExp := Block49408.hpExp607727, ht := by decide },
  { original := ⟨49584, by norm_num⟩, p := 607819, hp := Block49408.hp607819, r := 75481, t := 245597, hrt := by decide, hc1 := Block49408.hc1607819, hpExp := Block49408.hpExp607819, ht := by decide },
  { original := ⟨49585, by norm_num⟩, p := 607823, hp := Block49408.hp607823, r := 175386, t := 239060, hrt := by decide, hc1 := Block49408.hc1607823, hpExp := Block49408.hpExp607823, ht := by decide },
  { original := ⟨49586, by norm_num⟩, p := 607843, hp := Block49408.hp607843, r := 392447, t := 494246, hrt := by decide, hc1 := Block49408.hc1607843, hpExp := Block49408.hpExp607843, ht := by decide },
  { original := ⟨49587, by norm_num⟩, p := 607861, hp := Block49408.hp607861, r := 305176, t := 382894, hrt := by decide, hc1 := Block49408.hc1607861, hpExp := Block49408.hpExp607861, ht := by decide },
  { original := ⟨49588, by norm_num⟩, p := 607883, hp := Block49408.hp607883, r := 569188, t := 510258, hrt := by decide, hc1 := Block49408.hc1607883, hpExp := Block49408.hpExp607883, ht := by decide },
  { original := ⟨49589, by norm_num⟩, p := 607889, hp := Block49408.hp607889, r := 587628, t := 481932, hrt := by decide, hc1 := Block49408.hc1607889, hpExp := Block49408.hpExp607889, ht := by decide },
  { original := ⟨49590, by norm_num⟩, p := 607909, hp := Block49408.hp607909, r := 529974, t := 496827, hrt := by decide, hc1 := Block49408.hc1607909, hpExp := Block49408.hpExp607909, ht := by decide },
  { original := ⟨49591, by norm_num⟩, p := 607921, hp := Block49408.hp607921, r := 178923, t := 489432, hrt := by decide, hc1 := Block49408.hc1607921, hpExp := Block49408.hpExp607921, ht := by decide },
  { original := ⟨49592, by norm_num⟩, p := 607931, hp := Block49408.hp607931, r := 445751, t := 195554, hrt := by decide, hc1 := Block49408.hc1607931, hpExp := Block49408.hpExp607931, ht := by decide },
  { original := ⟨49593, by norm_num⟩, p := 607933, hp := Block49408.hp607933, r := 80524, t := 324237, hrt := by decide, hc1 := Block49408.hc1607933, hpExp := Block49408.hpExp607933, ht := by decide },
  { original := ⟨49594, by norm_num⟩, p := 607939, hp := Block49408.hp607939, r := 480204, t := 78184, hrt := by decide, hc1 := Block49408.hc1607939, hpExp := Block49408.hpExp607939, ht := by decide },
  { original := ⟨49595, by norm_num⟩, p := 607951, hp := Block49408.hp607951, r := 107408, t := 563097, hrt := by decide, hc1 := Block49408.hc1607951, hpExp := Block49408.hpExp607951, ht := by decide },
  { original := ⟨49596, by norm_num⟩, p := 607951, hp := Block49408.hp607951, r := 521257, t := 168328, hrt := by decide, hc1 := Block49408.hc1607951, hpExp := Block49408.hpExp607951, ht := by decide },
  { original := ⟨49597, by norm_num⟩, p := 607951, hp := Block49408.hp607951, r := 526568, t := 484477, hrt := by decide, hc1 := Block49408.hc1607951, hpExp := Block49408.hpExp607951, ht := by decide },
  { original := ⟨49598, by norm_num⟩, p := 607967, hp := Block49408.hp607967, r := 181713, t := 286212, hrt := by decide, hc1 := Block49408.hc1607967, hpExp := Block49408.hpExp607967, ht := by decide },
  { original := ⟨49599, by norm_num⟩, p := 607993, hp := Block49408.hp607993, r := 24053, t := 190384, hrt := by decide, hc1 := Block49408.hc1607993, hpExp := Block49408.hpExp607993, ht := by decide },
  { original := ⟨49600, by norm_num⟩, p := 608029, hp := Block49408.hp608029, r := 397211, t := 355685, hrt := by decide, hc1 := Block49408.hc1608029, hpExp := Block49408.hpExp608029, ht := by decide },
  { original := ⟨49601, by norm_num⟩, p := 608033, hp := Block49408.hp608033, r := 563444, t := 398441, hrt := by decide, hc1 := Block49408.hc1608033, hpExp := Block49408.hpExp608033, ht := by decide },
  { original := ⟨49602, by norm_num⟩, p := 608087, hp := Block49408.hp608087, r := 335018, t := 198656, hrt := by decide, hc1 := Block49408.hc1608087, hpExp := Block49408.hpExp608087, ht := by decide },
  { original := ⟨49603, by norm_num⟩, p := 608087, hp := Block49408.hp608087, r := 459691, t := 14465, hrt := by decide, hc1 := Block49408.hc1608087, hpExp := Block49408.hpExp608087, ht := by decide },
  { original := ⟨49604, by norm_num⟩, p := 608087, hp := Block49408.hp608087, r := 535355, t := 394966, hrt := by decide, hc1 := Block49408.hc1608087, hpExp := Block49408.hpExp608087, ht := by decide },
  { original := ⟨49605, by norm_num⟩, p := 608099, hp := Block49408.hp608099, r := 352854, t := 420871, hrt := by decide, hc1 := Block49408.hc1608099, hpExp := Block49408.hpExp608099, ht := by decide },
  { original := ⟨49606, by norm_num⟩, p := 608117, hp := Block49408.hp608117, r := 138013, t := 40527, hrt := by decide, hc1 := Block49408.hc1608117, hpExp := Block49408.hpExp608117, ht := by decide },
  { original := ⟨49607, by norm_num⟩, p := 608117, hp := Block49408.hp608117, r := 161742, t := 443813, hrt := by decide, hc1 := Block49408.hc1608117, hpExp := Block49408.hpExp608117, ht := by decide },
  { original := ⟨49608, by norm_num⟩, p := 608117, hp := Block49408.hp608117, r := 568792, t := 123777, hrt := by decide, hc1 := Block49408.hc1608117, hpExp := Block49408.hpExp608117, ht := by decide },
  { original := ⟨49609, by norm_num⟩, p := 608131, hp := Block49408.hp608131, r := 112919, t := 17493, hrt := by decide, hc1 := Block49408.hc1608131, hpExp := Block49408.hpExp608131, ht := by decide },
  { original := ⟨49610, by norm_num⟩, p := 608161, hp := Block49408.hp608161, r := 40349, t := 229328, hrt := by decide, hc1 := Block49408.hc1608161, hpExp := Block49408.hpExp608161, ht := by decide },
  { original := ⟨49611, by norm_num⟩, p := 608177, hp := Block49408.hp608177, r := 62682, t := 405161, hrt := by decide, hc1 := Block49408.hc1608177, hpExp := Block49408.hpExp608177, ht := by decide },
  { original := ⟨49612, by norm_num⟩, p := 608177, hp := Block49408.hp608177, r := 134791, t := 301584, hrt := by decide, hc1 := Block49408.hc1608177, hpExp := Block49408.hpExp608177, ht := by decide },
  { original := ⟨49613, by norm_num⟩, p := 608177, hp := Block49408.hp608177, r := 582836, t := 509609, hrt := by decide, hc1 := Block49408.hc1608177, hpExp := Block49408.hpExp608177, ht := by decide },
  { original := ⟨49614, by norm_num⟩, p := 608269, hp := Block49408.hp608269, r := 46235, t := 532045, hrt := by decide, hc1 := Block49408.hc1608269, hpExp := Block49408.hpExp608269, ht := by decide },
  { original := ⟨49615, by norm_num⟩, p := 608269, hp := Block49408.hp608269, r := 258284, t := 221740, hrt := by decide, hc1 := Block49408.hc1608269, hpExp := Block49408.hpExp608269, ht := by decide },
  { original := ⟨49616, by norm_num⟩, p := 608269, hp := Block49408.hp608269, r := 554638, t := 462753, hrt := by decide, hc1 := Block49408.hc1608269, hpExp := Block49408.hpExp608269, ht := by decide },
  { original := ⟨49617, by norm_num⟩, p := 608297, hp := Block49408.hp608297, r := 459374, t := 582320, hrt := by decide, hc1 := Block49408.hc1608297, hpExp := Block49408.hpExp608297, ht := by decide },
  { original := ⟨49618, by norm_num⟩, p := 608339, hp := Block49408.hp608339, r := 333498, t := 330734, hrt := by decide, hc1 := Block49408.hc1608339, hpExp := Block49408.hpExp608339, ht := by decide },
  { original := ⟨49619, by norm_num⟩, p := 608357, hp := Block49408.hp608357, r := 258375, t := 598938, hrt := by decide, hc1 := Block49408.hc1608357, hpExp := Block49408.hpExp608357, ht := by decide },
  { original := ⟨49620, by norm_num⟩, p := 608357, hp := Block49408.hp608357, r := 280235, t := 401084, hrt := by decide, hc1 := Block49408.hc1608357, hpExp := Block49408.hpExp608357, ht := by decide },
  { original := ⟨49621, by norm_num⟩, p := 608357, hp := Block49408.hp608357, r := 306050, t := 216692, hrt := by decide, hc1 := Block49408.hc1608357, hpExp := Block49408.hpExp608357, ht := by decide },
  { original := ⟨49622, by norm_num⟩, p := 608359, hp := Block49408.hp608359, r := 20911, t := 436296, hrt := by decide, hc1 := Block49408.hc1608359, hpExp := Block49408.hpExp608359, ht := by decide },
  { original := ⟨49623, by norm_num⟩, p := 608359, hp := Block49408.hp608359, r := 393949, t := 299409, hrt := by decide, hc1 := Block49408.hc1608359, hpExp := Block49408.hpExp608359, ht := by decide },
  { original := ⟨49624, by norm_num⟩, p := 608359, hp := Block49408.hp608359, r := 566180, t := 481013, hrt := by decide, hc1 := Block49408.hc1608359, hpExp := Block49408.hpExp608359, ht := by decide },
  { original := ⟨49625, by norm_num⟩, p := 608383, hp := Block49408.hp608383, r := 432603, t := 430604, hrt := by decide, hc1 := Block49408.hc1608383, hpExp := Block49408.hpExp608383, ht := by decide },
  { original := ⟨49626, by norm_num⟩, p := 608389, hp := Block49408.hp608389, r := 3621, t := 17059, hrt := by decide, hc1 := Block49408.hc1608389, hpExp := Block49408.hpExp608389, ht := by decide },
  { original := ⟨49627, by norm_num⟩, p := 608393, hp := Block49408.hp608393, r := 539258, t := 75082, hrt := by decide, hc1 := Block49408.hc1608393, hpExp := Block49408.hpExp608393, ht := by decide },
  { original := ⟨49628, by norm_num⟩, p := 608411, hp := Block49408.hp608411, r := 80093, t := 581760, hrt := by decide, hc1 := Block49408.hc1608411, hpExp := Block49408.hpExp608411, ht := by decide },
  { original := ⟨49629, by norm_num⟩, p := 608423, hp := Block49408.hp608423, r := 537988, t := 198856, hrt := by decide, hc1 := Block49408.hc1608423, hpExp := Block49408.hpExp608423, ht := by decide },
  { original := ⟨49630, by norm_num⟩, p := 608431, hp := Block49408.hp608431, r := 264141, t := 424345, hrt := by decide, hc1 := Block49408.hc1608431, hpExp := Block49408.hpExp608431, ht := by decide },
  { original := ⟨49631, by norm_num⟩, p := 608431, hp := Block49408.hp608431, r := 286273, t := 377167, hrt := by decide, hc1 := Block49408.hc1608431, hpExp := Block49408.hpExp608431, ht := by decide },
  { original := ⟨49632, by norm_num⟩, p := 608431, hp := Block49408.hp608431, r := 505940, t := 415350, hrt := by decide, hc1 := Block49408.hc1608431, hpExp := Block49408.hpExp608431, ht := by decide },
  { original := ⟨49633, by norm_num⟩, p := 608459, hp := Block49408.hp608459, r := 483081, t := 194677, hrt := by decide, hc1 := Block49408.hc1608459, hpExp := Block49408.hpExp608459, ht := by decide },
  { original := ⟨49634, by norm_num⟩, p := 608471, hp := Block49408.hp608471, r := 488461, t := 188864, hrt := by decide, hc1 := Block49408.hc1608471, hpExp := Block49408.hpExp608471, ht := by decide },
  { original := ⟨49635, by norm_num⟩, p := 608497, hp := Block49408.hp608497, r := 344636, t := 235660, hrt := by decide, hc1 := Block49408.hc1608497, hpExp := Block49408.hpExp608497, ht := by decide },
  { original := ⟨49636, by norm_num⟩, p := 608519, hp := Block49408.hp608519, r := 96773, t := 84475, hrt := by decide, hc1 := Block49408.hc1608519, hpExp := Block49408.hpExp608519, ht := by decide },
  { original := ⟨49637, by norm_num⟩, p := 608521, hp := Block49408.hp608521, r := 63076, t := 561318, hrt := by decide, hc1 := Block49408.hc1608521, hpExp := Block49408.hpExp608521, ht := by decide },
  { original := ⟨49638, by norm_num⟩, p := 608527, hp := Block49408.hp608527, r := 547731, t := 271341, hrt := by decide, hc1 := Block49408.hc1608527, hpExp := Block49408.hpExp608527, ht := by decide },
  { original := ⟨49639, by norm_num⟩, p := 608581, hp := Block49408.hp608581, r := 450374, t := 522248, hrt := by decide, hc1 := Block49408.hc1608581, hpExp := Block49408.hpExp608581, ht := by decide },
  { original := ⟨49640, by norm_num⟩, p := 608591, hp := Block49408.hp608591, r := 316441, t := 447128, hrt := by decide, hc1 := Block49408.hc1608591, hpExp := Block49408.hpExp608591, ht := by decide },
  { original := ⟨49641, by norm_num⟩, p := 608593, hp := Block49408.hp608593, r := 97044, t := 253922, hrt := by decide, hc1 := Block49408.hc1608593, hpExp := Block49408.hpExp608593, ht := by decide },
  { original := ⟨49642, by norm_num⟩, p := 608611, hp := Block49408.hp608611, r := 16908, t := 185574, hrt := by decide, hc1 := Block49408.hc1608611, hpExp := Block49408.hpExp608611, ht := by decide },
  { original := ⟨49643, by norm_num⟩, p := 608633, hp := Block49408.hp608633, r := 517442, t := 12086, hrt := by decide, hc1 := Block49408.hc1608633, hpExp := Block49408.hpExp608633, ht := by decide },
  { original := ⟨49644, by norm_num⟩, p := 608653, hp := Block49408.hp608653, r := 77923, t := 478205, hrt := by decide, hc1 := Block49408.hc1608653, hpExp := Block49408.hpExp608653, ht := by decide },
  { original := ⟨49645, by norm_num⟩, p := 608659, hp := Block49408.hp608659, r := 417719, t := 249995, hrt := by decide, hc1 := Block49408.hc1608659, hpExp := Block49408.hpExp608659, ht := by decide },
  { original := ⟨49646, by norm_num⟩, p := 608669, hp := Block49408.hp608669, r := 286386, t := 193910, hrt := by decide, hc1 := Block49408.hc1608669, hpExp := Block49408.hpExp608669, ht := by decide },
  { original := ⟨49647, by norm_num⟩, p := 608677, hp := Block49408.hp608677, r := 195628, t := 588184, hrt := by decide, hc1 := Block49408.hc1608677, hpExp := Block49408.hpExp608677, ht := by decide },
  { original := ⟨49648, by norm_num⟩, p := 608677, hp := Block49408.hp608677, r := 247437, t := 488165, hrt := by decide, hc1 := Block49408.hc1608677, hpExp := Block49408.hpExp608677, ht := by decide },
  { original := ⟨49649, by norm_num⟩, p := 608677, hp := Block49408.hp608677, r := 531899, t := 141005, hrt := by decide, hc1 := Block49408.hc1608677, hpExp := Block49408.hpExp608677, ht := by decide },
  { original := ⟨49650, by norm_num⟩, p := 608737, hp := Block49408.hp608737, r := 290957, t := 525404, hrt := by decide, hc1 := Block49408.hc1608737, hpExp := Block49408.hpExp608737, ht := by decide },
  { original := ⟨49651, by norm_num⟩, p := 608737, hp := Block49408.hp608737, r := 391831, t := 394872, hrt := by decide, hc1 := Block49408.hc1608737, hpExp := Block49408.hpExp608737, ht := by decide },
  { original := ⟨49652, by norm_num⟩, p := 608737, hp := Block49408.hp608737, r := 427878, t := 297198, hrt := by decide, hc1 := Block49408.hc1608737, hpExp := Block49408.hpExp608737, ht := by decide },
  { original := ⟨49653, by norm_num⟩, p := 608759, hp := Block49408.hp608759, r := 56654, t := 174688, hrt := by decide, hc1 := Block49408.hc1608759, hpExp := Block49408.hpExp608759, ht := by decide },
  { original := ⟨49654, by norm_num⟩, p := 608767, hp := Block49408.hp608767, r := 356338, t := 88597, hrt := by decide, hc1 := Block49408.hc1608767, hpExp := Block49408.hpExp608767, ht := by decide },
  { original := ⟨49655, by norm_num⟩, p := 608819, hp := Block49408.hp608819, r := 130996, t := 580755, hrt := by decide, hc1 := Block49408.hc1608819, hpExp := Block49408.hpExp608819, ht := by decide },
  { original := ⟨49656, by norm_num⟩, p := 608843, hp := Block49408.hp608843, r := 70482, t := 269042, hrt := by decide, hc1 := Block49408.hc1608843, hpExp := Block49408.hpExp608843, ht := by decide },
  { original := ⟨49657, by norm_num⟩, p := 608843, hp := Block49408.hp608843, r := 283353, t := 529939, hrt := by decide, hc1 := Block49408.hc1608843, hpExp := Block49408.hpExp608843, ht := by decide },
  { original := ⟨49658, by norm_num⟩, p := 608843, hp := Block49408.hp608843, r := 285220, t := 418705, hrt := by decide, hc1 := Block49408.hc1608843, hpExp := Block49408.hpExp608843, ht := by decide },
  { original := ⟨49659, by norm_num⟩, p := 608851, hp := Block49408.hp608851, r := 461196, t := 568705, hrt := by decide, hc1 := Block49408.hc1608851, hpExp := Block49408.hpExp608851, ht := by decide },
  { original := ⟨49660, by norm_num⟩, p := 608857, hp := Block49408.hp608857, r := 51518, t := 557523, hrt := by decide, hc1 := Block49408.hc1608857, hpExp := Block49408.hpExp608857, ht := by decide },
  { original := ⟨49661, by norm_num⟩, p := 608863, hp := Block49408.hp608863, r := 245051, t := 435352, hrt := by decide, hc1 := Block49408.hc1608863, hpExp := Block49408.hpExp608863, ht := by decide },
  { original := ⟨49662, by norm_num⟩, p := 608897, hp := Block49408.hp608897, r := 54935, t := 109477, hrt := by decide, hc1 := Block49408.hc1608897, hpExp := Block49408.hpExp608897, ht := by decide },
  { original := ⟨49663, by norm_num⟩, p := 608897, hp := Block49408.hp608897, r := 467613, t := 281390, hrt := by decide, hc1 := Block49408.hc1608897, hpExp := Block49408.hpExp608897, ht := by decide },
  { original := ⟨49664, by norm_num⟩, p := 608897, hp := Block49408.hp608897, r := 604978, t := 218030, hrt := by decide, hc1 := Block49408.hc1608897, hpExp := Block49408.hpExp608897, ht := by decide },
  { original := ⟨49665, by norm_num⟩, p := 608899, hp := Block49408.hp608899, r := 80678, t := 272967, hrt := by decide, hc1 := Block49408.hc1608899, hpExp := Block49408.hpExp608899, ht := by decide },
  { original := ⟨49666, by norm_num⟩, p := 608899, hp := Block49408.hp608899, r := 236824, t := 575184, hrt := by decide, hc1 := Block49408.hc1608899, hpExp := Block49408.hpExp608899, ht := by decide },
  { original := ⟨49667, by norm_num⟩, p := 608899, hp := Block49408.hp608899, r := 464534, t := 369647, hrt := by decide, hc1 := Block49408.hc1608899, hpExp := Block49408.hpExp608899, ht := by decide },
  { original := ⟨49668, by norm_num⟩, p := 608953, hp := Block49408.hp608953, r := 281730, t := 114430, hrt := by decide, hc1 := Block49408.hc1608953, hpExp := Block49408.hpExp608953, ht := by decide },
  { original := ⟨49669, by norm_num⟩, p := 608977, hp := Block49408.hp608977, r := 26205, t := 136161, hrt := by decide, hc1 := Block49408.hc1608977, hpExp := Block49408.hpExp608977, ht := by decide },
  { original := ⟨49670, by norm_num⟩, p := 608987, hp := Block49408.hp608987, r := 3812, t := 553614, hrt := by decide, hc1 := Block49408.hc1608987, hpExp := Block49408.hpExp608987, ht := by decide },
  { original := ⟨49671, by norm_num⟩, p := 608987, hp := Block49408.hp608987, r := 80569, t := 287884, hrt := by decide, hc1 := Block49408.hc1608987, hpExp := Block49408.hpExp608987, ht := by decide },
  { original := ⟨49672, by norm_num⟩, p := 608987, hp := Block49408.hp608987, r := 333775, t := 376476, hrt := by decide, hc1 := Block49408.hc1608987, hpExp := Block49408.hpExp608987, ht := by decide },
  { original := ⟨49673, by norm_num⟩, p := 609043, hp := Block49408.hp609043, r := 88219, t := 189008, hrt := by decide, hc1 := Block49408.hc1609043, hpExp := Block49408.hpExp609043, ht := by decide },
  { original := ⟨49674, by norm_num⟩, p := 609067, hp := Block49408.hp609067, r := 139837, t := 208284, hrt := by decide, hc1 := Block49408.hc1609067, hpExp := Block49408.hpExp609067, ht := by decide },
  { original := ⟨49675, by norm_num⟩, p := 609071, hp := Block49408.hp609071, r := 402819, t := 92826, hrt := by decide, hc1 := Block49408.hc1609071, hpExp := Block49408.hpExp609071, ht := by decide },
  { original := ⟨49676, by norm_num⟩, p := 609079, hp := Block49408.hp609079, r := 387631, t := 294722, hrt := by decide, hc1 := Block49408.hc1609079, hpExp := Block49408.hpExp609079, ht := by decide },
  { original := ⟨49677, by norm_num⟩, p := 609079, hp := Block49408.hp609079, r := 395277, t := 39997, hrt := by decide, hc1 := Block49408.hc1609079, hpExp := Block49408.hpExp609079, ht := by decide },
  { original := ⟨49678, by norm_num⟩, p := 609079, hp := Block49408.hp609079, r := 429458, t := 274360, hrt := by decide, hc1 := Block49408.hc1609079, hpExp := Block49408.hpExp609079, ht := by decide },
  { original := ⟨49679, by norm_num⟩, p := 609107, hp := Block49408.hp609107, r := 165485, t := 274727, hrt := by decide, hc1 := Block49408.hc1609107, hpExp := Block49408.hpExp609107, ht := by decide },
  { original := ⟨49680, by norm_num⟩, p := 609107, hp := Block49408.hp609107, r := 207353, t := 196074, hrt := by decide, hc1 := Block49408.hc1609107, hpExp := Block49408.hpExp609107, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime49408 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert49408 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert49408_original : CertSeq 49408 cert49408 := by intro i; fin_cases i <;> rfl

theorem cert49408_rawRoot (i : Fin 256) : rawEval (cert49408 i).p (cert49408 i).r = 0 := by
  exact cert_rawRoot (cert49408 i)

@[simp] theorem prime49408_absNorm (i : Fin 256) :
    (prime49408 i).asIdeal.absNorm = (cert49408 i).p := by
  simp [prime49408]

@[simp] theorem prime49408_inertiaDeg (i : Fin 256) :
    (prime49408 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime49408]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert49408_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert49408_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime49408_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime49408_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
