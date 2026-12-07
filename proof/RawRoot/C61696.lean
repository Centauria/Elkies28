import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block61696
theorem hp773093 : Nat.Prime 773093 := by norm_num
theorem hc1773093 : (K28Cubic.c1 : ZMod 773093) ≠ 0 := by decide
theorem hpExp773093 : ¬ 773093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 773093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp773117 : Nat.Prime 773117 := by norm_num
theorem hc1773117 : (K28Cubic.c1 : ZMod 773117) ≠ 0 := by decide
theorem hpExp773117 : ¬ 773117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 773117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp773159 : Nat.Prime 773159 := by norm_num
theorem hc1773159 : (K28Cubic.c1 : ZMod 773159) ≠ 0 := by decide
theorem hpExp773159 : ¬ 773159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 773159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp773207 : Nat.Prime 773207 := by norm_num
theorem hc1773207 : (K28Cubic.c1 : ZMod 773207) ≠ 0 := by decide
theorem hpExp773207 : ¬ 773207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 773207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp773231 : Nat.Prime 773231 := by norm_num
theorem hc1773231 : (K28Cubic.c1 : ZMod 773231) ≠ 0 := by decide
theorem hpExp773231 : ¬ 773231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 773231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp773239 : Nat.Prime 773239 := by norm_num
theorem hc1773239 : (K28Cubic.c1 : ZMod 773239) ≠ 0 := by decide
theorem hpExp773239 : ¬ 773239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 773239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp773249 : Nat.Prime 773249 := by norm_num
theorem hc1773249 : (K28Cubic.c1 : ZMod 773249) ≠ 0 := by decide
theorem hpExp773249 : ¬ 773249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 773249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp773251 : Nat.Prime 773251 := by norm_num
theorem hc1773251 : (K28Cubic.c1 : ZMod 773251) ≠ 0 := by decide
theorem hpExp773251 : ¬ 773251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 773251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp773273 : Nat.Prime 773273 := by norm_num
theorem hc1773273 : (K28Cubic.c1 : ZMod 773273) ≠ 0 := by decide
theorem hpExp773273 : ¬ 773273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 773273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp773317 : Nat.Prime 773317 := by norm_num
theorem hc1773317 : (K28Cubic.c1 : ZMod 773317) ≠ 0 := by decide
theorem hpExp773317 : ¬ 773317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 773317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp773341 : Nat.Prime 773341 := by norm_num
theorem hc1773341 : (K28Cubic.c1 : ZMod 773341) ≠ 0 := by decide
theorem hpExp773341 : ¬ 773341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 773341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp773363 : Nat.Prime 773363 := by norm_num
theorem hc1773363 : (K28Cubic.c1 : ZMod 773363) ≠ 0 := by decide
theorem hpExp773363 : ¬ 773363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 773363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp773371 : Nat.Prime 773371 := by norm_num
theorem hc1773371 : (K28Cubic.c1 : ZMod 773371) ≠ 0 := by decide
theorem hpExp773371 : ¬ 773371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 773371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp773393 : Nat.Prime 773393 := by norm_num
theorem hc1773393 : (K28Cubic.c1 : ZMod 773393) ≠ 0 := by decide
theorem hpExp773393 : ¬ 773393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 773393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp773407 : Nat.Prime 773407 := by norm_num
theorem hc1773407 : (K28Cubic.c1 : ZMod 773407) ≠ 0 := by decide
theorem hpExp773407 : ¬ 773407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 773407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp773417 : Nat.Prime 773417 := by norm_num
theorem hc1773417 : (K28Cubic.c1 : ZMod 773417) ≠ 0 := by decide
theorem hpExp773417 : ¬ 773417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 773417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp773453 : Nat.Prime 773453 := by norm_num
theorem hc1773453 : (K28Cubic.c1 : ZMod 773453) ≠ 0 := by decide
theorem hpExp773453 : ¬ 773453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 773453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp773473 : Nat.Prime 773473 := by norm_num
theorem hc1773473 : (K28Cubic.c1 : ZMod 773473) ≠ 0 := by decide
theorem hpExp773473 : ¬ 773473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 773473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp773497 : Nat.Prime 773497 := by norm_num
theorem hc1773497 : (K28Cubic.c1 : ZMod 773497) ≠ 0 := by decide
theorem hpExp773497 : ¬ 773497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 773497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp773533 : Nat.Prime 773533 := by norm_num
theorem hc1773533 : (K28Cubic.c1 : ZMod 773533) ≠ 0 := by decide
theorem hpExp773533 : ¬ 773533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 773533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp773561 : Nat.Prime 773561 := by norm_num
theorem hc1773561 : (K28Cubic.c1 : ZMod 773561) ≠ 0 := by decide
theorem hpExp773561 : ¬ 773561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 773561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp773569 : Nat.Prime 773569 := by norm_num
theorem hc1773569 : (K28Cubic.c1 : ZMod 773569) ≠ 0 := by decide
theorem hpExp773569 : ¬ 773569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 773569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp773579 : Nat.Prime 773579 := by norm_num
theorem hc1773579 : (K28Cubic.c1 : ZMod 773579) ≠ 0 := by decide
theorem hpExp773579 : ¬ 773579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 773579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp773599 : Nat.Prime 773599 := by norm_num
theorem hc1773599 : (K28Cubic.c1 : ZMod 773599) ≠ 0 := by decide
theorem hpExp773599 : ¬ 773599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 773599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp773603 : Nat.Prime 773603 := by norm_num
theorem hc1773603 : (K28Cubic.c1 : ZMod 773603) ≠ 0 := by decide
theorem hpExp773603 : ¬ 773603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 773603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp773609 : Nat.Prime 773609 := by norm_num
theorem hc1773609 : (K28Cubic.c1 : ZMod 773609) ≠ 0 := by decide
theorem hpExp773609 : ¬ 773609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 773609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp773611 : Nat.Prime 773611 := by norm_num
theorem hc1773611 : (K28Cubic.c1 : ZMod 773611) ≠ 0 := by decide
theorem hpExp773611 : ¬ 773611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 773611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp773657 : Nat.Prime 773657 := by norm_num
theorem hc1773657 : (K28Cubic.c1 : ZMod 773657) ≠ 0 := by decide
theorem hpExp773657 : ¬ 773657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 773657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp773659 : Nat.Prime 773659 := by norm_num
theorem hc1773659 : (K28Cubic.c1 : ZMod 773659) ≠ 0 := by decide
theorem hpExp773659 : ¬ 773659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 773659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp773683 : Nat.Prime 773683 := by norm_num
theorem hc1773683 : (K28Cubic.c1 : ZMod 773683) ≠ 0 := by decide
theorem hpExp773683 : ¬ 773683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 773683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp773713 : Nat.Prime 773713 := by norm_num
theorem hc1773713 : (K28Cubic.c1 : ZMod 773713) ≠ 0 := by decide
theorem hpExp773713 : ¬ 773713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 773713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp773719 : Nat.Prime 773719 := by norm_num
theorem hc1773719 : (K28Cubic.c1 : ZMod 773719) ≠ 0 := by decide
theorem hpExp773719 : ¬ 773719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 773719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp773723 : Nat.Prime 773723 := by norm_num
theorem hc1773723 : (K28Cubic.c1 : ZMod 773723) ≠ 0 := by decide
theorem hpExp773723 : ¬ 773723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 773723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp773767 : Nat.Prime 773767 := by norm_num
theorem hc1773767 : (K28Cubic.c1 : ZMod 773767) ≠ 0 := by decide
theorem hpExp773767 : ¬ 773767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 773767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp773779 : Nat.Prime 773779 := by norm_num
theorem hc1773779 : (K28Cubic.c1 : ZMod 773779) ≠ 0 := by decide
theorem hpExp773779 : ¬ 773779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 773779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp773837 : Nat.Prime 773837 := by norm_num
theorem hc1773837 : (K28Cubic.c1 : ZMod 773837) ≠ 0 := by decide
theorem hpExp773837 : ¬ 773837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 773837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp773863 : Nat.Prime 773863 := by norm_num
theorem hc1773863 : (K28Cubic.c1 : ZMod 773863) ≠ 0 := by decide
theorem hpExp773863 : ¬ 773863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 773863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp773879 : Nat.Prime 773879 := by norm_num
theorem hc1773879 : (K28Cubic.c1 : ZMod 773879) ≠ 0 := by decide
theorem hpExp773879 : ¬ 773879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 773879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp773897 : Nat.Prime 773897 := by norm_num
theorem hc1773897 : (K28Cubic.c1 : ZMod 773897) ≠ 0 := by decide
theorem hpExp773897 : ¬ 773897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 773897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp773909 : Nat.Prime 773909 := by norm_num
theorem hc1773909 : (K28Cubic.c1 : ZMod 773909) ≠ 0 := by decide
theorem hpExp773909 : ¬ 773909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 773909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp773933 : Nat.Prime 773933 := by norm_num
theorem hc1773933 : (K28Cubic.c1 : ZMod 773933) ≠ 0 := by decide
theorem hpExp773933 : ¬ 773933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 773933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp773953 : Nat.Prime 773953 := by norm_num
theorem hc1773953 : (K28Cubic.c1 : ZMod 773953) ≠ 0 := by decide
theorem hpExp773953 : ¬ 773953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 773953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp773987 : Nat.Prime 773987 := by norm_num
theorem hc1773987 : (K28Cubic.c1 : ZMod 773987) ≠ 0 := by decide
theorem hpExp773987 : ¬ 773987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 773987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp773989 : Nat.Prime 773989 := by norm_num
theorem hc1773989 : (K28Cubic.c1 : ZMod 773989) ≠ 0 := by decide
theorem hpExp773989 : ¬ 773989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 773989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp773999 : Nat.Prime 773999 := by norm_num
theorem hc1773999 : (K28Cubic.c1 : ZMod 773999) ≠ 0 := by decide
theorem hpExp773999 : ¬ 773999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 773999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp774017 : Nat.Prime 774017 := by norm_num
theorem hc1774017 : (K28Cubic.c1 : ZMod 774017) ≠ 0 := by decide
theorem hpExp774017 : ¬ 774017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 774017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp774047 : Nat.Prime 774047 := by norm_num
theorem hc1774047 : (K28Cubic.c1 : ZMod 774047) ≠ 0 := by decide
theorem hpExp774047 : ¬ 774047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 774047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp774071 : Nat.Prime 774071 := by norm_num
theorem hc1774071 : (K28Cubic.c1 : ZMod 774071) ≠ 0 := by decide
theorem hpExp774071 : ¬ 774071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 774071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp774083 : Nat.Prime 774083 := by norm_num
theorem hc1774083 : (K28Cubic.c1 : ZMod 774083) ≠ 0 := by decide
theorem hpExp774083 : ¬ 774083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 774083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp774131 : Nat.Prime 774131 := by norm_num
theorem hc1774131 : (K28Cubic.c1 : ZMod 774131) ≠ 0 := by decide
theorem hpExp774131 : ¬ 774131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 774131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp774133 : Nat.Prime 774133 := by norm_num
theorem hc1774133 : (K28Cubic.c1 : ZMod 774133) ≠ 0 := by decide
theorem hpExp774133 : ¬ 774133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 774133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp774173 : Nat.Prime 774173 := by norm_num
theorem hc1774173 : (K28Cubic.c1 : ZMod 774173) ≠ 0 := by decide
theorem hpExp774173 : ¬ 774173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 774173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp774181 : Nat.Prime 774181 := by norm_num
theorem hc1774181 : (K28Cubic.c1 : ZMod 774181) ≠ 0 := by decide
theorem hpExp774181 : ¬ 774181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 774181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp774199 : Nat.Prime 774199 := by norm_num
theorem hc1774199 : (K28Cubic.c1 : ZMod 774199) ≠ 0 := by decide
theorem hpExp774199 : ¬ 774199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 774199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp774217 : Nat.Prime 774217 := by norm_num
theorem hc1774217 : (K28Cubic.c1 : ZMod 774217) ≠ 0 := by decide
theorem hpExp774217 : ¬ 774217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 774217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp774223 : Nat.Prime 774223 := by norm_num
theorem hc1774223 : (K28Cubic.c1 : ZMod 774223) ≠ 0 := by decide
theorem hpExp774223 : ¬ 774223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 774223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp774229 : Nat.Prime 774229 := by norm_num
theorem hc1774229 : (K28Cubic.c1 : ZMod 774229) ≠ 0 := by decide
theorem hpExp774229 : ¬ 774229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 774229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp774239 : Nat.Prime 774239 := by norm_num
theorem hc1774239 : (K28Cubic.c1 : ZMod 774239) ≠ 0 := by decide
theorem hpExp774239 : ¬ 774239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 774239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp774283 : Nat.Prime 774283 := by norm_num
theorem hc1774283 : (K28Cubic.c1 : ZMod 774283) ≠ 0 := by decide
theorem hpExp774283 : ¬ 774283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 774283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp774313 : Nat.Prime 774313 := by norm_num
theorem hc1774313 : (K28Cubic.c1 : ZMod 774313) ≠ 0 := by decide
theorem hpExp774313 : ¬ 774313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 774313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp774317 : Nat.Prime 774317 := by norm_num
theorem hc1774317 : (K28Cubic.c1 : ZMod 774317) ≠ 0 := by decide
theorem hpExp774317 : ¬ 774317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 774317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp774337 : Nat.Prime 774337 := by norm_num
theorem hc1774337 : (K28Cubic.c1 : ZMod 774337) ≠ 0 := by decide
theorem hpExp774337 : ¬ 774337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 774337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp774343 : Nat.Prime 774343 := by norm_num
theorem hc1774343 : (K28Cubic.c1 : ZMod 774343) ≠ 0 := by decide
theorem hpExp774343 : ¬ 774343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 774343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp774377 : Nat.Prime 774377 := by norm_num
theorem hc1774377 : (K28Cubic.c1 : ZMod 774377) ≠ 0 := by decide
theorem hpExp774377 : ¬ 774377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 774377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp774427 : Nat.Prime 774427 := by norm_num
theorem hc1774427 : (K28Cubic.c1 : ZMod 774427) ≠ 0 := by decide
theorem hpExp774427 : ¬ 774427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 774427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp774439 : Nat.Prime 774439 := by norm_num
theorem hc1774439 : (K28Cubic.c1 : ZMod 774439) ≠ 0 := by decide
theorem hpExp774439 : ¬ 774439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 774439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp774463 : Nat.Prime 774463 := by norm_num
theorem hc1774463 : (K28Cubic.c1 : ZMod 774463) ≠ 0 := by decide
theorem hpExp774463 : ¬ 774463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 774463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp774467 : Nat.Prime 774467 := by norm_num
theorem hc1774467 : (K28Cubic.c1 : ZMod 774467) ≠ 0 := by decide
theorem hpExp774467 : ¬ 774467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 774467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp774491 : Nat.Prime 774491 := by norm_num
theorem hc1774491 : (K28Cubic.c1 : ZMod 774491) ≠ 0 := by decide
theorem hpExp774491 : ¬ 774491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 774491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp774511 : Nat.Prime 774511 := by norm_num
theorem hc1774511 : (K28Cubic.c1 : ZMod 774511) ≠ 0 := by decide
theorem hpExp774511 : ¬ 774511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 774511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp774523 : Nat.Prime 774523 := by norm_num
theorem hc1774523 : (K28Cubic.c1 : ZMod 774523) ≠ 0 := by decide
theorem hpExp774523 : ¬ 774523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 774523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp774551 : Nat.Prime 774551 := by norm_num
theorem hc1774551 : (K28Cubic.c1 : ZMod 774551) ≠ 0 := by decide
theorem hpExp774551 : ¬ 774551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 774551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp774577 : Nat.Prime 774577 := by norm_num
theorem hc1774577 : (K28Cubic.c1 : ZMod 774577) ≠ 0 := by decide
theorem hpExp774577 : ¬ 774577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 774577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp774583 : Nat.Prime 774583 := by norm_num
theorem hc1774583 : (K28Cubic.c1 : ZMod 774583) ≠ 0 := by decide
theorem hpExp774583 : ¬ 774583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 774583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp774589 : Nat.Prime 774589 := by norm_num
theorem hc1774589 : (K28Cubic.c1 : ZMod 774589) ≠ 0 := by decide
theorem hpExp774589 : ¬ 774589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 774589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp774593 : Nat.Prime 774593 := by norm_num
theorem hc1774593 : (K28Cubic.c1 : ZMod 774593) ≠ 0 := by decide
theorem hpExp774593 : ¬ 774593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 774593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp774629 : Nat.Prime 774629 := by norm_num
theorem hc1774629 : (K28Cubic.c1 : ZMod 774629) ≠ 0 := by decide
theorem hpExp774629 : ¬ 774629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 774629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp774643 : Nat.Prime 774643 := by norm_num
theorem hc1774643 : (K28Cubic.c1 : ZMod 774643) ≠ 0 := by decide
theorem hpExp774643 : ¬ 774643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 774643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp774661 : Nat.Prime 774661 := by norm_num
theorem hc1774661 : (K28Cubic.c1 : ZMod 774661) ≠ 0 := by decide
theorem hpExp774661 : ¬ 774661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 774661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp774667 : Nat.Prime 774667 := by norm_num
theorem hc1774667 : (K28Cubic.c1 : ZMod 774667) ≠ 0 := by decide
theorem hpExp774667 : ¬ 774667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 774667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp774691 : Nat.Prime 774691 := by norm_num
theorem hc1774691 : (K28Cubic.c1 : ZMod 774691) ≠ 0 := by decide
theorem hpExp774691 : ¬ 774691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 774691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp774703 : Nat.Prime 774703 := by norm_num
theorem hc1774703 : (K28Cubic.c1 : ZMod 774703) ≠ 0 := by decide
theorem hpExp774703 : ¬ 774703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 774703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp774733 : Nat.Prime 774733 := by norm_num
theorem hc1774733 : (K28Cubic.c1 : ZMod 774733) ≠ 0 := by decide
theorem hpExp774733 : ¬ 774733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 774733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp774791 : Nat.Prime 774791 := by norm_num
theorem hc1774791 : (K28Cubic.c1 : ZMod 774791) ≠ 0 := by decide
theorem hpExp774791 : ¬ 774791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 774791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp774797 : Nat.Prime 774797 := by norm_num
theorem hc1774797 : (K28Cubic.c1 : ZMod 774797) ≠ 0 := by decide
theorem hpExp774797 : ¬ 774797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 774797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp774833 : Nat.Prime 774833 := by norm_num
theorem hc1774833 : (K28Cubic.c1 : ZMod 774833) ≠ 0 := by decide
theorem hpExp774833 : ¬ 774833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 774833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp774857 : Nat.Prime 774857 := by norm_num
theorem hc1774857 : (K28Cubic.c1 : ZMod 774857) ≠ 0 := by decide
theorem hpExp774857 : ¬ 774857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 774857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp774863 : Nat.Prime 774863 := by norm_num
theorem hc1774863 : (K28Cubic.c1 : ZMod 774863) ≠ 0 := by decide
theorem hpExp774863 : ¬ 774863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 774863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp774901 : Nat.Prime 774901 := by norm_num
theorem hc1774901 : (K28Cubic.c1 : ZMod 774901) ≠ 0 := by decide
theorem hpExp774901 : ¬ 774901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 774901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp774919 : Nat.Prime 774919 := by norm_num
theorem hc1774919 : (K28Cubic.c1 : ZMod 774919) ≠ 0 := by decide
theorem hpExp774919 : ¬ 774919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 774919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp774929 : Nat.Prime 774929 := by norm_num
theorem hc1774929 : (K28Cubic.c1 : ZMod 774929) ≠ 0 := by decide
theorem hpExp774929 : ¬ 774929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 774929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp774931 : Nat.Prime 774931 := by norm_num
theorem hc1774931 : (K28Cubic.c1 : ZMod 774931) ≠ 0 := by decide
theorem hpExp774931 : ¬ 774931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 774931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp774959 : Nat.Prime 774959 := by norm_num
theorem hc1774959 : (K28Cubic.c1 : ZMod 774959) ≠ 0 := by decide
theorem hpExp774959 : ¬ 774959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 774959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp774997 : Nat.Prime 774997 := by norm_num
theorem hc1774997 : (K28Cubic.c1 : ZMod 774997) ≠ 0 := by decide
theorem hpExp774997 : ¬ 774997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 774997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp775007 : Nat.Prime 775007 := by norm_num
theorem hc1775007 : (K28Cubic.c1 : ZMod 775007) ≠ 0 := by decide
theorem hpExp775007 : ¬ 775007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 775007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp775057 : Nat.Prime 775057 := by norm_num
theorem hc1775057 : (K28Cubic.c1 : ZMod 775057) ≠ 0 := by decide
theorem hpExp775057 : ¬ 775057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 775057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp775079 : Nat.Prime 775079 := by norm_num
theorem hc1775079 : (K28Cubic.c1 : ZMod 775079) ≠ 0 := by decide
theorem hpExp775079 : ¬ 775079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 775079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp775091 : Nat.Prime 775091 := by norm_num
theorem hc1775091 : (K28Cubic.c1 : ZMod 775091) ≠ 0 := by decide
theorem hpExp775091 : ¬ 775091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 775091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp775097 : Nat.Prime 775097 := by norm_num
theorem hc1775097 : (K28Cubic.c1 : ZMod 775097) ≠ 0 := by decide
theorem hpExp775097 : ¬ 775097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 775097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp775121 : Nat.Prime 775121 := by norm_num
theorem hc1775121 : (K28Cubic.c1 : ZMod 775121) ≠ 0 := by decide
theorem hpExp775121 : ¬ 775121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 775121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp775147 : Nat.Prime 775147 := by norm_num
theorem hc1775147 : (K28Cubic.c1 : ZMod 775147) ≠ 0 := by decide
theorem hpExp775147 : ¬ 775147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 775147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp775157 : Nat.Prime 775157 := by norm_num
theorem hc1775157 : (K28Cubic.c1 : ZMod 775157) ≠ 0 := by decide
theorem hpExp775157 : ¬ 775157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 775157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp775163 : Nat.Prime 775163 := by norm_num
theorem hc1775163 : (K28Cubic.c1 : ZMod 775163) ≠ 0 := by decide
theorem hpExp775163 : ¬ 775163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 775163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp775189 : Nat.Prime 775189 := by norm_num
theorem hc1775189 : (K28Cubic.c1 : ZMod 775189) ≠ 0 := by decide
theorem hpExp775189 : ¬ 775189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 775189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp775241 : Nat.Prime 775241 := by norm_num
theorem hc1775241 : (K28Cubic.c1 : ZMod 775241) ≠ 0 := by decide
theorem hpExp775241 : ¬ 775241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 775241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp775259 : Nat.Prime 775259 := by norm_num
theorem hc1775259 : (K28Cubic.c1 : ZMod 775259) ≠ 0 := by decide
theorem hpExp775259 : ¬ 775259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 775259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp775273 : Nat.Prime 775273 := by norm_num
theorem hc1775273 : (K28Cubic.c1 : ZMod 775273) ≠ 0 := by decide
theorem hpExp775273 : ¬ 775273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 775273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp775309 : Nat.Prime 775309 := by norm_num
theorem hc1775309 : (K28Cubic.c1 : ZMod 775309) ≠ 0 := by decide
theorem hpExp775309 : ¬ 775309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 775309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp775343 : Nat.Prime 775343 := by norm_num
theorem hc1775343 : (K28Cubic.c1 : ZMod 775343) ≠ 0 := by decide
theorem hpExp775343 : ¬ 775343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 775343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp775349 : Nat.Prime 775349 := by norm_num
theorem hc1775349 : (K28Cubic.c1 : ZMod 775349) ≠ 0 := by decide
theorem hpExp775349 : ¬ 775349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 775349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp775361 : Nat.Prime 775361 := by norm_num
theorem hc1775361 : (K28Cubic.c1 : ZMod 775361) ≠ 0 := by decide
theorem hpExp775361 : ¬ 775361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 775361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp775363 : Nat.Prime 775363 := by norm_num
theorem hc1775363 : (K28Cubic.c1 : ZMod 775363) ≠ 0 := by decide
theorem hpExp775363 : ¬ 775363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 775363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp775367 : Nat.Prime 775367 := by norm_num
theorem hc1775367 : (K28Cubic.c1 : ZMod 775367) ≠ 0 := by decide
theorem hpExp775367 : ¬ 775367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 775367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp775393 : Nat.Prime 775393 := by norm_num
theorem hc1775393 : (K28Cubic.c1 : ZMod 775393) ≠ 0 := by decide
theorem hpExp775393 : ¬ 775393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 775393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp775417 : Nat.Prime 775417 := by norm_num
theorem hc1775417 : (K28Cubic.c1 : ZMod 775417) ≠ 0 := by decide
theorem hpExp775417 : ¬ 775417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 775417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp775441 : Nat.Prime 775441 := by norm_num
theorem hc1775441 : (K28Cubic.c1 : ZMod 775441) ≠ 0 := by decide
theorem hpExp775441 : ¬ 775441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 775441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp775451 : Nat.Prime 775451 := by norm_num
theorem hc1775451 : (K28Cubic.c1 : ZMod 775451) ≠ 0 := by decide
theorem hpExp775451 : ¬ 775451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 775451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp775507 : Nat.Prime 775507 := by norm_num
theorem hc1775507 : (K28Cubic.c1 : ZMod 775507) ≠ 0 := by decide
theorem hpExp775507 : ¬ 775507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 775507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp775513 : Nat.Prime 775513 := by norm_num
theorem hc1775513 : (K28Cubic.c1 : ZMod 775513) ≠ 0 := by decide
theorem hpExp775513 : ¬ 775513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 775513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp775517 : Nat.Prime 775517 := by norm_num
theorem hc1775517 : (K28Cubic.c1 : ZMod 775517) ≠ 0 := by decide
theorem hpExp775517 : ¬ 775517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 775517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp775531 : Nat.Prime 775531 := by norm_num
theorem hc1775531 : (K28Cubic.c1 : ZMod 775531) ≠ 0 := by decide
theorem hpExp775531 : ¬ 775531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 775531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp775573 : Nat.Prime 775573 := by norm_num
theorem hc1775573 : (K28Cubic.c1 : ZMod 775573) ≠ 0 := by decide
theorem hpExp775573 : ¬ 775573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 775573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp775661 : Nat.Prime 775661 := by norm_num
theorem hc1775661 : (K28Cubic.c1 : ZMod 775661) ≠ 0 := by decide
theorem hpExp775661 : ¬ 775661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 775661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp775669 : Nat.Prime 775669 := by norm_num
theorem hc1775669 : (K28Cubic.c1 : ZMod 775669) ≠ 0 := by decide
theorem hpExp775669 : ¬ 775669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 775669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp775681 : Nat.Prime 775681 := by norm_num
theorem hc1775681 : (K28Cubic.c1 : ZMod 775681) ≠ 0 := by decide
theorem hpExp775681 : ¬ 775681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 775681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp775711 : Nat.Prime 775711 := by norm_num
theorem hc1775711 : (K28Cubic.c1 : ZMod 775711) ≠ 0 := by decide
theorem hpExp775711 : ¬ 775711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 775711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp775729 : Nat.Prime 775729 := by norm_num
theorem hc1775729 : (K28Cubic.c1 : ZMod 775729) ≠ 0 := by decide
theorem hpExp775729 : ¬ 775729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 775729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp775739 : Nat.Prime 775739 := by norm_num
theorem hc1775739 : (K28Cubic.c1 : ZMod 775739) ≠ 0 := by decide
theorem hpExp775739 : ¬ 775739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 775739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp775741 : Nat.Prime 775741 := by norm_num
theorem hc1775741 : (K28Cubic.c1 : ZMod 775741) ≠ 0 := by decide
theorem hpExp775741 : ¬ 775741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 775741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp775757 : Nat.Prime 775757 := by norm_num
theorem hc1775757 : (K28Cubic.c1 : ZMod 775757) ≠ 0 := by decide
theorem hpExp775757 : ¬ 775757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 775757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp775777 : Nat.Prime 775777 := by norm_num
theorem hc1775777 : (K28Cubic.c1 : ZMod 775777) ≠ 0 := by decide
theorem hpExp775777 : ¬ 775777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 775777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp775787 : Nat.Prime 775787 := by norm_num
theorem hc1775787 : (K28Cubic.c1 : ZMod 775787) ≠ 0 := by decide
theorem hpExp775787 : ¬ 775787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 775787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp775807 : Nat.Prime 775807 := by norm_num
theorem hc1775807 : (K28Cubic.c1 : ZMod 775807) ≠ 0 := by decide
theorem hpExp775807 : ¬ 775807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 775807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp775811 : Nat.Prime 775811 := by norm_num
theorem hc1775811 : (K28Cubic.c1 : ZMod 775811) ≠ 0 := by decide
theorem hpExp775811 : ¬ 775811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 775811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp775823 : Nat.Prime 775823 := by norm_num
theorem hc1775823 : (K28Cubic.c1 : ZMod 775823) ≠ 0 := by decide
theorem hpExp775823 : ¬ 775823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 775823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp775861 : Nat.Prime 775861 := by norm_num
theorem hc1775861 : (K28Cubic.c1 : ZMod 775861) ≠ 0 := by decide
theorem hpExp775861 : ¬ 775861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 775861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp775871 : Nat.Prime 775871 := by norm_num
theorem hc1775871 : (K28Cubic.c1 : ZMod 775871) ≠ 0 := by decide
theorem hpExp775871 : ¬ 775871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 775871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp775889 : Nat.Prime 775889 := by norm_num
theorem hc1775889 : (K28Cubic.c1 : ZMod 775889) ≠ 0 := by decide
theorem hpExp775889 : ¬ 775889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 775889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp775919 : Nat.Prime 775919 := by norm_num
theorem hc1775919 : (K28Cubic.c1 : ZMod 775919) ≠ 0 := by decide
theorem hpExp775919 : ¬ 775919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 775919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp775937 : Nat.Prime 775937 := by norm_num
theorem hc1775937 : (K28Cubic.c1 : ZMod 775937) ≠ 0 := by decide
theorem hpExp775937 : ¬ 775937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 775937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp775939 : Nat.Prime 775939 := by norm_num
theorem hc1775939 : (K28Cubic.c1 : ZMod 775939) ≠ 0 := by decide
theorem hpExp775939 : ¬ 775939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 775939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp775949 : Nat.Prime 775949 := by norm_num
theorem hc1775949 : (K28Cubic.c1 : ZMod 775949) ≠ 0 := by decide
theorem hpExp775949 : ¬ 775949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 775949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp775963 : Nat.Prime 775963 := by norm_num
theorem hc1775963 : (K28Cubic.c1 : ZMod 775963) ≠ 0 := by decide
theorem hpExp775963 : ¬ 775963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 775963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp775987 : Nat.Prime 775987 := by norm_num
theorem hc1775987 : (K28Cubic.c1 : ZMod 775987) ≠ 0 := by decide
theorem hpExp775987 : ¬ 775987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 775987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp776029 : Nat.Prime 776029 := by norm_num
theorem hc1776029 : (K28Cubic.c1 : ZMod 776029) ≠ 0 := by decide
theorem hpExp776029 : ¬ 776029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 776029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp776047 : Nat.Prime 776047 := by norm_num
theorem hc1776047 : (K28Cubic.c1 : ZMod 776047) ≠ 0 := by decide
theorem hpExp776047 : ¬ 776047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 776047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp776059 : Nat.Prime 776059 := by norm_num
theorem hc1776059 : (K28Cubic.c1 : ZMod 776059) ≠ 0 := by decide
theorem hpExp776059 : ¬ 776059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 776059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp776077 : Nat.Prime 776077 := by norm_num
theorem hc1776077 : (K28Cubic.c1 : ZMod 776077) ≠ 0 := by decide
theorem hpExp776077 : ¬ 776077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 776077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp776099 : Nat.Prime 776099 := by norm_num
theorem hc1776099 : (K28Cubic.c1 : ZMod 776099) ≠ 0 := by decide
theorem hpExp776099 : ¬ 776099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 776099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp776119 : Nat.Prime 776119 := by norm_num
theorem hc1776119 : (K28Cubic.c1 : ZMod 776119) ≠ 0 := by decide
theorem hpExp776119 : ¬ 776119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 776119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp776137 : Nat.Prime 776137 := by norm_num
theorem hc1776137 : (K28Cubic.c1 : ZMod 776137) ≠ 0 := by decide
theorem hpExp776137 : ¬ 776137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 776137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp776143 : Nat.Prime 776143 := by norm_num
theorem hc1776143 : (K28Cubic.c1 : ZMod 776143) ≠ 0 := by decide
theorem hpExp776143 : ¬ 776143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 776143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp776173 : Nat.Prime 776173 := by norm_num
theorem hc1776173 : (K28Cubic.c1 : ZMod 776173) ≠ 0 := by decide
theorem hpExp776173 : ¬ 776173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 776173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp776177 : Nat.Prime 776177 := by norm_num
theorem hc1776177 : (K28Cubic.c1 : ZMod 776177) ≠ 0 := by decide
theorem hpExp776177 : ¬ 776177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 776177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp776179 : Nat.Prime 776179 := by norm_num
theorem hc1776179 : (K28Cubic.c1 : ZMod 776179) ≠ 0 := by decide
theorem hpExp776179 : ¬ 776179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 776179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp776183 : Nat.Prime 776183 := by norm_num
theorem hc1776183 : (K28Cubic.c1 : ZMod 776183) ≠ 0 := by decide
theorem hpExp776183 : ¬ 776183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 776183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp776201 : Nat.Prime 776201 := by norm_num
theorem hc1776201 : (K28Cubic.c1 : ZMod 776201) ≠ 0 := by decide
theorem hpExp776201 : ¬ 776201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 776201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp776219 : Nat.Prime 776219 := by norm_num
theorem hc1776219 : (K28Cubic.c1 : ZMod 776219) ≠ 0 := by decide
theorem hpExp776219 : ¬ 776219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 776219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block61696

/-- Raw-root certificates 61696 through 61951; original columns are stored explicitly. -/
def cert61696 : Fin 256 → RootCert := ![
  { original := ⟨61713, by norm_num⟩, p := 773093, hp := Block61696.hp773093, r := 528895, t := 417171, hrt := by decide, hc1 := Block61696.hc1773093, hpExp := Block61696.hpExp773093, ht := by decide },
  { original := ⟨61714, by norm_num⟩, p := 773117, hp := Block61696.hp773117, r := 369450, t := 526226, hrt := by decide, hc1 := Block61696.hc1773117, hpExp := Block61696.hpExp773117, ht := by decide },
  { original := ⟨61715, by norm_num⟩, p := 773159, hp := Block61696.hp773159, r := 241826, t := 522968, hrt := by decide, hc1 := Block61696.hc1773159, hpExp := Block61696.hpExp773159, ht := by decide },
  { original := ⟨61716, by norm_num⟩, p := 773207, hp := Block61696.hp773207, r := 547089, t := 324171, hrt := by decide, hc1 := Block61696.hc1773207, hpExp := Block61696.hpExp773207, ht := by decide },
  { original := ⟨61717, by norm_num⟩, p := 773231, hp := Block61696.hp773231, r := 306835, t := 137908, hrt := by decide, hc1 := Block61696.hc1773231, hpExp := Block61696.hpExp773231, ht := by decide },
  { original := ⟨61718, by norm_num⟩, p := 773239, hp := Block61696.hp773239, r := 228538, t := 684930, hrt := by decide, hc1 := Block61696.hc1773239, hpExp := Block61696.hpExp773239, ht := by decide },
  { original := ⟨61719, by norm_num⟩, p := 773239, hp := Block61696.hp773239, r := 440877, t := 146676, hrt := by decide, hc1 := Block61696.hc1773239, hpExp := Block61696.hpExp773239, ht := by decide },
  { original := ⟨61720, by norm_num⟩, p := 773239, hp := Block61696.hp773239, r := 562172, t := 714872, hrt := by decide, hc1 := Block61696.hc1773239, hpExp := Block61696.hpExp773239, ht := by decide },
  { original := ⟨61721, by norm_num⟩, p := 773249, hp := Block61696.hp773249, r := 438415, t := 179791, hrt := by decide, hc1 := Block61696.hc1773249, hpExp := Block61696.hpExp773249, ht := by decide },
  { original := ⟨61722, by norm_num⟩, p := 773251, hp := Block61696.hp773251, r := 48834, t := 66318, hrt := by decide, hc1 := Block61696.hc1773251, hpExp := Block61696.hpExp773251, ht := by decide },
  { original := ⟨61723, by norm_num⟩, p := 773251, hp := Block61696.hp773251, r := 381074, t := 609497, hrt := by decide, hc1 := Block61696.hc1773251, hpExp := Block61696.hpExp773251, ht := by decide },
  { original := ⟨61724, by norm_num⟩, p := 773251, hp := Block61696.hp773251, r := 736468, t := 97436, hrt := by decide, hc1 := Block61696.hc1773251, hpExp := Block61696.hpExp773251, ht := by decide },
  { original := ⟨61725, by norm_num⟩, p := 773273, hp := Block61696.hp773273, r := 384105, t := 165339, hrt := by decide, hc1 := Block61696.hc1773273, hpExp := Block61696.hpExp773273, ht := by decide },
  { original := ⟨61726, by norm_num⟩, p := 773273, hp := Block61696.hp773273, r := 607871, t := 80619, hrt := by decide, hc1 := Block61696.hc1773273, hpExp := Block61696.hpExp773273, ht := by decide },
  { original := ⟨61727, by norm_num⟩, p := 773273, hp := Block61696.hp773273, r := 742676, t := 527315, hrt := by decide, hc1 := Block61696.hc1773273, hpExp := Block61696.hpExp773273, ht := by decide },
  { original := ⟨61728, by norm_num⟩, p := 773317, hp := Block61696.hp773317, r := 427488, t := 155424, hrt := by decide, hc1 := Block61696.hc1773317, hpExp := Block61696.hpExp773317, ht := by decide },
  { original := ⟨61729, by norm_num⟩, p := 773317, hp := Block61696.hp773317, r := 484886, t := 180150, hrt := by decide, hc1 := Block61696.hc1773317, hpExp := Block61696.hpExp773317, ht := by decide },
  { original := ⟨61730, by norm_num⟩, p := 773317, hp := Block61696.hp773317, r := 535407, t := 437743, hrt := by decide, hc1 := Block61696.hc1773317, hpExp := Block61696.hpExp773317, ht := by decide },
  { original := ⟨61731, by norm_num⟩, p := 773341, hp := Block61696.hp773341, r := 244929, t := 472573, hrt := by decide, hc1 := Block61696.hc1773341, hpExp := Block61696.hpExp773341, ht := by decide },
  { original := ⟨61732, by norm_num⟩, p := 773341, hp := Block61696.hp773341, r := 555882, t := 443241, hrt := by decide, hc1 := Block61696.hc1773341, hpExp := Block61696.hpExp773341, ht := by decide },
  { original := ⟨61733, by norm_num⟩, p := 773341, hp := Block61696.hp773341, r := 703737, t := 630868, hrt := by decide, hc1 := Block61696.hc1773341, hpExp := Block61696.hpExp773341, ht := by decide },
  { original := ⟨61734, by norm_num⟩, p := 773363, hp := Block61696.hp773363, r := 325662, t := 5444, hrt := by decide, hc1 := Block61696.hc1773363, hpExp := Block61696.hpExp773363, ht := by decide },
  { original := ⟨61735, by norm_num⟩, p := 773363, hp := Block61696.hp773363, r := 538533, t := 622843, hrt := by decide, hc1 := Block61696.hc1773363, hpExp := Block61696.hpExp773363, ht := by decide },
  { original := ⟨61736, by norm_num⟩, p := 773363, hp := Block61696.hp773363, r := 692270, t := 145076, hrt := by decide, hc1 := Block61696.hc1773363, hpExp := Block61696.hpExp773363, ht := by decide },
  { original := ⟨61737, by norm_num⟩, p := 773371, hp := Block61696.hp773371, r := 269945, t := 616802, hrt := by decide, hc1 := Block61696.hc1773371, hpExp := Block61696.hpExp773371, ht := by decide },
  { original := ⟨61738, by norm_num⟩, p := 773393, hp := Block61696.hp773393, r := 680571, t := 629750, hrt := by decide, hc1 := Block61696.hc1773393, hpExp := Block61696.hpExp773393, ht := by decide },
  { original := ⟨61739, by norm_num⟩, p := 773407, hp := Block61696.hp773407, r := 25178, t := 353929, hrt := by decide, hc1 := Block61696.hc1773407, hpExp := Block61696.hpExp773407, ht := by decide },
  { original := ⟨61740, by norm_num⟩, p := 773407, hp := Block61696.hp773407, r := 433609, t := 55395, hrt := by decide, hc1 := Block61696.hc1773407, hpExp := Block61696.hpExp773407, ht := by decide },
  { original := ⟨61741, by norm_num⟩, p := 773407, hp := Block61696.hp773407, r := 467780, t := 364083, hrt := by decide, hc1 := Block61696.hc1773407, hpExp := Block61696.hpExp773407, ht := by decide },
  { original := ⟨61742, by norm_num⟩, p := 773417, hp := Block61696.hp773417, r := 663297, t := 640215, hrt := by decide, hc1 := Block61696.hc1773417, hpExp := Block61696.hpExp773417, ht := by decide },
  { original := ⟨61743, by norm_num⟩, p := 773453, hp := Block61696.hp773453, r := 165845, t := 1750, hrt := by decide, hc1 := Block61696.hc1773453, hpExp := Block61696.hpExp773453, ht := by decide },
  { original := ⟨61744, by norm_num⟩, p := 773473, hp := Block61696.hp773473, r := 570758, t := 46609, hrt := by decide, hc1 := Block61696.hc1773473, hpExp := Block61696.hpExp773473, ht := by decide },
  { original := ⟨61745, by norm_num⟩, p := 773497, hp := Block61696.hp773497, r := 403116, t := 593349, hrt := by decide, hc1 := Block61696.hc1773497, hpExp := Block61696.hpExp773497, ht := by decide },
  { original := ⟨61746, by norm_num⟩, p := 773533, hp := Block61696.hp773533, r := 110912, t := 91950, hrt := by decide, hc1 := Block61696.hc1773533, hpExp := Block61696.hpExp773533, ht := by decide },
  { original := ⟨61747, by norm_num⟩, p := 773561, hp := Block61696.hp773561, r := 45708, t := 244780, hrt := by decide, hc1 := Block61696.hc1773561, hpExp := Block61696.hpExp773561, ht := by decide },
  { original := ⟨61748, by norm_num⟩, p := 773569, hp := Block61696.hp773569, r := 81597, t := 465264, hrt := by decide, hc1 := Block61696.hc1773569, hpExp := Block61696.hpExp773569, ht := by decide },
  { original := ⟨61749, by norm_num⟩, p := 773569, hp := Block61696.hp773569, r := 475344, t := 747309, hrt := by decide, hc1 := Block61696.hc1773569, hpExp := Block61696.hpExp773569, ht := by decide },
  { original := ⟨61750, by norm_num⟩, p := 773569, hp := Block61696.hp773569, r := 601852, t := 334565, hrt := by decide, hc1 := Block61696.hc1773569, hpExp := Block61696.hpExp773569, ht := by decide },
  { original := ⟨61751, by norm_num⟩, p := 773579, hp := Block61696.hp773579, r := 230826, t := 635517, hrt := by decide, hc1 := Block61696.hc1773579, hpExp := Block61696.hpExp773579, ht := by decide },
  { original := ⟨61752, by norm_num⟩, p := 773599, hp := Block61696.hp773599, r := 422915, t := 344063, hrt := by decide, hc1 := Block61696.hc1773599, hpExp := Block61696.hpExp773599, ht := by decide },
  { original := ⟨61753, by norm_num⟩, p := 773603, hp := Block61696.hp773603, r := 114987, t := 66900, hrt := by decide, hc1 := Block61696.hc1773603, hpExp := Block61696.hpExp773603, ht := by decide },
  { original := ⟨61754, by norm_num⟩, p := 773603, hp := Block61696.hp773603, r := 169124, t := 730148, hrt := by decide, hc1 := Block61696.hc1773603, hpExp := Block61696.hpExp773603, ht := by decide },
  { original := ⟨61755, by norm_num⟩, p := 773603, hp := Block61696.hp773603, r := 286857, t := 750158, hrt := by decide, hc1 := Block61696.hc1773603, hpExp := Block61696.hpExp773603, ht := by decide },
  { original := ⟨61756, by norm_num⟩, p := 773609, hp := Block61696.hp773609, r := 717074, t := 468596, hrt := by decide, hc1 := Block61696.hc1773609, hpExp := Block61696.hpExp773609, ht := by decide },
  { original := ⟨61757, by norm_num⟩, p := 773611, hp := Block61696.hp773611, r := 322330, t := 56637, hrt := by decide, hc1 := Block61696.hc1773611, hpExp := Block61696.hpExp773611, ht := by decide },
  { original := ⟨61758, by norm_num⟩, p := 773611, hp := Block61696.hp773611, r := 328766, t := 409987, hrt := by decide, hc1 := Block61696.hc1773611, hpExp := Block61696.hpExp773611, ht := by decide },
  { original := ⟨61759, by norm_num⟩, p := 773611, hp := Block61696.hp773611, r := 757209, t := 306987, hrt := by decide, hc1 := Block61696.hc1773611, hpExp := Block61696.hpExp773611, ht := by decide },
  { original := ⟨61760, by norm_num⟩, p := 773657, hp := Block61696.hp773657, r := 555235, t := 273315, hrt := by decide, hc1 := Block61696.hc1773657, hpExp := Block61696.hpExp773657, ht := by decide },
  { original := ⟨61761, by norm_num⟩, p := 773659, hp := Block61696.hp773659, r := 375698, t := 211288, hrt := by decide, hc1 := Block61696.hc1773659, hpExp := Block61696.hpExp773659, ht := by decide },
  { original := ⟨61762, by norm_num⟩, p := 773683, hp := Block61696.hp773683, r := 505477, t := 731569, hrt := by decide, hc1 := Block61696.hc1773683, hpExp := Block61696.hpExp773683, ht := by decide },
  { original := ⟨61763, by norm_num⟩, p := 773713, hp := Block61696.hp773713, r := 444340, t := 655242, hrt := by decide, hc1 := Block61696.hc1773713, hpExp := Block61696.hpExp773713, ht := by decide },
  { original := ⟨61764, by norm_num⟩, p := 773719, hp := Block61696.hp773719, r := 426192, t := 93720, hrt := by decide, hc1 := Block61696.hc1773719, hpExp := Block61696.hpExp773719, ht := by decide },
  { original := ⟨61765, by norm_num⟩, p := 773723, hp := Block61696.hp773723, r := 106710, t := 254322, hrt := by decide, hc1 := Block61696.hc1773723, hpExp := Block61696.hpExp773723, ht := by decide },
  { original := ⟨61766, by norm_num⟩, p := 773767, hp := Block61696.hp773767, r := 297962, t := 749770, hrt := by decide, hc1 := Block61696.hc1773767, hpExp := Block61696.hpExp773767, ht := by decide },
  { original := ⟨61767, by norm_num⟩, p := 773767, hp := Block61696.hp773767, r := 352071, t := 343953, hrt := by decide, hc1 := Block61696.hc1773767, hpExp := Block61696.hpExp773767, ht := by decide },
  { original := ⟨61768, by norm_num⟩, p := 773767, hp := Block61696.hp773767, r := 363461, t := 453811, hrt := by decide, hc1 := Block61696.hc1773767, hpExp := Block61696.hpExp773767, ht := by decide },
  { original := ⟨61769, by norm_num⟩, p := 773779, hp := Block61696.hp773779, r := 199973, t := 674443, hrt := by decide, hc1 := Block61696.hc1773779, hpExp := Block61696.hpExp773779, ht := by decide },
  { original := ⟨61770, by norm_num⟩, p := 773837, hp := Block61696.hp773837, r := 208349, t := 443462, hrt := by decide, hc1 := Block61696.hc1773837, hpExp := Block61696.hpExp773837, ht := by decide },
  { original := ⟨61771, by norm_num⟩, p := 773863, hp := Block61696.hp773863, r := 279601, t := 314577, hrt := by decide, hc1 := Block61696.hc1773863, hpExp := Block61696.hpExp773863, ht := by decide },
  { original := ⟨61772, by norm_num⟩, p := 773879, hp := Block61696.hp773879, r := 100185, t := 177135, hrt := by decide, hc1 := Block61696.hc1773879, hpExp := Block61696.hpExp773879, ht := by decide },
  { original := ⟨61773, by norm_num⟩, p := 773879, hp := Block61696.hp773879, r := 302881, t := 209294, hrt := by decide, hc1 := Block61696.hc1773879, hpExp := Block61696.hpExp773879, ht := by decide },
  { original := ⟨61774, by norm_num⟩, p := 773879, hp := Block61696.hp773879, r := 657081, t := 387450, hrt := by decide, hc1 := Block61696.hc1773879, hpExp := Block61696.hpExp773879, ht := by decide },
  { original := ⟨61775, by norm_num⟩, p := 773897, hp := Block61696.hp773897, r := 343435, t := 715767, hrt := by decide, hc1 := Block61696.hc1773897, hpExp := Block61696.hpExp773897, ht := by decide },
  { original := ⟨61776, by norm_num⟩, p := 773897, hp := Block61696.hp773897, r := 624762, t := 314869, hrt := by decide, hc1 := Block61696.hc1773897, hpExp := Block61696.hpExp773897, ht := by decide },
  { original := ⟨61777, by norm_num⟩, p := 773897, hp := Block61696.hp773897, r := 643176, t := 517158, hrt := by decide, hc1 := Block61696.hc1773897, hpExp := Block61696.hpExp773897, ht := by decide },
  { original := ⟨61778, by norm_num⟩, p := 773909, hp := Block61696.hp773909, r := 122728, t := 124779, hrt := by decide, hc1 := Block61696.hc1773909, hpExp := Block61696.hpExp773909, ht := by decide },
  { original := ⟨61779, by norm_num⟩, p := 773933, hp := Block61696.hp773933, r := 773830, t := 724117, hrt := by decide, hc1 := Block61696.hc1773933, hpExp := Block61696.hpExp773933, ht := by decide },
  { original := ⟨61780, by norm_num⟩, p := 773953, hp := Block61696.hp773953, r := 721002, t := 399362, hrt := by decide, hc1 := Block61696.hc1773953, hpExp := Block61696.hpExp773953, ht := by decide },
  { original := ⟨61781, by norm_num⟩, p := 773987, hp := Block61696.hp773987, r := 480816, t := 533095, hrt := by decide, hc1 := Block61696.hc1773987, hpExp := Block61696.hpExp773987, ht := by decide },
  { original := ⟨61782, by norm_num⟩, p := 773989, hp := Block61696.hp773989, r := 659030, t := 214769, hrt := by decide, hc1 := Block61696.hc1773989, hpExp := Block61696.hpExp773989, ht := by decide },
  { original := ⟨61783, by norm_num⟩, p := 773999, hp := Block61696.hp773999, r := 642411, t := 607014, hrt := by decide, hc1 := Block61696.hc1773999, hpExp := Block61696.hpExp773999, ht := by decide },
  { original := ⟨61784, by norm_num⟩, p := 774017, hp := Block61696.hp774017, r := 29356, t := 599518, hrt := by decide, hc1 := Block61696.hc1774017, hpExp := Block61696.hpExp774017, ht := by decide },
  { original := ⟨61785, by norm_num⟩, p := 774017, hp := Block61696.hp774017, r := 150685, t := 456943, hrt := by decide, hc1 := Block61696.hc1774017, hpExp := Block61696.hpExp774017, ht := by decide },
  { original := ⟨61786, by norm_num⟩, p := 774017, hp := Block61696.hp774017, r := 555577, t := 491573, hrt := by decide, hc1 := Block61696.hc1774017, hpExp := Block61696.hpExp774017, ht := by decide },
  { original := ⟨61787, by norm_num⟩, p := 774047, hp := Block61696.hp774047, r := 138298, t := 352550, hrt := by decide, hc1 := Block61696.hc1774047, hpExp := Block61696.hpExp774047, ht := by decide },
  { original := ⟨61788, by norm_num⟩, p := 774047, hp := Block61696.hp774047, r := 145958, t := 478193, hrt := by decide, hc1 := Block61696.hc1774047, hpExp := Block61696.hpExp774047, ht := by decide },
  { original := ⟨61789, by norm_num⟩, p := 774047, hp := Block61696.hp774047, r := 589809, t := 717351, hrt := by decide, hc1 := Block61696.hc1774047, hpExp := Block61696.hpExp774047, ht := by decide },
  { original := ⟨61790, by norm_num⟩, p := 774071, hp := Block61696.hp774071, r := 362963, t := 13645, hrt := by decide, hc1 := Block61696.hc1774071, hpExp := Block61696.hpExp774071, ht := by decide },
  { original := ⟨61791, by norm_num⟩, p := 774083, hp := Block61696.hp774083, r := 50249, t := 224966, hrt := by decide, hc1 := Block61696.hc1774083, hpExp := Block61696.hpExp774083, ht := by decide },
  { original := ⟨61792, by norm_num⟩, p := 774131, hp := Block61696.hp774131, r := 92053, t := 1523, hrt := by decide, hc1 := Block61696.hc1774131, hpExp := Block61696.hpExp774131, ht := by decide },
  { original := ⟨61793, by norm_num⟩, p := 774133, hp := Block61696.hp774133, r := 518482, t := 136416, hrt := by decide, hc1 := Block61696.hc1774133, hpExp := Block61696.hpExp774133, ht := by decide },
  { original := ⟨61794, by norm_num⟩, p := 774173, hp := Block61696.hp774173, r := 626015, t := 667, hrt := by decide, hc1 := Block61696.hc1774173, hpExp := Block61696.hpExp774173, ht := by decide },
  { original := ⟨61795, by norm_num⟩, p := 774181, hp := Block61696.hp774181, r := 189506, t := 165241, hrt := by decide, hc1 := Block61696.hc1774181, hpExp := Block61696.hpExp774181, ht := by decide },
  { original := ⟨61796, by norm_num⟩, p := 774181, hp := Block61696.hp774181, r := 233063, t := 149187, hrt := by decide, hc1 := Block61696.hc1774181, hpExp := Block61696.hpExp774181, ht := by decide },
  { original := ⟨61797, by norm_num⟩, p := 774181, hp := Block61696.hp774181, r := 521388, t := 459753, hrt := by decide, hc1 := Block61696.hc1774181, hpExp := Block61696.hpExp774181, ht := by decide },
  { original := ⟨61798, by norm_num⟩, p := 774199, hp := Block61696.hp774199, r := 368956, t := 135874, hrt := by decide, hc1 := Block61696.hc1774199, hpExp := Block61696.hpExp774199, ht := by decide },
  { original := ⟨61799, by norm_num⟩, p := 774217, hp := Block61696.hp774217, r := 230976, t := 619529, hrt := by decide, hc1 := Block61696.hc1774217, hpExp := Block61696.hpExp774217, ht := by decide },
  { original := ⟨61800, by norm_num⟩, p := 774217, hp := Block61696.hp774217, r := 236580, t := 527186, hrt := by decide, hc1 := Block61696.hc1774217, hpExp := Block61696.hpExp774217, ht := by decide },
  { original := ⟨61801, by norm_num⟩, p := 774217, hp := Block61696.hp774217, r := 537547, t := 401719, hrt := by decide, hc1 := Block61696.hc1774217, hpExp := Block61696.hpExp774217, ht := by decide },
  { original := ⟨61802, by norm_num⟩, p := 774223, hp := Block61696.hp774223, r := 263863, t := 649831, hrt := by decide, hc1 := Block61696.hc1774223, hpExp := Block61696.hpExp774223, ht := by decide },
  { original := ⟨61803, by norm_num⟩, p := 774229, hp := Block61696.hp774229, r := 524573, t := 378777, hrt := by decide, hc1 := Block61696.hc1774229, hpExp := Block61696.hpExp774229, ht := by decide },
  { original := ⟨61804, by norm_num⟩, p := 774229, hp := Block61696.hp774229, r := 665378, t := 166070, hrt := by decide, hc1 := Block61696.hc1774229, hpExp := Block61696.hpExp774229, ht := by decide },
  { original := ⟨61805, by norm_num⟩, p := 774229, hp := Block61696.hp774229, r := 692720, t := 229382, hrt := by decide, hc1 := Block61696.hc1774229, hpExp := Block61696.hpExp774229, ht := by decide },
  { original := ⟨61806, by norm_num⟩, p := 774239, hp := Block61696.hp774239, r := 151268, t := 340913, hrt := by decide, hc1 := Block61696.hc1774239, hpExp := Block61696.hpExp774239, ht := by decide },
  { original := ⟨61807, by norm_num⟩, p := 774283, hp := Block61696.hp774283, r := 215174, t := 103940, hrt := by decide, hc1 := Block61696.hc1774283, hpExp := Block61696.hpExp774283, ht := by decide },
  { original := ⟨61808, by norm_num⟩, p := 774313, hp := Block61696.hp774313, r := 400442, t := 479896, hrt := by decide, hc1 := Block61696.hc1774313, hpExp := Block61696.hpExp774313, ht := by decide },
  { original := ⟨61809, by norm_num⟩, p := 774317, hp := Block61696.hp774317, r := 98335, t := 584612, hrt := by decide, hc1 := Block61696.hc1774317, hpExp := Block61696.hpExp774317, ht := by decide },
  { original := ⟨61810, by norm_num⟩, p := 774337, hp := Block61696.hp774337, r := 567891, t := 46538, hrt := by decide, hc1 := Block61696.hc1774337, hpExp := Block61696.hpExp774337, ht := by decide },
  { original := ⟨61811, by norm_num⟩, p := 774343, hp := Block61696.hp774343, r := 691416, t := 28236, hrt := by decide, hc1 := Block61696.hc1774343, hpExp := Block61696.hpExp774343, ht := by decide },
  { original := ⟨61812, by norm_num⟩, p := 774377, hp := Block61696.hp774377, r := 596501, t := 654253, hrt := by decide, hc1 := Block61696.hc1774377, hpExp := Block61696.hpExp774377, ht := by decide },
  { original := ⟨61813, by norm_num⟩, p := 774427, hp := Block61696.hp774427, r := 190499, t := 464033, hrt := by decide, hc1 := Block61696.hc1774427, hpExp := Block61696.hpExp774427, ht := by decide },
  { original := ⟨61814, by norm_num⟩, p := 774439, hp := Block61696.hp774439, r := 591022, t := 692440, hrt := by decide, hc1 := Block61696.hc1774439, hpExp := Block61696.hpExp774439, ht := by decide },
  { original := ⟨61815, by norm_num⟩, p := 774463, hp := Block61696.hp774463, r := 43931, t := 478339, hrt := by decide, hc1 := Block61696.hc1774463, hpExp := Block61696.hpExp774463, ht := by decide },
  { original := ⟨61816, by norm_num⟩, p := 774467, hp := Block61696.hp774467, r := 354212, t := 712430, hrt := by decide, hc1 := Block61696.hc1774467, hpExp := Block61696.hpExp774467, ht := by decide },
  { original := ⟨61817, by norm_num⟩, p := 774467, hp := Block61696.hp774467, r := 423034, t := 340260, hrt := by decide, hc1 := Block61696.hc1774467, hpExp := Block61696.hpExp774467, ht := by decide },
  { original := ⟨61818, by norm_num⟩, p := 774467, hp := Block61696.hp774467, r := 470402, t := 496244, hrt := by decide, hc1 := Block61696.hc1774467, hpExp := Block61696.hpExp774467, ht := by decide },
  { original := ⟨61819, by norm_num⟩, p := 774491, hp := Block61696.hp774491, r := 220810, t := 549299, hrt := by decide, hc1 := Block61696.hc1774491, hpExp := Block61696.hpExp774491, ht := by decide },
  { original := ⟨61820, by norm_num⟩, p := 774511, hp := Block61696.hp774511, r := 98532, t := 739872, hrt := by decide, hc1 := Block61696.hc1774511, hpExp := Block61696.hpExp774511, ht := by decide },
  { original := ⟨61821, by norm_num⟩, p := 774511, hp := Block61696.hp774511, r := 119319, t := 374768, hrt := by decide, hc1 := Block61696.hc1774511, hpExp := Block61696.hpExp774511, ht := by decide },
  { original := ⟨61822, by norm_num⟩, p := 774511, hp := Block61696.hp774511, r := 522998, t := 434382, hrt := by decide, hc1 := Block61696.hc1774511, hpExp := Block61696.hpExp774511, ht := by decide },
  { original := ⟨61823, by norm_num⟩, p := 774523, hp := Block61696.hp774523, r := 611806, t := 458454, hrt := by decide, hc1 := Block61696.hc1774523, hpExp := Block61696.hpExp774523, ht := by decide },
  { original := ⟨61824, by norm_num⟩, p := 774551, hp := Block61696.hp774551, r := 439785, t := 602397, hrt := by decide, hc1 := Block61696.hc1774551, hpExp := Block61696.hpExp774551, ht := by decide },
  { original := ⟨61825, by norm_num⟩, p := 774551, hp := Block61696.hp774551, r := 598136, t := 338928, hrt := by decide, hc1 := Block61696.hc1774551, hpExp := Block61696.hpExp774551, ht := by decide },
  { original := ⟨61826, by norm_num⟩, p := 774551, hp := Block61696.hp774551, r := 710619, t := 607777, hrt := by decide, hc1 := Block61696.hc1774551, hpExp := Block61696.hpExp774551, ht := by decide },
  { original := ⟨61827, by norm_num⟩, p := 774577, hp := Block61696.hp774577, r := 25645, t := 107338, hrt := by decide, hc1 := Block61696.hc1774577, hpExp := Block61696.hpExp774577, ht := by decide },
  { original := ⟨61828, by norm_num⟩, p := 774577, hp := Block61696.hp774577, r := 444954, t := 115486, hrt := by decide, hc1 := Block61696.hc1774577, hpExp := Block61696.hpExp774577, ht := by decide },
  { original := ⟨61829, by norm_num⟩, p := 774577, hp := Block61696.hp774577, r := 742454, t := 551753, hrt := by decide, hc1 := Block61696.hc1774577, hpExp := Block61696.hpExp774577, ht := by decide },
  { original := ⟨61830, by norm_num⟩, p := 774583, hp := Block61696.hp774583, r := 217383, t := 317175, hrt := by decide, hc1 := Block61696.hc1774583, hpExp := Block61696.hpExp774583, ht := by decide },
  { original := ⟨61831, by norm_num⟩, p := 774589, hp := Block61696.hp774589, r := 745996, t := 378938, hrt := by decide, hc1 := Block61696.hc1774589, hpExp := Block61696.hpExp774589, ht := by decide },
  { original := ⟨61832, by norm_num⟩, p := 774593, hp := Block61696.hp774593, r := 73004, t := 708428, hrt := by decide, hc1 := Block61696.hc1774593, hpExp := Block61696.hpExp774593, ht := by decide },
  { original := ⟨61833, by norm_num⟩, p := 774593, hp := Block61696.hp774593, r := 329303, t := 339166, hrt := by decide, hc1 := Block61696.hc1774593, hpExp := Block61696.hpExp774593, ht := by decide },
  { original := ⟨61834, by norm_num⟩, p := 774593, hp := Block61696.hp774593, r := 512997, t := 501592, hrt := by decide, hc1 := Block61696.hc1774593, hpExp := Block61696.hpExp774593, ht := by decide },
  { original := ⟨61835, by norm_num⟩, p := 774629, hp := Block61696.hp774629, r := 372999, t := 133572, hrt := by decide, hc1 := Block61696.hc1774629, hpExp := Block61696.hpExp774629, ht := by decide },
  { original := ⟨61836, by norm_num⟩, p := 774643, hp := Block61696.hp774643, r := 471562, t := 24944, hrt := by decide, hc1 := Block61696.hc1774643, hpExp := Block61696.hpExp774643, ht := by decide },
  { original := ⟨61837, by norm_num⟩, p := 774661, hp := Block61696.hp774661, r := 109500, t := 578843, hrt := by decide, hc1 := Block61696.hc1774661, hpExp := Block61696.hpExp774661, ht := by decide },
  { original := ⟨61838, by norm_num⟩, p := 774667, hp := Block61696.hp774667, r := 316753, t := 767919, hrt := by decide, hc1 := Block61696.hc1774667, hpExp := Block61696.hpExp774667, ht := by decide },
  { original := ⟨61839, by norm_num⟩, p := 774691, hp := Block61696.hp774691, r := 495577, t := 52608, hrt := by decide, hc1 := Block61696.hc1774691, hpExp := Block61696.hpExp774691, ht := by decide },
  { original := ⟨61840, by norm_num⟩, p := 774703, hp := Block61696.hp774703, r := 573788, t := 82249, hrt := by decide, hc1 := Block61696.hc1774703, hpExp := Block61696.hpExp774703, ht := by decide },
  { original := ⟨61841, by norm_num⟩, p := 774703, hp := Block61696.hp774703, r := 574229, t := 385626, hrt := by decide, hc1 := Block61696.hc1774703, hpExp := Block61696.hpExp774703, ht := by decide },
  { original := ⟨61842, by norm_num⟩, p := 774703, hp := Block61696.hp774703, r := 630812, t := 306828, hrt := by decide, hc1 := Block61696.hc1774703, hpExp := Block61696.hpExp774703, ht := by decide },
  { original := ⟨61843, by norm_num⟩, p := 774733, hp := Block61696.hp774733, r := 533656, t := 427117, hrt := by decide, hc1 := Block61696.hc1774733, hpExp := Block61696.hpExp774733, ht := by decide },
  { original := ⟨61844, by norm_num⟩, p := 774791, hp := Block61696.hp774791, r := 164704, t := 732969, hrt := by decide, hc1 := Block61696.hc1774791, hpExp := Block61696.hpExp774791, ht := by decide },
  { original := ⟨61845, by norm_num⟩, p := 774791, hp := Block61696.hp774791, r := 257183, t := 176263, hrt := by decide, hc1 := Block61696.hc1774791, hpExp := Block61696.hpExp774791, ht := by decide },
  { original := ⟨61846, by norm_num⟩, p := 774791, hp := Block61696.hp774791, r := 355612, t := 640350, hrt := by decide, hc1 := Block61696.hc1774791, hpExp := Block61696.hpExp774791, ht := by decide },
  { original := ⟨61847, by norm_num⟩, p := 774797, hp := Block61696.hp774797, r := 443817, t := 370525, hrt := by decide, hc1 := Block61696.hc1774797, hpExp := Block61696.hpExp774797, ht := by decide },
  { original := ⟨61848, by norm_num⟩, p := 774833, hp := Block61696.hp774833, r := 190623, t := 614420, hrt := by decide, hc1 := Block61696.hc1774833, hpExp := Block61696.hpExp774833, ht := by decide },
  { original := ⟨61849, by norm_num⟩, p := 774833, hp := Block61696.hp774833, r := 390190, t := 595024, hrt := by decide, hc1 := Block61696.hc1774833, hpExp := Block61696.hpExp774833, ht := by decide },
  { original := ⟨61850, by norm_num⟩, p := 774833, hp := Block61696.hp774833, r := 689846, t := 340222, hrt := by decide, hc1 := Block61696.hc1774833, hpExp := Block61696.hpExp774833, ht := by decide },
  { original := ⟨61851, by norm_num⟩, p := 774857, hp := Block61696.hp774857, r := 578792, t := 731441, hrt := by decide, hc1 := Block61696.hc1774857, hpExp := Block61696.hpExp774857, ht := by decide },
  { original := ⟨61852, by norm_num⟩, p := 774863, hp := Block61696.hp774863, r := 227212, t := 699462, hrt := by decide, hc1 := Block61696.hc1774863, hpExp := Block61696.hpExp774863, ht := by decide },
  { original := ⟨61853, by norm_num⟩, p := 774863, hp := Block61696.hp774863, r := 230298, t := 204737, hrt := by decide, hc1 := Block61696.hc1774863, hpExp := Block61696.hpExp774863, ht := by decide },
  { original := ⟨61854, by norm_num⟩, p := 774863, hp := Block61696.hp774863, r := 660781, t := 645527, hrt := by decide, hc1 := Block61696.hc1774863, hpExp := Block61696.hpExp774863, ht := by decide },
  { original := ⟨61855, by norm_num⟩, p := 774901, hp := Block61696.hp774901, r := 406022, t := 695696, hrt := by decide, hc1 := Block61696.hc1774901, hpExp := Block61696.hpExp774901, ht := by decide },
  { original := ⟨61856, by norm_num⟩, p := 774919, hp := Block61696.hp774919, r := 324073, t := 663108, hrt := by decide, hc1 := Block61696.hc1774919, hpExp := Block61696.hpExp774919, ht := by decide },
  { original := ⟨61857, by norm_num⟩, p := 774929, hp := Block61696.hp774929, r := 16642, t := 203726, hrt := by decide, hc1 := Block61696.hc1774929, hpExp := Block61696.hpExp774929, ht := by decide },
  { original := ⟨61858, by norm_num⟩, p := 774931, hp := Block61696.hp774931, r := 232616, t := 646828, hrt := by decide, hc1 := Block61696.hc1774931, hpExp := Block61696.hpExp774931, ht := by decide },
  { original := ⟨61859, by norm_num⟩, p := 774931, hp := Block61696.hp774931, r := 461673, t := 400841, hrt := by decide, hc1 := Block61696.hc1774931, hpExp := Block61696.hpExp774931, ht := by decide },
  { original := ⟨61860, by norm_num⟩, p := 774931, hp := Block61696.hp774931, r := 689562, t := 502193, hrt := by decide, hc1 := Block61696.hc1774931, hpExp := Block61696.hpExp774931, ht := by decide },
  { original := ⟨61861, by norm_num⟩, p := 774959, hp := Block61696.hp774959, r := 134481, t := 30456, hrt := by decide, hc1 := Block61696.hc1774959, hpExp := Block61696.hpExp774959, ht := by decide },
  { original := ⟨61862, by norm_num⟩, p := 774997, hp := Block61696.hp774997, r := 181270, t := 412376, hrt := by decide, hc1 := Block61696.hc1774997, hpExp := Block61696.hpExp774997, ht := by decide },
  { original := ⟨61863, by norm_num⟩, p := 774997, hp := Block61696.hp774997, r := 421287, t := 684695, hrt := by decide, hc1 := Block61696.hc1774997, hpExp := Block61696.hpExp774997, ht := by decide },
  { original := ⟨61864, by norm_num⟩, p := 774997, hp := Block61696.hp774997, r := 519847, t := 452923, hrt := by decide, hc1 := Block61696.hc1774997, hpExp := Block61696.hpExp774997, ht := by decide },
  { original := ⟨61865, by norm_num⟩, p := 775007, hp := Block61696.hp775007, r := 182440, t := 398158, hrt := by decide, hc1 := Block61696.hc1775007, hpExp := Block61696.hpExp775007, ht := by decide },
  { original := ⟨61866, by norm_num⟩, p := 775057, hp := Block61696.hp775057, r := 339734, t := 615457, hrt := by decide, hc1 := Block61696.hc1775057, hpExp := Block61696.hpExp775057, ht := by decide },
  { original := ⟨61867, by norm_num⟩, p := 775057, hp := Block61696.hp775057, r := 522423, t := 34495, hrt := by decide, hc1 := Block61696.hc1775057, hpExp := Block61696.hpExp775057, ht := by decide },
  { original := ⟨61868, by norm_num⟩, p := 775057, hp := Block61696.hp775057, r := 621944, t := 125105, hrt := by decide, hc1 := Block61696.hc1775057, hpExp := Block61696.hpExp775057, ht := by decide },
  { original := ⟨61869, by norm_num⟩, p := 775079, hp := Block61696.hp775079, r := 248667, t := 399854, hrt := by decide, hc1 := Block61696.hc1775079, hpExp := Block61696.hpExp775079, ht := by decide },
  { original := ⟨61870, by norm_num⟩, p := 775079, hp := Block61696.hp775079, r := 267042, t := 608882, hrt := by decide, hc1 := Block61696.hc1775079, hpExp := Block61696.hpExp775079, ht := by decide },
  { original := ⟨61871, by norm_num⟩, p := 775079, hp := Block61696.hp775079, r := 655081, t := 541422, hrt := by decide, hc1 := Block61696.hc1775079, hpExp := Block61696.hpExp775079, ht := by decide },
  { original := ⟨61872, by norm_num⟩, p := 775091, hp := Block61696.hp775091, r := 561843, t := 475962, hrt := by decide, hc1 := Block61696.hc1775091, hpExp := Block61696.hpExp775091, ht := by decide },
  { original := ⟨61873, by norm_num⟩, p := 775097, hp := Block61696.hp775097, r := 115243, t := 456089, hrt := by decide, hc1 := Block61696.hc1775097, hpExp := Block61696.hpExp775097, ht := by decide },
  { original := ⟨61874, by norm_num⟩, p := 775121, hp := Block61696.hp775121, r := 208841, t := 689386, hrt := by decide, hc1 := Block61696.hc1775121, hpExp := Block61696.hpExp775121, ht := by decide },
  { original := ⟨61875, by norm_num⟩, p := 775147, hp := Block61696.hp775147, r := 18823, t := 198235, hrt := by decide, hc1 := Block61696.hc1775147, hpExp := Block61696.hpExp775147, ht := by decide },
  { original := ⟨61876, by norm_num⟩, p := 775147, hp := Block61696.hp775147, r := 43766, t := 462903, hrt := by decide, hc1 := Block61696.hc1775147, hpExp := Block61696.hpExp775147, ht := by decide },
  { original := ⟨61877, by norm_num⟩, p := 775147, hp := Block61696.hp775147, r := 257867, t := 114009, hrt := by decide, hc1 := Block61696.hc1775147, hpExp := Block61696.hpExp775147, ht := by decide },
  { original := ⟨61878, by norm_num⟩, p := 775157, hp := Block61696.hp775157, r := 598784, t := 512144, hrt := by decide, hc1 := Block61696.hc1775157, hpExp := Block61696.hpExp775157, ht := by decide },
  { original := ⟨61879, by norm_num⟩, p := 775163, hp := Block61696.hp775163, r := 240337, t := 55221, hrt := by decide, hc1 := Block61696.hc1775163, hpExp := Block61696.hpExp775163, ht := by decide },
  { original := ⟨61880, by norm_num⟩, p := 775189, hp := Block61696.hp775189, r := 488292, t := 668010, hrt := by decide, hc1 := Block61696.hc1775189, hpExp := Block61696.hpExp775189, ht := by decide },
  { original := ⟨61881, by norm_num⟩, p := 775241, hp := Block61696.hp775241, r := 552231, t := 28557, hrt := by decide, hc1 := Block61696.hc1775241, hpExp := Block61696.hpExp775241, ht := by decide },
  { original := ⟨61882, by norm_num⟩, p := 775259, hp := Block61696.hp775259, r := 690245, t := 577750, hrt := by decide, hc1 := Block61696.hc1775259, hpExp := Block61696.hpExp775259, ht := by decide },
  { original := ⟨61883, by norm_num⟩, p := 775273, hp := Block61696.hp775273, r := 299847, t := 356439, hrt := by decide, hc1 := Block61696.hc1775273, hpExp := Block61696.hpExp775273, ht := by decide },
  { original := ⟨61884, by norm_num⟩, p := 775273, hp := Block61696.hp775273, r := 327978, t := 254999, hrt := by decide, hc1 := Block61696.hc1775273, hpExp := Block61696.hpExp775273, ht := by decide },
  { original := ⟨61885, by norm_num⟩, p := 775273, hp := Block61696.hp775273, r := 509873, t := 163835, hrt := by decide, hc1 := Block61696.hc1775273, hpExp := Block61696.hpExp775273, ht := by decide },
  { original := ⟨61886, by norm_num⟩, p := 775309, hp := Block61696.hp775309, r := 234806, t := 735019, hrt := by decide, hc1 := Block61696.hc1775309, hpExp := Block61696.hpExp775309, ht := by decide },
  { original := ⟨61887, by norm_num⟩, p := 775309, hp := Block61696.hp775309, r := 419785, t := 500573, hrt := by decide, hc1 := Block61696.hc1775309, hpExp := Block61696.hpExp775309, ht := by decide },
  { original := ⟨61888, by norm_num⟩, p := 775309, hp := Block61696.hp775309, r := 513069, t := 315026, hrt := by decide, hc1 := Block61696.hc1775309, hpExp := Block61696.hpExp775309, ht := by decide },
  { original := ⟨61889, by norm_num⟩, p := 775343, hp := Block61696.hp775343, r := 527655, t := 596128, hrt := by decide, hc1 := Block61696.hc1775343, hpExp := Block61696.hpExp775343, ht := by decide },
  { original := ⟨61890, by norm_num⟩, p := 775349, hp := Block61696.hp775349, r := 405295, t := 699510, hrt := by decide, hc1 := Block61696.hc1775349, hpExp := Block61696.hpExp775349, ht := by decide },
  { original := ⟨61891, by norm_num⟩, p := 775361, hp := Block61696.hp775361, r := 336699, t := 546599, hrt := by decide, hc1 := Block61696.hc1775361, hpExp := Block61696.hpExp775361, ht := by decide },
  { original := ⟨61892, by norm_num⟩, p := 775361, hp := Block61696.hp775361, r := 465652, t := 635230, hrt := by decide, hc1 := Block61696.hc1775361, hpExp := Block61696.hpExp775361, ht := by decide },
  { original := ⟨61893, by norm_num⟩, p := 775361, hp := Block61696.hp775361, r := 772491, t := 368893, hrt := by decide, hc1 := Block61696.hc1775361, hpExp := Block61696.hpExp775361, ht := by decide },
  { original := ⟨61894, by norm_num⟩, p := 775363, hp := Block61696.hp775363, r := 26639, t := 126736, hrt := by decide, hc1 := Block61696.hc1775363, hpExp := Block61696.hpExp775363, ht := by decide },
  { original := ⟨61895, by norm_num⟩, p := 775363, hp := Block61696.hp775363, r := 289342, t := 414986, hrt := by decide, hc1 := Block61696.hc1775363, hpExp := Block61696.hpExp775363, ht := by decide },
  { original := ⟨61896, by norm_num⟩, p := 775363, hp := Block61696.hp775363, r := 683420, t := 233641, hrt := by decide, hc1 := Block61696.hc1775363, hpExp := Block61696.hpExp775363, ht := by decide },
  { original := ⟨61897, by norm_num⟩, p := 775367, hp := Block61696.hp775367, r := 293974, t := 427475, hrt := by decide, hc1 := Block61696.hc1775367, hpExp := Block61696.hpExp775367, ht := by decide },
  { original := ⟨61898, by norm_num⟩, p := 775393, hp := Block61696.hp775393, r := 734000, t := 449653, hrt := by decide, hc1 := Block61696.hc1775393, hpExp := Block61696.hpExp775393, ht := by decide },
  { original := ⟨61899, by norm_num⟩, p := 775417, hp := Block61696.hp775417, r := 666706, t := 605744, hrt := by decide, hc1 := Block61696.hc1775417, hpExp := Block61696.hpExp775417, ht := by decide },
  { original := ⟨61900, by norm_num⟩, p := 775441, hp := Block61696.hp775441, r := 550413, t := 60780, hrt := by decide, hc1 := Block61696.hc1775441, hpExp := Block61696.hpExp775441, ht := by decide },
  { original := ⟨61901, by norm_num⟩, p := 775451, hp := Block61696.hp775451, r := 149364, t := 396487, hrt := by decide, hc1 := Block61696.hc1775451, hpExp := Block61696.hpExp775451, ht := by decide },
  { original := ⟨61902, by norm_num⟩, p := 775451, hp := Block61696.hp775451, r := 408301, t := 94600, hrt := by decide, hc1 := Block61696.hc1775451, hpExp := Block61696.hpExp775451, ht := by decide },
  { original := ⟨61903, by norm_num⟩, p := 775451, hp := Block61696.hp775451, r := 645666, t := 284364, hrt := by decide, hc1 := Block61696.hc1775451, hpExp := Block61696.hpExp775451, ht := by decide },
  { original := ⟨61904, by norm_num⟩, p := 775507, hp := Block61696.hp775507, r := 332361, t := 715298, hrt := by decide, hc1 := Block61696.hc1775507, hpExp := Block61696.hpExp775507, ht := by decide },
  { original := ⟨61905, by norm_num⟩, p := 775513, hp := Block61696.hp775513, r := 251481, t := 624693, hrt := by decide, hc1 := Block61696.hc1775513, hpExp := Block61696.hpExp775513, ht := by decide },
  { original := ⟨61906, by norm_num⟩, p := 775517, hp := Block61696.hp775517, r := 621686, t := 224036, hrt := by decide, hc1 := Block61696.hc1775517, hpExp := Block61696.hpExp775517, ht := by decide },
  { original := ⟨61907, by norm_num⟩, p := 775531, hp := Block61696.hp775531, r := 723488, t := 559253, hrt := by decide, hc1 := Block61696.hc1775531, hpExp := Block61696.hpExp775531, ht := by decide },
  { original := ⟨61908, by norm_num⟩, p := 775573, hp := Block61696.hp775573, r := 115670, t := 718116, hrt := by decide, hc1 := Block61696.hc1775573, hpExp := Block61696.hpExp775573, ht := by decide },
  { original := ⟨61909, by norm_num⟩, p := 775573, hp := Block61696.hp775573, r := 270277, t := 431113, hrt := by decide, hc1 := Block61696.hc1775573, hpExp := Block61696.hpExp775573, ht := by decide },
  { original := ⟨61910, by norm_num⟩, p := 775573, hp := Block61696.hp775573, r := 719305, t := 401917, hrt := by decide, hc1 := Block61696.hc1775573, hpExp := Block61696.hpExp775573, ht := by decide },
  { original := ⟨61911, by norm_num⟩, p := 775661, hp := Block61696.hp775661, r := 213939, t := 126740, hrt := by decide, hc1 := Block61696.hc1775661, hpExp := Block61696.hpExp775661, ht := by decide },
  { original := ⟨61912, by norm_num⟩, p := 775669, hp := Block61696.hp775669, r := 109030, t := 551197, hrt := by decide, hc1 := Block61696.hc1775669, hpExp := Block61696.hpExp775669, ht := by decide },
  { original := ⟨61913, by norm_num⟩, p := 775669, hp := Block61696.hp775669, r := 207681, t := 457399, hrt := by decide, hc1 := Block61696.hc1775669, hpExp := Block61696.hpExp775669, ht := by decide },
  { original := ⟨61914, by norm_num⟩, p := 775669, hp := Block61696.hp775669, r := 474928, t := 542742, hrt := by decide, hc1 := Block61696.hc1775669, hpExp := Block61696.hpExp775669, ht := by decide },
  { original := ⟨61915, by norm_num⟩, p := 775681, hp := Block61696.hp775681, r := 20713, t := 335638, hrt := by decide, hc1 := Block61696.hc1775681, hpExp := Block61696.hpExp775681, ht := by decide },
  { original := ⟨61916, by norm_num⟩, p := 775681, hp := Block61696.hp775681, r := 43081, t := 472448, hrt := by decide, hc1 := Block61696.hc1775681, hpExp := Block61696.hpExp775681, ht := by decide },
  { original := ⟨61917, by norm_num⟩, p := 775681, hp := Block61696.hp775681, r := 83369, t := 743276, hrt := by decide, hc1 := Block61696.hc1775681, hpExp := Block61696.hpExp775681, ht := by decide },
  { original := ⟨61918, by norm_num⟩, p := 775711, hp := Block61696.hp775711, r := 49622, t := 41489, hrt := by decide, hc1 := Block61696.hc1775711, hpExp := Block61696.hpExp775711, ht := by decide },
  { original := ⟨61919, by norm_num⟩, p := 775711, hp := Block61696.hp775711, r := 98159, t := 732795, hrt := by decide, hc1 := Block61696.hc1775711, hpExp := Block61696.hpExp775711, ht := by decide },
  { original := ⟨61920, by norm_num⟩, p := 775711, hp := Block61696.hp775711, r := 144813, t := 1427, hrt := by decide, hc1 := Block61696.hc1775711, hpExp := Block61696.hpExp775711, ht := by decide },
  { original := ⟨61921, by norm_num⟩, p := 775729, hp := Block61696.hp775729, r := 392422, t := 191406, hrt := by decide, hc1 := Block61696.hc1775729, hpExp := Block61696.hpExp775729, ht := by decide },
  { original := ⟨61922, by norm_num⟩, p := 775739, hp := Block61696.hp775739, r := 134788, t := 329724, hrt := by decide, hc1 := Block61696.hc1775739, hpExp := Block61696.hpExp775739, ht := by decide },
  { original := ⟨61923, by norm_num⟩, p := 775741, hp := Block61696.hp775741, r := 2316, t := 112618, hrt := by decide, hc1 := Block61696.hc1775741, hpExp := Block61696.hpExp775741, ht := by decide },
  { original := ⟨61924, by norm_num⟩, p := 775757, hp := Block61696.hp775757, r := 259084, t := 463961, hrt := by decide, hc1 := Block61696.hc1775757, hpExp := Block61696.hpExp775757, ht := by decide },
  { original := ⟨61925, by norm_num⟩, p := 775777, hp := Block61696.hp775777, r := 29582, t := 468368, hrt := by decide, hc1 := Block61696.hc1775777, hpExp := Block61696.hpExp775777, ht := by decide },
  { original := ⟨61926, by norm_num⟩, p := 775777, hp := Block61696.hp775777, r := 142540, t := 259118, hrt := by decide, hc1 := Block61696.hc1775777, hpExp := Block61696.hpExp775777, ht := by decide },
  { original := ⟨61927, by norm_num⟩, p := 775777, hp := Block61696.hp775777, r := 151029, t := 48291, hrt := by decide, hc1 := Block61696.hc1775777, hpExp := Block61696.hpExp775777, ht := by decide },
  { original := ⟨61928, by norm_num⟩, p := 775787, hp := Block61696.hp775787, r := 583914, t := 726097, hrt := by decide, hc1 := Block61696.hc1775787, hpExp := Block61696.hpExp775787, ht := by decide },
  { original := ⟨61929, by norm_num⟩, p := 775807, hp := Block61696.hp775807, r := 122143, t := 321803, hrt := by decide, hc1 := Block61696.hc1775807, hpExp := Block61696.hpExp775807, ht := by decide },
  { original := ⟨61930, by norm_num⟩, p := 775811, hp := Block61696.hp775811, r := 162267, t := 556883, hrt := by decide, hc1 := Block61696.hc1775811, hpExp := Block61696.hpExp775811, ht := by decide },
  { original := ⟨61931, by norm_num⟩, p := 775823, hp := Block61696.hp775823, r := 127203, t := 453931, hrt := by decide, hc1 := Block61696.hc1775823, hpExp := Block61696.hpExp775823, ht := by decide },
  { original := ⟨61932, by norm_num⟩, p := 775861, hp := Block61696.hp775861, r := 156170, t := 736970, hrt := by decide, hc1 := Block61696.hc1775861, hpExp := Block61696.hpExp775861, ht := by decide },
  { original := ⟨61933, by norm_num⟩, p := 775861, hp := Block61696.hp775861, r := 379192, t := 582439, hrt := by decide, hc1 := Block61696.hc1775861, hpExp := Block61696.hpExp775861, ht := by decide },
  { original := ⟨61934, by norm_num⟩, p := 775861, hp := Block61696.hp775861, r := 567882, t := 232313, hrt := by decide, hc1 := Block61696.hc1775861, hpExp := Block61696.hpExp775861, ht := by decide },
  { original := ⟨61935, by norm_num⟩, p := 775871, hp := Block61696.hp775871, r := 297651, t := 406422, hrt := by decide, hc1 := Block61696.hc1775871, hpExp := Block61696.hpExp775871, ht := by decide },
  { original := ⟨61936, by norm_num⟩, p := 775889, hp := Block61696.hp775889, r := 260634, t := 733549, hrt := by decide, hc1 := Block61696.hc1775889, hpExp := Block61696.hpExp775889, ht := by decide },
  { original := ⟨61937, by norm_num⟩, p := 775889, hp := Block61696.hp775889, r := 519302, t := 64134, hrt := by decide, hc1 := Block61696.hc1775889, hpExp := Block61696.hpExp775889, ht := by decide },
  { original := ⟨61938, by norm_num⟩, p := 775889, hp := Block61696.hp775889, r := 713468, t := 754095, hrt := by decide, hc1 := Block61696.hc1775889, hpExp := Block61696.hpExp775889, ht := by decide },
  { original := ⟨61939, by norm_num⟩, p := 775919, hp := Block61696.hp775919, r := 421935, t := 466023, hrt := by decide, hc1 := Block61696.hc1775919, hpExp := Block61696.hpExp775919, ht := by decide },
  { original := ⟨61940, by norm_num⟩, p := 775919, hp := Block61696.hp775919, r := 540511, t := 199661, hrt := by decide, hc1 := Block61696.hc1775919, hpExp := Block61696.hpExp775919, ht := by decide },
  { original := ⟨61941, by norm_num⟩, p := 775919, hp := Block61696.hp775919, r := 659217, t := 110235, hrt := by decide, hc1 := Block61696.hc1775919, hpExp := Block61696.hpExp775919, ht := by decide },
  { original := ⟨61942, by norm_num⟩, p := 775937, hp := Block61696.hp775937, r := 609113, t := 686763, hrt := by decide, hc1 := Block61696.hc1775937, hpExp := Block61696.hpExp775937, ht := by decide },
  { original := ⟨61943, by norm_num⟩, p := 775939, hp := Block61696.hp775939, r := 130141, t := 644725, hrt := by decide, hc1 := Block61696.hc1775939, hpExp := Block61696.hpExp775939, ht := by decide },
  { original := ⟨61944, by norm_num⟩, p := 775939, hp := Block61696.hp775939, r := 424924, t := 633626, hrt := by decide, hc1 := Block61696.hc1775939, hpExp := Block61696.hpExp775939, ht := by decide },
  { original := ⟨61945, by norm_num⟩, p := 775939, hp := Block61696.hp775939, r := 628739, t := 273527, hrt := by decide, hc1 := Block61696.hc1775939, hpExp := Block61696.hpExp775939, ht := by decide },
  { original := ⟨61946, by norm_num⟩, p := 775949, hp := Block61696.hp775949, r := 209662, t := 370864, hrt := by decide, hc1 := Block61696.hc1775949, hpExp := Block61696.hpExp775949, ht := by decide },
  { original := ⟨61947, by norm_num⟩, p := 775949, hp := Block61696.hp775949, r := 353161, t := 240653, hrt := by decide, hc1 := Block61696.hc1775949, hpExp := Block61696.hpExp775949, ht := by decide },
  { original := ⟨61948, by norm_num⟩, p := 775949, hp := Block61696.hp775949, r := 523604, t := 164432, hrt := by decide, hc1 := Block61696.hc1775949, hpExp := Block61696.hpExp775949, ht := by decide },
  { original := ⟨61949, by norm_num⟩, p := 775963, hp := Block61696.hp775963, r := 572550, t := 767437, hrt := by decide, hc1 := Block61696.hc1775963, hpExp := Block61696.hpExp775963, ht := by decide },
  { original := ⟨61950, by norm_num⟩, p := 775987, hp := Block61696.hp775987, r := 169561, t := 670525, hrt := by decide, hc1 := Block61696.hc1775987, hpExp := Block61696.hpExp775987, ht := by decide },
  { original := ⟨61951, by norm_num⟩, p := 776029, hp := Block61696.hp776029, r := 495873, t := 155170, hrt := by decide, hc1 := Block61696.hc1776029, hpExp := Block61696.hpExp776029, ht := by decide },
  { original := ⟨61952, by norm_num⟩, p := 776047, hp := Block61696.hp776047, r := 222900, t := 437852, hrt := by decide, hc1 := Block61696.hc1776047, hpExp := Block61696.hpExp776047, ht := by decide },
  { original := ⟨61953, by norm_num⟩, p := 776059, hp := Block61696.hp776059, r := 22385, t := 332285, hrt := by decide, hc1 := Block61696.hc1776059, hpExp := Block61696.hpExp776059, ht := by decide },
  { original := ⟨61954, by norm_num⟩, p := 776059, hp := Block61696.hp776059, r := 267714, t := 118313, hrt := by decide, hc1 := Block61696.hc1776059, hpExp := Block61696.hpExp776059, ht := by decide },
  { original := ⟨61955, by norm_num⟩, p := 776059, hp := Block61696.hp776059, r := 618089, t := 325461, hrt := by decide, hc1 := Block61696.hc1776059, hpExp := Block61696.hpExp776059, ht := by decide },
  { original := ⟨61956, by norm_num⟩, p := 776077, hp := Block61696.hp776077, r := 277889, t := 213673, hrt := by decide, hc1 := Block61696.hc1776077, hpExp := Block61696.hpExp776077, ht := by decide },
  { original := ⟨61957, by norm_num⟩, p := 776099, hp := Block61696.hp776099, r := 674105, t := 639047, hrt := by decide, hc1 := Block61696.hc1776099, hpExp := Block61696.hpExp776099, ht := by decide },
  { original := ⟨61958, by norm_num⟩, p := 776119, hp := Block61696.hp776119, r := 274517, t := 516647, hrt := by decide, hc1 := Block61696.hc1776119, hpExp := Block61696.hpExp776119, ht := by decide },
  { original := ⟨61959, by norm_num⟩, p := 776137, hp := Block61696.hp776137, r := 248242, t := 561116, hrt := by decide, hc1 := Block61696.hc1776137, hpExp := Block61696.hpExp776137, ht := by decide },
  { original := ⟨61960, by norm_num⟩, p := 776143, hp := Block61696.hp776143, r := 78159, t := 430844, hrt := by decide, hc1 := Block61696.hc1776143, hpExp := Block61696.hpExp776143, ht := by decide },
  { original := ⟨61961, by norm_num⟩, p := 776143, hp := Block61696.hp776143, r := 114061, t := 482269, hrt := by decide, hc1 := Block61696.hc1776143, hpExp := Block61696.hpExp776143, ht := by decide },
  { original := ⟨61962, by norm_num⟩, p := 776143, hp := Block61696.hp776143, r := 220116, t := 639173, hrt := by decide, hc1 := Block61696.hc1776143, hpExp := Block61696.hpExp776143, ht := by decide },
  { original := ⟨61963, by norm_num⟩, p := 776173, hp := Block61696.hp776173, r := 649407, t := 101957, hrt := by decide, hc1 := Block61696.hc1776173, hpExp := Block61696.hpExp776173, ht := by decide },
  { original := ⟨61964, by norm_num⟩, p := 776177, hp := Block61696.hp776177, r := 157398, t := 635057, hrt := by decide, hc1 := Block61696.hc1776177, hpExp := Block61696.hpExp776177, ht := by decide },
  { original := ⟨61965, by norm_num⟩, p := 776179, hp := Block61696.hp776179, r := 400034, t := 580135, hrt := by decide, hc1 := Block61696.hc1776179, hpExp := Block61696.hpExp776179, ht := by decide },
  { original := ⟨61966, by norm_num⟩, p := 776183, hp := Block61696.hp776183, r := 639120, t := 626394, hrt := by decide, hc1 := Block61696.hc1776183, hpExp := Block61696.hpExp776183, ht := by decide },
  { original := ⟨61967, by norm_num⟩, p := 776201, hp := Block61696.hp776201, r := 450028, t := 2647, hrt := by decide, hc1 := Block61696.hc1776201, hpExp := Block61696.hpExp776201, ht := by decide },
  { original := ⟨61968, by norm_num⟩, p := 776219, hp := Block61696.hp776219, r := 87985, t := 201465, hrt := by decide, hc1 := Block61696.hc1776219, hpExp := Block61696.hpExp776219, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime61696 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert61696 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert61696_original : CertSeq 61696 cert61696 := by intro i; fin_cases i <;> rfl

theorem cert61696_rawRoot (i : Fin 256) : rawEval (cert61696 i).p (cert61696 i).r = 0 := by
  exact cert_rawRoot (cert61696 i)

@[simp] theorem prime61696_absNorm (i : Fin 256) :
    (prime61696 i).asIdeal.absNorm = (cert61696 i).p := by
  simp [prime61696]

@[simp] theorem prime61696_inertiaDeg (i : Fin 256) :
    (prime61696 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime61696]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert61696_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert61696_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime61696_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime61696_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
