import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block77568
theorem hp987383 : Nat.Prime 987383 := by norm_num
theorem hc1987383 : (K28Cubic.c1 : ZMod 987383) ≠ 0 := by decide
theorem hpExp987383 : ¬ 987383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 987383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp987391 : Nat.Prime 987391 := by norm_num
theorem hc1987391 : (K28Cubic.c1 : ZMod 987391) ≠ 0 := by decide
theorem hpExp987391 : ¬ 987391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 987391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp987457 : Nat.Prime 987457 := by norm_num
theorem hc1987457 : (K28Cubic.c1 : ZMod 987457) ≠ 0 := by decide
theorem hpExp987457 : ¬ 987457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 987457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp987463 : Nat.Prime 987463 := by norm_num
theorem hc1987463 : (K28Cubic.c1 : ZMod 987463) ≠ 0 := by decide
theorem hpExp987463 : ¬ 987463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 987463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp987491 : Nat.Prime 987491 := by norm_num
theorem hc1987491 : (K28Cubic.c1 : ZMod 987491) ≠ 0 := by decide
theorem hpExp987491 : ¬ 987491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 987491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp987509 : Nat.Prime 987509 := by norm_num
theorem hc1987509 : (K28Cubic.c1 : ZMod 987509) ≠ 0 := by decide
theorem hpExp987509 : ¬ 987509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 987509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp987523 : Nat.Prime 987523 := by norm_num
theorem hc1987523 : (K28Cubic.c1 : ZMod 987523) ≠ 0 := by decide
theorem hpExp987523 : ¬ 987523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 987523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp987533 : Nat.Prime 987533 := by norm_num
theorem hc1987533 : (K28Cubic.c1 : ZMod 987533) ≠ 0 := by decide
theorem hpExp987533 : ¬ 987533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 987533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp987587 : Nat.Prime 987587 := by norm_num
theorem hc1987587 : (K28Cubic.c1 : ZMod 987587) ≠ 0 := by decide
theorem hpExp987587 : ¬ 987587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 987587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp987593 : Nat.Prime 987593 := by norm_num
theorem hc1987593 : (K28Cubic.c1 : ZMod 987593) ≠ 0 := by decide
theorem hpExp987593 : ¬ 987593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 987593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp987607 : Nat.Prime 987607 := by norm_num
theorem hc1987607 : (K28Cubic.c1 : ZMod 987607) ≠ 0 := by decide
theorem hpExp987607 : ¬ 987607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 987607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp987631 : Nat.Prime 987631 := by norm_num
theorem hc1987631 : (K28Cubic.c1 : ZMod 987631) ≠ 0 := by decide
theorem hpExp987631 : ¬ 987631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 987631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp987659 : Nat.Prime 987659 := by norm_num
theorem hc1987659 : (K28Cubic.c1 : ZMod 987659) ≠ 0 := by decide
theorem hpExp987659 : ¬ 987659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 987659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp987697 : Nat.Prime 987697 := by norm_num
theorem hc1987697 : (K28Cubic.c1 : ZMod 987697) ≠ 0 := by decide
theorem hpExp987697 : ¬ 987697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 987697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp987713 : Nat.Prime 987713 := by norm_num
theorem hc1987713 : (K28Cubic.c1 : ZMod 987713) ≠ 0 := by decide
theorem hpExp987713 : ¬ 987713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 987713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp987739 : Nat.Prime 987739 := by norm_num
theorem hc1987739 : (K28Cubic.c1 : ZMod 987739) ≠ 0 := by decide
theorem hpExp987739 : ¬ 987739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 987739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp987797 : Nat.Prime 987797 := by norm_num
theorem hc1987797 : (K28Cubic.c1 : ZMod 987797) ≠ 0 := by decide
theorem hpExp987797 : ¬ 987797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 987797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp987809 : Nat.Prime 987809 := by norm_num
theorem hc1987809 : (K28Cubic.c1 : ZMod 987809) ≠ 0 := by decide
theorem hpExp987809 : ¬ 987809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 987809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp987821 : Nat.Prime 987821 := by norm_num
theorem hc1987821 : (K28Cubic.c1 : ZMod 987821) ≠ 0 := by decide
theorem hpExp987821 : ¬ 987821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 987821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp987869 : Nat.Prime 987869 := by norm_num
theorem hc1987869 : (K28Cubic.c1 : ZMod 987869) ≠ 0 := by decide
theorem hpExp987869 : ¬ 987869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 987869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp987929 : Nat.Prime 987929 := by norm_num
theorem hc1987929 : (K28Cubic.c1 : ZMod 987929) ≠ 0 := by decide
theorem hpExp987929 : ¬ 987929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 987929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp987941 : Nat.Prime 987941 := by norm_num
theorem hc1987941 : (K28Cubic.c1 : ZMod 987941) ≠ 0 := by decide
theorem hpExp987941 : ¬ 987941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 987941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp987971 : Nat.Prime 987971 := by norm_num
theorem hc1987971 : (K28Cubic.c1 : ZMod 987971) ≠ 0 := by decide
theorem hpExp987971 : ¬ 987971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 987971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp987979 : Nat.Prime 987979 := by norm_num
theorem hc1987979 : (K28Cubic.c1 : ZMod 987979) ≠ 0 := by decide
theorem hpExp987979 : ¬ 987979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 987979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp987991 : Nat.Prime 987991 := by norm_num
theorem hc1987991 : (K28Cubic.c1 : ZMod 987991) ≠ 0 := by decide
theorem hpExp987991 : ¬ 987991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 987991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp987997 : Nat.Prime 987997 := by norm_num
theorem hc1987997 : (K28Cubic.c1 : ZMod 987997) ≠ 0 := by decide
theorem hpExp987997 : ¬ 987997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 987997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp988007 : Nat.Prime 988007 := by norm_num
theorem hc1988007 : (K28Cubic.c1 : ZMod 988007) ≠ 0 := by decide
theorem hpExp988007 : ¬ 988007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 988007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp988021 : Nat.Prime 988021 := by norm_num
theorem hc1988021 : (K28Cubic.c1 : ZMod 988021) ≠ 0 := by decide
theorem hpExp988021 : ¬ 988021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 988021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp988033 : Nat.Prime 988033 := by norm_num
theorem hc1988033 : (K28Cubic.c1 : ZMod 988033) ≠ 0 := by decide
theorem hpExp988033 : ¬ 988033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 988033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp988051 : Nat.Prime 988051 := by norm_num
theorem hc1988051 : (K28Cubic.c1 : ZMod 988051) ≠ 0 := by decide
theorem hpExp988051 : ¬ 988051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 988051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp988067 : Nat.Prime 988067 := by norm_num
theorem hc1988067 : (K28Cubic.c1 : ZMod 988067) ≠ 0 := by decide
theorem hpExp988067 : ¬ 988067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 988067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp988093 : Nat.Prime 988093 := by norm_num
theorem hc1988093 : (K28Cubic.c1 : ZMod 988093) ≠ 0 := by decide
theorem hpExp988093 : ¬ 988093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 988093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp988109 : Nat.Prime 988109 := by norm_num
theorem hc1988109 : (K28Cubic.c1 : ZMod 988109) ≠ 0 := by decide
theorem hpExp988109 : ¬ 988109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 988109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp988111 : Nat.Prime 988111 := by norm_num
theorem hc1988111 : (K28Cubic.c1 : ZMod 988111) ≠ 0 := by decide
theorem hpExp988111 : ¬ 988111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 988111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp988147 : Nat.Prime 988147 := by norm_num
theorem hc1988147 : (K28Cubic.c1 : ZMod 988147) ≠ 0 := by decide
theorem hpExp988147 : ¬ 988147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 988147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp988157 : Nat.Prime 988157 := by norm_num
theorem hc1988157 : (K28Cubic.c1 : ZMod 988157) ≠ 0 := by decide
theorem hpExp988157 : ¬ 988157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 988157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp988199 : Nat.Prime 988199 := by norm_num
theorem hc1988199 : (K28Cubic.c1 : ZMod 988199) ≠ 0 := by decide
theorem hpExp988199 : ¬ 988199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 988199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp988217 : Nat.Prime 988217 := by norm_num
theorem hc1988217 : (K28Cubic.c1 : ZMod 988217) ≠ 0 := by decide
theorem hpExp988217 : ¬ 988217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 988217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp988219 : Nat.Prime 988219 := by norm_num
theorem hc1988219 : (K28Cubic.c1 : ZMod 988219) ≠ 0 := by decide
theorem hpExp988219 : ¬ 988219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 988219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp988243 : Nat.Prime 988243 := by norm_num
theorem hc1988243 : (K28Cubic.c1 : ZMod 988243) ≠ 0 := by decide
theorem hpExp988243 : ¬ 988243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 988243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp988279 : Nat.Prime 988279 := by norm_num
theorem hc1988279 : (K28Cubic.c1 : ZMod 988279) ≠ 0 := by decide
theorem hpExp988279 : ¬ 988279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 988279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp988297 : Nat.Prime 988297 := by norm_num
theorem hc1988297 : (K28Cubic.c1 : ZMod 988297) ≠ 0 := by decide
theorem hpExp988297 : ¬ 988297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 988297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp988321 : Nat.Prime 988321 := by norm_num
theorem hc1988321 : (K28Cubic.c1 : ZMod 988321) ≠ 0 := by decide
theorem hpExp988321 : ¬ 988321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 988321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp988417 : Nat.Prime 988417 := by norm_num
theorem hc1988417 : (K28Cubic.c1 : ZMod 988417) ≠ 0 := by decide
theorem hpExp988417 : ¬ 988417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 988417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp988483 : Nat.Prime 988483 := by norm_num
theorem hc1988483 : (K28Cubic.c1 : ZMod 988483) ≠ 0 := by decide
theorem hpExp988483 : ¬ 988483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 988483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp988501 : Nat.Prime 988501 := by norm_num
theorem hc1988501 : (K28Cubic.c1 : ZMod 988501) ≠ 0 := by decide
theorem hpExp988501 : ¬ 988501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 988501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp988511 : Nat.Prime 988511 := by norm_num
theorem hc1988511 : (K28Cubic.c1 : ZMod 988511) ≠ 0 := by decide
theorem hpExp988511 : ¬ 988511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 988511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp988549 : Nat.Prime 988549 := by norm_num
theorem hc1988549 : (K28Cubic.c1 : ZMod 988549) ≠ 0 := by decide
theorem hpExp988549 : ¬ 988549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 988549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp988579 : Nat.Prime 988579 := by norm_num
theorem hc1988579 : (K28Cubic.c1 : ZMod 988579) ≠ 0 := by decide
theorem hpExp988579 : ¬ 988579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 988579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp988583 : Nat.Prime 988583 := by norm_num
theorem hc1988583 : (K28Cubic.c1 : ZMod 988583) ≠ 0 := by decide
theorem hpExp988583 : ¬ 988583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 988583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp988607 : Nat.Prime 988607 := by norm_num
theorem hc1988607 : (K28Cubic.c1 : ZMod 988607) ≠ 0 := by decide
theorem hpExp988607 : ¬ 988607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 988607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp988651 : Nat.Prime 988651 := by norm_num
theorem hc1988651 : (K28Cubic.c1 : ZMod 988651) ≠ 0 := by decide
theorem hpExp988651 : ¬ 988651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 988651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp988661 : Nat.Prime 988661 := by norm_num
theorem hc1988661 : (K28Cubic.c1 : ZMod 988661) ≠ 0 := by decide
theorem hpExp988661 : ¬ 988661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 988661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp988681 : Nat.Prime 988681 := by norm_num
theorem hc1988681 : (K28Cubic.c1 : ZMod 988681) ≠ 0 := by decide
theorem hpExp988681 : ¬ 988681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 988681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp988693 : Nat.Prime 988693 := by norm_num
theorem hc1988693 : (K28Cubic.c1 : ZMod 988693) ≠ 0 := by decide
theorem hpExp988693 : ¬ 988693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 988693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp988727 : Nat.Prime 988727 := by norm_num
theorem hc1988727 : (K28Cubic.c1 : ZMod 988727) ≠ 0 := by decide
theorem hpExp988727 : ¬ 988727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 988727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp988733 : Nat.Prime 988733 := by norm_num
theorem hc1988733 : (K28Cubic.c1 : ZMod 988733) ≠ 0 := by decide
theorem hpExp988733 : ¬ 988733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 988733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp988759 : Nat.Prime 988759 := by norm_num
theorem hc1988759 : (K28Cubic.c1 : ZMod 988759) ≠ 0 := by decide
theorem hpExp988759 : ¬ 988759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 988759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp988763 : Nat.Prime 988763 := by norm_num
theorem hc1988763 : (K28Cubic.c1 : ZMod 988763) ≠ 0 := by decide
theorem hpExp988763 : ¬ 988763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 988763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp988789 : Nat.Prime 988789 := by norm_num
theorem hc1988789 : (K28Cubic.c1 : ZMod 988789) ≠ 0 := by decide
theorem hpExp988789 : ¬ 988789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 988789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp988829 : Nat.Prime 988829 := by norm_num
theorem hc1988829 : (K28Cubic.c1 : ZMod 988829) ≠ 0 := by decide
theorem hpExp988829 : ¬ 988829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 988829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp988849 : Nat.Prime 988849 := by norm_num
theorem hc1988849 : (K28Cubic.c1 : ZMod 988849) ≠ 0 := by decide
theorem hpExp988849 : ¬ 988849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 988849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp988877 : Nat.Prime 988877 := by norm_num
theorem hc1988877 : (K28Cubic.c1 : ZMod 988877) ≠ 0 := by decide
theorem hpExp988877 : ¬ 988877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 988877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp988901 : Nat.Prime 988901 := by norm_num
theorem hc1988901 : (K28Cubic.c1 : ZMod 988901) ≠ 0 := by decide
theorem hpExp988901 : ¬ 988901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 988901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp988909 : Nat.Prime 988909 := by norm_num
theorem hc1988909 : (K28Cubic.c1 : ZMod 988909) ≠ 0 := by decide
theorem hpExp988909 : ¬ 988909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 988909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp988937 : Nat.Prime 988937 := by norm_num
theorem hc1988937 : (K28Cubic.c1 : ZMod 988937) ≠ 0 := by decide
theorem hpExp988937 : ¬ 988937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 988937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp988963 : Nat.Prime 988963 := by norm_num
theorem hc1988963 : (K28Cubic.c1 : ZMod 988963) ≠ 0 := by decide
theorem hpExp988963 : ¬ 988963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 988963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp989011 : Nat.Prime 989011 := by norm_num
theorem hc1989011 : (K28Cubic.c1 : ZMod 989011) ≠ 0 := by decide
theorem hpExp989011 : ¬ 989011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 989011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp989029 : Nat.Prime 989029 := by norm_num
theorem hc1989029 : (K28Cubic.c1 : ZMod 989029) ≠ 0 := by decide
theorem hpExp989029 : ¬ 989029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 989029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp989059 : Nat.Prime 989059 := by norm_num
theorem hc1989059 : (K28Cubic.c1 : ZMod 989059) ≠ 0 := by decide
theorem hpExp989059 : ¬ 989059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 989059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp989081 : Nat.Prime 989081 := by norm_num
theorem hc1989081 : (K28Cubic.c1 : ZMod 989081) ≠ 0 := by decide
theorem hpExp989081 : ¬ 989081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 989081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp989123 : Nat.Prime 989123 := by norm_num
theorem hc1989123 : (K28Cubic.c1 : ZMod 989123) ≠ 0 := by decide
theorem hpExp989123 : ¬ 989123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 989123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp989173 : Nat.Prime 989173 := by norm_num
theorem hc1989173 : (K28Cubic.c1 : ZMod 989173) ≠ 0 := by decide
theorem hpExp989173 : ¬ 989173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 989173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp989231 : Nat.Prime 989231 := by norm_num
theorem hc1989231 : (K28Cubic.c1 : ZMod 989231) ≠ 0 := by decide
theorem hpExp989231 : ¬ 989231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 989231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp989239 : Nat.Prime 989239 := by norm_num
theorem hc1989239 : (K28Cubic.c1 : ZMod 989239) ≠ 0 := by decide
theorem hpExp989239 : ¬ 989239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 989239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp989249 : Nat.Prime 989249 := by norm_num
theorem hc1989249 : (K28Cubic.c1 : ZMod 989249) ≠ 0 := by decide
theorem hpExp989249 : ¬ 989249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 989249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp989251 : Nat.Prime 989251 := by norm_num
theorem hc1989251 : (K28Cubic.c1 : ZMod 989251) ≠ 0 := by decide
theorem hpExp989251 : ¬ 989251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 989251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp989293 : Nat.Prime 989293 := by norm_num
theorem hc1989293 : (K28Cubic.c1 : ZMod 989293) ≠ 0 := by decide
theorem hpExp989293 : ¬ 989293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 989293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp989309 : Nat.Prime 989309 := by norm_num
theorem hc1989309 : (K28Cubic.c1 : ZMod 989309) ≠ 0 := by decide
theorem hpExp989309 : ¬ 989309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 989309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp989323 : Nat.Prime 989323 := by norm_num
theorem hc1989323 : (K28Cubic.c1 : ZMod 989323) ≠ 0 := by decide
theorem hpExp989323 : ¬ 989323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 989323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp989327 : Nat.Prime 989327 := by norm_num
theorem hc1989327 : (K28Cubic.c1 : ZMod 989327) ≠ 0 := by decide
theorem hpExp989327 : ¬ 989327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 989327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp989347 : Nat.Prime 989347 := by norm_num
theorem hc1989347 : (K28Cubic.c1 : ZMod 989347) ≠ 0 := by decide
theorem hpExp989347 : ¬ 989347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 989347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp989377 : Nat.Prime 989377 := by norm_num
theorem hc1989377 : (K28Cubic.c1 : ZMod 989377) ≠ 0 := by decide
theorem hpExp989377 : ¬ 989377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 989377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp989381 : Nat.Prime 989381 := by norm_num
theorem hc1989381 : (K28Cubic.c1 : ZMod 989381) ≠ 0 := by decide
theorem hpExp989381 : ¬ 989381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 989381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp989411 : Nat.Prime 989411 := by norm_num
theorem hc1989411 : (K28Cubic.c1 : ZMod 989411) ≠ 0 := by decide
theorem hpExp989411 : ¬ 989411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 989411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp989419 : Nat.Prime 989419 := by norm_num
theorem hc1989419 : (K28Cubic.c1 : ZMod 989419) ≠ 0 := by decide
theorem hpExp989419 : ¬ 989419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 989419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp989423 : Nat.Prime 989423 := by norm_num
theorem hc1989423 : (K28Cubic.c1 : ZMod 989423) ≠ 0 := by decide
theorem hpExp989423 : ¬ 989423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 989423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp989441 : Nat.Prime 989441 := by norm_num
theorem hc1989441 : (K28Cubic.c1 : ZMod 989441) ≠ 0 := by decide
theorem hpExp989441 : ¬ 989441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 989441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp989467 : Nat.Prime 989467 := by norm_num
theorem hc1989467 : (K28Cubic.c1 : ZMod 989467) ≠ 0 := by decide
theorem hpExp989467 : ¬ 989467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 989467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp989507 : Nat.Prime 989507 := by norm_num
theorem hc1989507 : (K28Cubic.c1 : ZMod 989507) ≠ 0 := by decide
theorem hpExp989507 : ¬ 989507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 989507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp989533 : Nat.Prime 989533 := by norm_num
theorem hc1989533 : (K28Cubic.c1 : ZMod 989533) ≠ 0 := by decide
theorem hpExp989533 : ¬ 989533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 989533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp989557 : Nat.Prime 989557 := by norm_num
theorem hc1989557 : (K28Cubic.c1 : ZMod 989557) ≠ 0 := by decide
theorem hpExp989557 : ¬ 989557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 989557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp989561 : Nat.Prime 989561 := by norm_num
theorem hc1989561 : (K28Cubic.c1 : ZMod 989561) ≠ 0 := by decide
theorem hpExp989561 : ¬ 989561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 989561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp989581 : Nat.Prime 989581 := by norm_num
theorem hc1989581 : (K28Cubic.c1 : ZMod 989581) ≠ 0 := by decide
theorem hpExp989581 : ¬ 989581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 989581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp989629 : Nat.Prime 989629 := by norm_num
theorem hc1989629 : (K28Cubic.c1 : ZMod 989629) ≠ 0 := by decide
theorem hpExp989629 : ¬ 989629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 989629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp989663 : Nat.Prime 989663 := by norm_num
theorem hc1989663 : (K28Cubic.c1 : ZMod 989663) ≠ 0 := by decide
theorem hpExp989663 : ¬ 989663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 989663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp989671 : Nat.Prime 989671 := by norm_num
theorem hc1989671 : (K28Cubic.c1 : ZMod 989671) ≠ 0 := by decide
theorem hpExp989671 : ¬ 989671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 989671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp989719 : Nat.Prime 989719 := by norm_num
theorem hc1989719 : (K28Cubic.c1 : ZMod 989719) ≠ 0 := by decide
theorem hpExp989719 : ¬ 989719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 989719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp989743 : Nat.Prime 989743 := by norm_num
theorem hc1989743 : (K28Cubic.c1 : ZMod 989743) ≠ 0 := by decide
theorem hpExp989743 : ¬ 989743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 989743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp989761 : Nat.Prime 989761 := by norm_num
theorem hc1989761 : (K28Cubic.c1 : ZMod 989761) ≠ 0 := by decide
theorem hpExp989761 : ¬ 989761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 989761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp989783 : Nat.Prime 989783 := by norm_num
theorem hc1989783 : (K28Cubic.c1 : ZMod 989783) ≠ 0 := by decide
theorem hpExp989783 : ¬ 989783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 989783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp989797 : Nat.Prime 989797 := by norm_num
theorem hc1989797 : (K28Cubic.c1 : ZMod 989797) ≠ 0 := by decide
theorem hpExp989797 : ¬ 989797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 989797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp989803 : Nat.Prime 989803 := by norm_num
theorem hc1989803 : (K28Cubic.c1 : ZMod 989803) ≠ 0 := by decide
theorem hpExp989803 : ¬ 989803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 989803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp989827 : Nat.Prime 989827 := by norm_num
theorem hc1989827 : (K28Cubic.c1 : ZMod 989827) ≠ 0 := by decide
theorem hpExp989827 : ¬ 989827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 989827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp989831 : Nat.Prime 989831 := by norm_num
theorem hc1989831 : (K28Cubic.c1 : ZMod 989831) ≠ 0 := by decide
theorem hpExp989831 : ¬ 989831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 989831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp989839 : Nat.Prime 989839 := by norm_num
theorem hc1989839 : (K28Cubic.c1 : ZMod 989839) ≠ 0 := by decide
theorem hpExp989839 : ¬ 989839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 989839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp989869 : Nat.Prime 989869 := by norm_num
theorem hc1989869 : (K28Cubic.c1 : ZMod 989869) ≠ 0 := by decide
theorem hpExp989869 : ¬ 989869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 989869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp989873 : Nat.Prime 989873 := by norm_num
theorem hc1989873 : (K28Cubic.c1 : ZMod 989873) ≠ 0 := by decide
theorem hpExp989873 : ¬ 989873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 989873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp989887 : Nat.Prime 989887 := by norm_num
theorem hc1989887 : (K28Cubic.c1 : ZMod 989887) ≠ 0 := by decide
theorem hpExp989887 : ¬ 989887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 989887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp989917 : Nat.Prime 989917 := by norm_num
theorem hc1989917 : (K28Cubic.c1 : ZMod 989917) ≠ 0 := by decide
theorem hpExp989917 : ¬ 989917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 989917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp989921 : Nat.Prime 989921 := by norm_num
theorem hc1989921 : (K28Cubic.c1 : ZMod 989921) ≠ 0 := by decide
theorem hpExp989921 : ¬ 989921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 989921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp989939 : Nat.Prime 989939 := by norm_num
theorem hc1989939 : (K28Cubic.c1 : ZMod 989939) ≠ 0 := by decide
theorem hpExp989939 : ¬ 989939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 989939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp989959 : Nat.Prime 989959 := by norm_num
theorem hc1989959 : (K28Cubic.c1 : ZMod 989959) ≠ 0 := by decide
theorem hpExp989959 : ¬ 989959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 989959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp989981 : Nat.Prime 989981 := by norm_num
theorem hc1989981 : (K28Cubic.c1 : ZMod 989981) ≠ 0 := by decide
theorem hpExp989981 : ¬ 989981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 989981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp989999 : Nat.Prime 989999 := by norm_num
theorem hc1989999 : (K28Cubic.c1 : ZMod 989999) ≠ 0 := by decide
theorem hpExp989999 : ¬ 989999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 989999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp990013 : Nat.Prime 990013 := by norm_num
theorem hc1990013 : (K28Cubic.c1 : ZMod 990013) ≠ 0 := by decide
theorem hpExp990013 : ¬ 990013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 990013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp990023 : Nat.Prime 990023 := by norm_num
theorem hc1990023 : (K28Cubic.c1 : ZMod 990023) ≠ 0 := by decide
theorem hpExp990023 : ¬ 990023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 990023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp990037 : Nat.Prime 990037 := by norm_num
theorem hc1990037 : (K28Cubic.c1 : ZMod 990037) ≠ 0 := by decide
theorem hpExp990037 : ¬ 990037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 990037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp990151 : Nat.Prime 990151 := by norm_num
theorem hc1990151 : (K28Cubic.c1 : ZMod 990151) ≠ 0 := by decide
theorem hpExp990151 : ¬ 990151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 990151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp990163 : Nat.Prime 990163 := by norm_num
theorem hc1990163 : (K28Cubic.c1 : ZMod 990163) ≠ 0 := by decide
theorem hpExp990163 : ¬ 990163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 990163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp990169 : Nat.Prime 990169 := by norm_num
theorem hc1990169 : (K28Cubic.c1 : ZMod 990169) ≠ 0 := by decide
theorem hpExp990169 : ¬ 990169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 990169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp990181 : Nat.Prime 990181 := by norm_num
theorem hc1990181 : (K28Cubic.c1 : ZMod 990181) ≠ 0 := by decide
theorem hpExp990181 : ¬ 990181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 990181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp990211 : Nat.Prime 990211 := by norm_num
theorem hc1990211 : (K28Cubic.c1 : ZMod 990211) ≠ 0 := by decide
theorem hpExp990211 : ¬ 990211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 990211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp990239 : Nat.Prime 990239 := by norm_num
theorem hc1990239 : (K28Cubic.c1 : ZMod 990239) ≠ 0 := by decide
theorem hpExp990239 : ¬ 990239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 990239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp990259 : Nat.Prime 990259 := by norm_num
theorem hc1990259 : (K28Cubic.c1 : ZMod 990259) ≠ 0 := by decide
theorem hpExp990259 : ¬ 990259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 990259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp990281 : Nat.Prime 990281 := by norm_num
theorem hc1990281 : (K28Cubic.c1 : ZMod 990281) ≠ 0 := by decide
theorem hpExp990281 : ¬ 990281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 990281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp990287 : Nat.Prime 990287 := by norm_num
theorem hc1990287 : (K28Cubic.c1 : ZMod 990287) ≠ 0 := by decide
theorem hpExp990287 : ¬ 990287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 990287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp990313 : Nat.Prime 990313 := by norm_num
theorem hc1990313 : (K28Cubic.c1 : ZMod 990313) ≠ 0 := by decide
theorem hpExp990313 : ¬ 990313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 990313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp990323 : Nat.Prime 990323 := by norm_num
theorem hc1990323 : (K28Cubic.c1 : ZMod 990323) ≠ 0 := by decide
theorem hpExp990323 : ¬ 990323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 990323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp990331 : Nat.Prime 990331 := by norm_num
theorem hc1990331 : (K28Cubic.c1 : ZMod 990331) ≠ 0 := by decide
theorem hpExp990331 : ¬ 990331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 990331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp990349 : Nat.Prime 990349 := by norm_num
theorem hc1990349 : (K28Cubic.c1 : ZMod 990349) ≠ 0 := by decide
theorem hpExp990349 : ¬ 990349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 990349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp990361 : Nat.Prime 990361 := by norm_num
theorem hc1990361 : (K28Cubic.c1 : ZMod 990361) ≠ 0 := by decide
theorem hpExp990361 : ¬ 990361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 990361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp990377 : Nat.Prime 990377 := by norm_num
theorem hc1990377 : (K28Cubic.c1 : ZMod 990377) ≠ 0 := by decide
theorem hpExp990377 : ¬ 990377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 990377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp990383 : Nat.Prime 990383 := by norm_num
theorem hc1990383 : (K28Cubic.c1 : ZMod 990383) ≠ 0 := by decide
theorem hpExp990383 : ¬ 990383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 990383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp990389 : Nat.Prime 990389 := by norm_num
theorem hc1990389 : (K28Cubic.c1 : ZMod 990389) ≠ 0 := by decide
theorem hpExp990389 : ¬ 990389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 990389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp990469 : Nat.Prime 990469 := by norm_num
theorem hc1990469 : (K28Cubic.c1 : ZMod 990469) ≠ 0 := by decide
theorem hpExp990469 : ¬ 990469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 990469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp990487 : Nat.Prime 990487 := by norm_num
theorem hc1990487 : (K28Cubic.c1 : ZMod 990487) ≠ 0 := by decide
theorem hpExp990487 : ¬ 990487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 990487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp990503 : Nat.Prime 990503 := by norm_num
theorem hc1990503 : (K28Cubic.c1 : ZMod 990503) ≠ 0 := by decide
theorem hpExp990503 : ¬ 990503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 990503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp990511 : Nat.Prime 990511 := by norm_num
theorem hc1990511 : (K28Cubic.c1 : ZMod 990511) ≠ 0 := by decide
theorem hpExp990511 : ¬ 990511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 990511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp990529 : Nat.Prime 990529 := by norm_num
theorem hc1990529 : (K28Cubic.c1 : ZMod 990529) ≠ 0 := by decide
theorem hpExp990529 : ¬ 990529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 990529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp990547 : Nat.Prime 990547 := by norm_num
theorem hc1990547 : (K28Cubic.c1 : ZMod 990547) ≠ 0 := by decide
theorem hpExp990547 : ¬ 990547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 990547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp990559 : Nat.Prime 990559 := by norm_num
theorem hc1990559 : (K28Cubic.c1 : ZMod 990559) ≠ 0 := by decide
theorem hpExp990559 : ¬ 990559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 990559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp990593 : Nat.Prime 990593 := by norm_num
theorem hc1990593 : (K28Cubic.c1 : ZMod 990593) ≠ 0 := by decide
theorem hpExp990593 : ¬ 990593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 990593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp990631 : Nat.Prime 990631 := by norm_num
theorem hc1990631 : (K28Cubic.c1 : ZMod 990631) ≠ 0 := by decide
theorem hpExp990631 : ¬ 990631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 990631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp990643 : Nat.Prime 990643 := by norm_num
theorem hc1990643 : (K28Cubic.c1 : ZMod 990643) ≠ 0 := by decide
theorem hpExp990643 : ¬ 990643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 990643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp990673 : Nat.Prime 990673 := by norm_num
theorem hc1990673 : (K28Cubic.c1 : ZMod 990673) ≠ 0 := by decide
theorem hpExp990673 : ¬ 990673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 990673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp990707 : Nat.Prime 990707 := by norm_num
theorem hc1990707 : (K28Cubic.c1 : ZMod 990707) ≠ 0 := by decide
theorem hpExp990707 : ¬ 990707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 990707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp990733 : Nat.Prime 990733 := by norm_num
theorem hc1990733 : (K28Cubic.c1 : ZMod 990733) ≠ 0 := by decide
theorem hpExp990733 : ¬ 990733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 990733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp990761 : Nat.Prime 990761 := by norm_num
theorem hc1990761 : (K28Cubic.c1 : ZMod 990761) ≠ 0 := by decide
theorem hpExp990761 : ¬ 990761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 990761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp990767 : Nat.Prime 990767 := by norm_num
theorem hc1990767 : (K28Cubic.c1 : ZMod 990767) ≠ 0 := by decide
theorem hpExp990767 : ¬ 990767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 990767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp990797 : Nat.Prime 990797 := by norm_num
theorem hc1990797 : (K28Cubic.c1 : ZMod 990797) ≠ 0 := by decide
theorem hpExp990797 : ¬ 990797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 990797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp990799 : Nat.Prime 990799 := by norm_num
theorem hc1990799 : (K28Cubic.c1 : ZMod 990799) ≠ 0 := by decide
theorem hpExp990799 : ¬ 990799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 990799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp990809 : Nat.Prime 990809 := by norm_num
theorem hc1990809 : (K28Cubic.c1 : ZMod 990809) ≠ 0 := by decide
theorem hpExp990809 : ¬ 990809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 990809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp990851 : Nat.Prime 990851 := by norm_num
theorem hc1990851 : (K28Cubic.c1 : ZMod 990851) ≠ 0 := by decide
theorem hpExp990851 : ¬ 990851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 990851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp990881 : Nat.Prime 990881 := by norm_num
theorem hc1990881 : (K28Cubic.c1 : ZMod 990881) ≠ 0 := by decide
theorem hpExp990881 : ¬ 990881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 990881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp990889 : Nat.Prime 990889 := by norm_num
theorem hc1990889 : (K28Cubic.c1 : ZMod 990889) ≠ 0 := by decide
theorem hpExp990889 : ¬ 990889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 990889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp990893 : Nat.Prime 990893 := by norm_num
theorem hc1990893 : (K28Cubic.c1 : ZMod 990893) ≠ 0 := by decide
theorem hpExp990893 : ¬ 990893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 990893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp990917 : Nat.Prime 990917 := by norm_num
theorem hc1990917 : (K28Cubic.c1 : ZMod 990917) ≠ 0 := by decide
theorem hpExp990917 : ¬ 990917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 990917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp990923 : Nat.Prime 990923 := by norm_num
theorem hc1990923 : (K28Cubic.c1 : ZMod 990923) ≠ 0 := by decide
theorem hpExp990923 : ¬ 990923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 990923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp990961 : Nat.Prime 990961 := by norm_num
theorem hc1990961 : (K28Cubic.c1 : ZMod 990961) ≠ 0 := by decide
theorem hpExp990961 : ¬ 990961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 990961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp990967 : Nat.Prime 990967 := by norm_num
theorem hc1990967 : (K28Cubic.c1 : ZMod 990967) ≠ 0 := by decide
theorem hpExp990967 : ¬ 990967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 990967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp990973 : Nat.Prime 990973 := by norm_num
theorem hc1990973 : (K28Cubic.c1 : ZMod 990973) ≠ 0 := by decide
theorem hpExp990973 : ¬ 990973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 990973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp990989 : Nat.Prime 990989 := by norm_num
theorem hc1990989 : (K28Cubic.c1 : ZMod 990989) ≠ 0 := by decide
theorem hpExp990989 : ¬ 990989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 990989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp991009 : Nat.Prime 991009 := by norm_num
theorem hc1991009 : (K28Cubic.c1 : ZMod 991009) ≠ 0 := by decide
theorem hpExp991009 : ¬ 991009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 991009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp991027 : Nat.Prime 991027 := by norm_num
theorem hc1991027 : (K28Cubic.c1 : ZMod 991027) ≠ 0 := by decide
theorem hpExp991027 : ¬ 991027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 991027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp991031 : Nat.Prime 991031 := by norm_num
theorem hc1991031 : (K28Cubic.c1 : ZMod 991031) ≠ 0 := by decide
theorem hpExp991031 : ¬ 991031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 991031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp991037 : Nat.Prime 991037 := by norm_num
theorem hc1991037 : (K28Cubic.c1 : ZMod 991037) ≠ 0 := by decide
theorem hpExp991037 : ¬ 991037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 991037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp991043 : Nat.Prime 991043 := by norm_num
theorem hc1991043 : (K28Cubic.c1 : ZMod 991043) ≠ 0 := by decide
theorem hpExp991043 : ¬ 991043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 991043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp991073 : Nat.Prime 991073 := by norm_num
theorem hc1991073 : (K28Cubic.c1 : ZMod 991073) ≠ 0 := by decide
theorem hpExp991073 : ¬ 991073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 991073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp991079 : Nat.Prime 991079 := by norm_num
theorem hc1991079 : (K28Cubic.c1 : ZMod 991079) ≠ 0 := by decide
theorem hpExp991079 : ¬ 991079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 991079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp991127 : Nat.Prime 991127 := by norm_num
theorem hc1991127 : (K28Cubic.c1 : ZMod 991127) ≠ 0 := by decide
theorem hpExp991127 : ¬ 991127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 991127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block77568

/-- Raw-root certificates 77568 through 77823; original columns are stored explicitly. -/
def cert77568 : Fin 256 → RootCert := ![
  { original := ⟨77585, by norm_num⟩, p := 987383, hp := Block77568.hp987383, r := 171338, t := 388463, hrt := by decide, hc1 := Block77568.hc1987383, hpExp := Block77568.hpExp987383, ht := by decide },
  { original := ⟨77586, by norm_num⟩, p := 987383, hp := Block77568.hp987383, r := 278458, t := 90006, hrt := by decide, hc1 := Block77568.hc1987383, hpExp := Block77568.hpExp987383, ht := by decide },
  { original := ⟨77587, by norm_num⟩, p := 987383, hp := Block77568.hp987383, r := 416550, t := 508914, hrt := by decide, hc1 := Block77568.hc1987383, hpExp := Block77568.hpExp987383, ht := by decide },
  { original := ⟨77588, by norm_num⟩, p := 987391, hp := Block77568.hp987391, r := 340530, t := 56796, hrt := by decide, hc1 := Block77568.hc1987391, hpExp := Block77568.hpExp987391, ht := by decide },
  { original := ⟨77589, by norm_num⟩, p := 987457, hp := Block77568.hp987457, r := 507305, t := 654365, hrt := by decide, hc1 := Block77568.hc1987457, hpExp := Block77568.hpExp987457, ht := by decide },
  { original := ⟨77590, by norm_num⟩, p := 987463, hp := Block77568.hp987463, r := 914377, t := 968814, hrt := by decide, hc1 := Block77568.hc1987463, hpExp := Block77568.hpExp987463, ht := by decide },
  { original := ⟨77591, by norm_num⟩, p := 987491, hp := Block77568.hp987491, r := 281179, t := 320382, hrt := by decide, hc1 := Block77568.hc1987491, hpExp := Block77568.hpExp987491, ht := by decide },
  { original := ⟨77592, by norm_num⟩, p := 987509, hp := Block77568.hp987509, r := 14418, t := 840974, hrt := by decide, hc1 := Block77568.hc1987509, hpExp := Block77568.hpExp987509, ht := by decide },
  { original := ⟨77593, by norm_num⟩, p := 987509, hp := Block77568.hp987509, r := 208310, t := 671209, hrt := by decide, hc1 := Block77568.hc1987509, hpExp := Block77568.hpExp987509, ht := by decide },
  { original := ⟨77594, by norm_num⟩, p := 987509, hp := Block77568.hp987509, r := 670994, t := 462835, hrt := by decide, hc1 := Block77568.hc1987509, hpExp := Block77568.hpExp987509, ht := by decide },
  { original := ⟨77595, by norm_num⟩, p := 987523, hp := Block77568.hp987523, r := 85087, t := 61320, hrt := by decide, hc1 := Block77568.hc1987523, hpExp := Block77568.hpExp987523, ht := by decide },
  { original := ⟨77596, by norm_num⟩, p := 987533, hp := Block77568.hp987533, r := 264154, t := 903466, hrt := by decide, hc1 := Block77568.hc1987533, hpExp := Block77568.hpExp987533, ht := by decide },
  { original := ⟨77597, by norm_num⟩, p := 987587, hp := Block77568.hp987587, r := 795026, t := 893763, hrt := by decide, hc1 := Block77568.hc1987587, hpExp := Block77568.hpExp987587, ht := by decide },
  { original := ⟨77598, by norm_num⟩, p := 987593, hp := Block77568.hp987593, r := 962783, t := 294433, hrt := by decide, hc1 := Block77568.hc1987593, hpExp := Block77568.hpExp987593, ht := by decide },
  { original := ⟨77599, by norm_num⟩, p := 987607, hp := Block77568.hp987607, r := 528547, t := 139775, hrt := by decide, hc1 := Block77568.hc1987607, hpExp := Block77568.hpExp987607, ht := by decide },
  { original := ⟨77600, by norm_num⟩, p := 987607, hp := Block77568.hp987607, r := 622599, t := 23069, hrt := by decide, hc1 := Block77568.hc1987607, hpExp := Block77568.hpExp987607, ht := by decide },
  { original := ⟨77601, by norm_num⟩, p := 987607, hp := Block77568.hp987607, r := 711089, t := 824763, hrt := by decide, hc1 := Block77568.hc1987607, hpExp := Block77568.hpExp987607, ht := by decide },
  { original := ⟨77602, by norm_num⟩, p := 987631, hp := Block77568.hp987631, r := 125289, t := 959657, hrt := by decide, hc1 := Block77568.hc1987631, hpExp := Block77568.hpExp987631, ht := by decide },
  { original := ⟨77603, by norm_num⟩, p := 987659, hp := Block77568.hp987659, r := 427248, t := 563190, hrt := by decide, hc1 := Block77568.hc1987659, hpExp := Block77568.hpExp987659, ht := by decide },
  { original := ⟨77604, by norm_num⟩, p := 987659, hp := Block77568.hp987659, r := 427697, t := 567098, hrt := by decide, hc1 := Block77568.hc1987659, hpExp := Block77568.hpExp987659, ht := by decide },
  { original := ⟨77605, by norm_num⟩, p := 987659, hp := Block77568.hp987659, r := 743695, t := 845030, hrt := by decide, hc1 := Block77568.hc1987659, hpExp := Block77568.hpExp987659, ht := by decide },
  { original := ⟨77606, by norm_num⟩, p := 987697, hp := Block77568.hp987697, r := 575131, t := 516772, hrt := by decide, hc1 := Block77568.hc1987697, hpExp := Block77568.hpExp987697, ht := by decide },
  { original := ⟨77607, by norm_num⟩, p := 987713, hp := Block77568.hp987713, r := 778758, t := 745501, hrt := by decide, hc1 := Block77568.hc1987713, hpExp := Block77568.hpExp987713, ht := by decide },
  { original := ⟨77608, by norm_num⟩, p := 987739, hp := Block77568.hp987739, r := 480909, t := 480890, hrt := by decide, hc1 := Block77568.hc1987739, hpExp := Block77568.hpExp987739, ht := by decide },
  { original := ⟨77609, by norm_num⟩, p := 987797, hp := Block77568.hp987797, r := 315744, t := 439418, hrt := by decide, hc1 := Block77568.hc1987797, hpExp := Block77568.hpExp987797, ht := by decide },
  { original := ⟨77610, by norm_num⟩, p := 987809, hp := Block77568.hp987809, r := 25775, t := 681995, hrt := by decide, hc1 := Block77568.hc1987809, hpExp := Block77568.hpExp987809, ht := by decide },
  { original := ⟨77611, by norm_num⟩, p := 987821, hp := Block77568.hp987821, r := 78783, t := 19174, hrt := by decide, hc1 := Block77568.hc1987821, hpExp := Block77568.hpExp987821, ht := by decide },
  { original := ⟨77612, by norm_num⟩, p := 987821, hp := Block77568.hp987821, r := 574566, t := 139769, hrt := by decide, hc1 := Block77568.hc1987821, hpExp := Block77568.hpExp987821, ht := by decide },
  { original := ⟨77613, by norm_num⟩, p := 987821, hp := Block77568.hp987821, r := 709834, t := 828878, hrt := by decide, hc1 := Block77568.hc1987821, hpExp := Block77568.hpExp987821, ht := by decide },
  { original := ⟨77614, by norm_num⟩, p := 987869, hp := Block77568.hp987869, r := 95418, t := 483952, hrt := by decide, hc1 := Block77568.hc1987869, hpExp := Block77568.hpExp987869, ht := by decide },
  { original := ⟨77615, by norm_num⟩, p := 987869, hp := Block77568.hp987869, r := 387594, t := 779833, hrt := by decide, hc1 := Block77568.hc1987869, hpExp := Block77568.hpExp987869, ht := by decide },
  { original := ⟨77616, by norm_num⟩, p := 987869, hp := Block77568.hp987869, r := 437954, t := 711953, hrt := by decide, hc1 := Block77568.hc1987869, hpExp := Block77568.hpExp987869, ht := by decide },
  { original := ⟨77617, by norm_num⟩, p := 987929, hp := Block77568.hp987929, r := 449743, t := 522576, hrt := by decide, hc1 := Block77568.hc1987929, hpExp := Block77568.hpExp987929, ht := by decide },
  { original := ⟨77618, by norm_num⟩, p := 987929, hp := Block77568.hp987929, r := 452630, t := 19770, hrt := by decide, hc1 := Block77568.hc1987929, hpExp := Block77568.hpExp987929, ht := by decide },
  { original := ⟨77619, by norm_num⟩, p := 987929, hp := Block77568.hp987929, r := 471643, t := 445583, hrt := by decide, hc1 := Block77568.hc1987929, hpExp := Block77568.hpExp987929, ht := by decide },
  { original := ⟨77620, by norm_num⟩, p := 987941, hp := Block77568.hp987941, r := 974557, t := 855823, hrt := by decide, hc1 := Block77568.hc1987941, hpExp := Block77568.hpExp987941, ht := by decide },
  { original := ⟨77621, by norm_num⟩, p := 987971, hp := Block77568.hp987971, r := 623723, t := 874351, hrt := by decide, hc1 := Block77568.hc1987971, hpExp := Block77568.hpExp987971, ht := by decide },
  { original := ⟨77622, by norm_num⟩, p := 987971, hp := Block77568.hp987971, r := 776821, t := 879509, hrt := by decide, hc1 := Block77568.hc1987971, hpExp := Block77568.hpExp987971, ht := by decide },
  { original := ⟨77623, by norm_num⟩, p := 987971, hp := Block77568.hp987971, r := 862971, t := 222082, hrt := by decide, hc1 := Block77568.hc1987971, hpExp := Block77568.hpExp987971, ht := by decide },
  { original := ⟨77624, by norm_num⟩, p := 987979, hp := Block77568.hp987979, r := 361780, t := 967218, hrt := by decide, hc1 := Block77568.hc1987979, hpExp := Block77568.hpExp987979, ht := by decide },
  { original := ⟨77625, by norm_num⟩, p := 987991, hp := Block77568.hp987991, r := 421083, t := 189980, hrt := by decide, hc1 := Block77568.hc1987991, hpExp := Block77568.hpExp987991, ht := by decide },
  { original := ⟨77626, by norm_num⟩, p := 987997, hp := Block77568.hp987997, r := 560797, t := 503487, hrt := by decide, hc1 := Block77568.hc1987997, hpExp := Block77568.hpExp987997, ht := by decide },
  { original := ⟨77627, by norm_num⟩, p := 988007, hp := Block77568.hp988007, r := 104499, t := 716144, hrt := by decide, hc1 := Block77568.hc1988007, hpExp := Block77568.hpExp988007, ht := by decide },
  { original := ⟨77628, by norm_num⟩, p := 988021, hp := Block77568.hp988021, r := 418712, t := 144678, hrt := by decide, hc1 := Block77568.hc1988021, hpExp := Block77568.hpExp988021, ht := by decide },
  { original := ⟨77629, by norm_num⟩, p := 988033, hp := Block77568.hp988033, r := 661432, t := 907334, hrt := by decide, hc1 := Block77568.hc1988033, hpExp := Block77568.hpExp988033, ht := by decide },
  { original := ⟨77630, by norm_num⟩, p := 988051, hp := Block77568.hp988051, r := 465568, t := 66890, hrt := by decide, hc1 := Block77568.hc1988051, hpExp := Block77568.hpExp988051, ht := by decide },
  { original := ⟨77631, by norm_num⟩, p := 988067, hp := Block77568.hp988067, r := 769164, t := 630849, hrt := by decide, hc1 := Block77568.hc1988067, hpExp := Block77568.hpExp988067, ht := by decide },
  { original := ⟨77632, by norm_num⟩, p := 988093, hp := Block77568.hp988093, r := 652663, t := 648115, hrt := by decide, hc1 := Block77568.hc1988093, hpExp := Block77568.hpExp988093, ht := by decide },
  { original := ⟨77633, by norm_num⟩, p := 988093, hp := Block77568.hp988093, r := 655633, t := 884961, hrt := by decide, hc1 := Block77568.hc1988093, hpExp := Block77568.hpExp988093, ht := by decide },
  { original := ⟨77634, by norm_num⟩, p := 988093, hp := Block77568.hp988093, r := 736300, t := 443110, hrt := by decide, hc1 := Block77568.hc1988093, hpExp := Block77568.hpExp988093, ht := by decide },
  { original := ⟨77635, by norm_num⟩, p := 988109, hp := Block77568.hp988109, r := 972105, t := 150394, hrt := by decide, hc1 := Block77568.hc1988109, hpExp := Block77568.hpExp988109, ht := by decide },
  { original := ⟨77636, by norm_num⟩, p := 988111, hp := Block77568.hp988111, r := 798746, t := 330374, hrt := by decide, hc1 := Block77568.hc1988111, hpExp := Block77568.hpExp988111, ht := by decide },
  { original := ⟨77637, by norm_num⟩, p := 988147, hp := Block77568.hp988147, r := 826833, t := 832312, hrt := by decide, hc1 := Block77568.hc1988147, hpExp := Block77568.hpExp988147, ht := by decide },
  { original := ⟨77638, by norm_num⟩, p := 988157, hp := Block77568.hp988157, r := 544502, t := 670495, hrt := by decide, hc1 := Block77568.hc1988157, hpExp := Block77568.hpExp988157, ht := by decide },
  { original := ⟨77639, by norm_num⟩, p := 988199, hp := Block77568.hp988199, r := 789704, t := 19535, hrt := by decide, hc1 := Block77568.hc1988199, hpExp := Block77568.hpExp988199, ht := by decide },
  { original := ⟨77640, by norm_num⟩, p := 988217, hp := Block77568.hp988217, r := 552269, t := 218606, hrt := by decide, hc1 := Block77568.hc1988217, hpExp := Block77568.hpExp988217, ht := by decide },
  { original := ⟨77641, by norm_num⟩, p := 988219, hp := Block77568.hp988219, r := 282343, t := 55748, hrt := by decide, hc1 := Block77568.hc1988219, hpExp := Block77568.hpExp988219, ht := by decide },
  { original := ⟨77642, by norm_num⟩, p := 988243, hp := Block77568.hp988243, r := 148812, t := 859839, hrt := by decide, hc1 := Block77568.hc1988243, hpExp := Block77568.hpExp988243, ht := by decide },
  { original := ⟨77643, by norm_num⟩, p := 988279, hp := Block77568.hp988279, r := 520955, t := 29728, hrt := by decide, hc1 := Block77568.hc1988279, hpExp := Block77568.hpExp988279, ht := by decide },
  { original := ⟨77644, by norm_num⟩, p := 988297, hp := Block77568.hp988297, r := 623757, t := 441397, hrt := by decide, hc1 := Block77568.hc1988297, hpExp := Block77568.hpExp988297, ht := by decide },
  { original := ⟨77645, by norm_num⟩, p := 988321, hp := Block77568.hp988321, r := 632979, t := 735480, hrt := by decide, hc1 := Block77568.hc1988321, hpExp := Block77568.hpExp988321, ht := by decide },
  { original := ⟨77646, by norm_num⟩, p := 988417, hp := Block77568.hp988417, r := 914154, t := 105735, hrt := by decide, hc1 := Block77568.hc1988417, hpExp := Block77568.hpExp988417, ht := by decide },
  { original := ⟨77647, by norm_num⟩, p := 988483, hp := Block77568.hp988483, r := 522642, t := 908082, hrt := by decide, hc1 := Block77568.hc1988483, hpExp := Block77568.hpExp988483, ht := by decide },
  { original := ⟨77648, by norm_num⟩, p := 988501, hp := Block77568.hp988501, r := 468536, t := 947641, hrt := by decide, hc1 := Block77568.hc1988501, hpExp := Block77568.hpExp988501, ht := by decide },
  { original := ⟨77649, by norm_num⟩, p := 988511, hp := Block77568.hp988511, r := 32412, t := 531579, hrt := by decide, hc1 := Block77568.hc1988511, hpExp := Block77568.hpExp988511, ht := by decide },
  { original := ⟨77650, by norm_num⟩, p := 988511, hp := Block77568.hp988511, r := 561099, t := 336980, hrt := by decide, hc1 := Block77568.hc1988511, hpExp := Block77568.hpExp988511, ht := by decide },
  { original := ⟨77651, by norm_num⟩, p := 988511, hp := Block77568.hp988511, r := 581024, t := 119952, hrt := by decide, hc1 := Block77568.hc1988511, hpExp := Block77568.hpExp988511, ht := by decide },
  { original := ⟨77652, by norm_num⟩, p := 988549, hp := Block77568.hp988549, r := 400479, t := 703934, hrt := by decide, hc1 := Block77568.hc1988549, hpExp := Block77568.hpExp988549, ht := by decide },
  { original := ⟨77653, by norm_num⟩, p := 988579, hp := Block77568.hp988579, r := 145172, t := 965824, hrt := by decide, hc1 := Block77568.hc1988579, hpExp := Block77568.hpExp988579, ht := by decide },
  { original := ⟨77654, by norm_num⟩, p := 988579, hp := Block77568.hp988579, r := 694770, t := 870596, hrt := by decide, hc1 := Block77568.hc1988579, hpExp := Block77568.hpExp988579, ht := by decide },
  { original := ⟨77655, by norm_num⟩, p := 988579, hp := Block77568.hp988579, r := 752476, t := 140738, hrt := by decide, hc1 := Block77568.hc1988579, hpExp := Block77568.hpExp988579, ht := by decide },
  { original := ⟨77656, by norm_num⟩, p := 988583, hp := Block77568.hp988583, r := 254183, t := 367640, hrt := by decide, hc1 := Block77568.hc1988583, hpExp := Block77568.hpExp988583, ht := by decide },
  { original := ⟨77657, by norm_num⟩, p := 988607, hp := Block77568.hp988607, r := 768889, t := 385664, hrt := by decide, hc1 := Block77568.hc1988607, hpExp := Block77568.hpExp988607, ht := by decide },
  { original := ⟨77658, by norm_num⟩, p := 988651, hp := Block77568.hp988651, r := 470448, t := 362176, hrt := by decide, hc1 := Block77568.hc1988651, hpExp := Block77568.hpExp988651, ht := by decide },
  { original := ⟨77659, by norm_num⟩, p := 988661, hp := Block77568.hp988661, r := 119061, t := 276749, hrt := by decide, hc1 := Block77568.hc1988661, hpExp := Block77568.hpExp988661, ht := by decide },
  { original := ⟨77660, by norm_num⟩, p := 988661, hp := Block77568.hp988661, r := 148841, t := 545424, hrt := by decide, hc1 := Block77568.hc1988661, hpExp := Block77568.hpExp988661, ht := by decide },
  { original := ⟨77661, by norm_num⟩, p := 988661, hp := Block77568.hp988661, r := 923582, t := 166488, hrt := by decide, hc1 := Block77568.hc1988661, hpExp := Block77568.hpExp988661, ht := by decide },
  { original := ⟨77662, by norm_num⟩, p := 988681, hp := Block77568.hp988681, r := 333212, t := 675549, hrt := by decide, hc1 := Block77568.hc1988681, hpExp := Block77568.hpExp988681, ht := by decide },
  { original := ⟨77663, by norm_num⟩, p := 988693, hp := Block77568.hp988693, r := 131233, t := 800137, hrt := by decide, hc1 := Block77568.hc1988693, hpExp := Block77568.hpExp988693, ht := by decide },
  { original := ⟨77664, by norm_num⟩, p := 988693, hp := Block77568.hp988693, r := 721186, t := 390204, hrt := by decide, hc1 := Block77568.hc1988693, hpExp := Block77568.hpExp988693, ht := by decide },
  { original := ⟨77665, by norm_num⟩, p := 988693, hp := Block77568.hp988693, r := 940555, t := 787045, hrt := by decide, hc1 := Block77568.hc1988693, hpExp := Block77568.hpExp988693, ht := by decide },
  { original := ⟨77666, by norm_num⟩, p := 988727, hp := Block77568.hp988727, r := 136538, t := 701959, hrt := by decide, hc1 := Block77568.hc1988727, hpExp := Block77568.hpExp988727, ht := by decide },
  { original := ⟨77667, by norm_num⟩, p := 988733, hp := Block77568.hp988733, r := 247164, t := 690253, hrt := by decide, hc1 := Block77568.hc1988733, hpExp := Block77568.hpExp988733, ht := by decide },
  { original := ⟨77668, by norm_num⟩, p := 988733, hp := Block77568.hp988733, r := 382441, t := 298325, hrt := by decide, hc1 := Block77568.hc1988733, hpExp := Block77568.hpExp988733, ht := by decide },
  { original := ⟨77669, by norm_num⟩, p := 988733, hp := Block77568.hp988733, r := 887961, t := 155, hrt := by decide, hc1 := Block77568.hc1988733, hpExp := Block77568.hpExp988733, ht := by decide },
  { original := ⟨77670, by norm_num⟩, p := 988759, hp := Block77568.hp988759, r := 205209, t := 195697, hrt := by decide, hc1 := Block77568.hc1988759, hpExp := Block77568.hpExp988759, ht := by decide },
  { original := ⟨77671, by norm_num⟩, p := 988763, hp := Block77568.hp988763, r := 349708, t := 159966, hrt := by decide, hc1 := Block77568.hc1988763, hpExp := Block77568.hpExp988763, ht := by decide },
  { original := ⟨77672, by norm_num⟩, p := 988789, hp := Block77568.hp988789, r := 481684, t := 337724, hrt := by decide, hc1 := Block77568.hc1988789, hpExp := Block77568.hpExp988789, ht := by decide },
  { original := ⟨77673, by norm_num⟩, p := 988829, hp := Block77568.hp988829, r := 274869, t := 607893, hrt := by decide, hc1 := Block77568.hc1988829, hpExp := Block77568.hpExp988829, ht := by decide },
  { original := ⟨77674, by norm_num⟩, p := 988849, hp := Block77568.hp988849, r := 298199, t := 626681, hrt := by decide, hc1 := Block77568.hc1988849, hpExp := Block77568.hpExp988849, ht := by decide },
  { original := ⟨77675, by norm_num⟩, p := 988877, hp := Block77568.hp988877, r := 130958, t := 854525, hrt := by decide, hc1 := Block77568.hc1988877, hpExp := Block77568.hpExp988877, ht := by decide },
  { original := ⟨77676, by norm_num⟩, p := 988901, hp := Block77568.hp988901, r := 32790, t := 108609, hrt := by decide, hc1 := Block77568.hc1988901, hpExp := Block77568.hpExp988901, ht := by decide },
  { original := ⟨77677, by norm_num⟩, p := 988909, hp := Block77568.hp988909, r := 282236, t := 131795, hrt := by decide, hc1 := Block77568.hc1988909, hpExp := Block77568.hpExp988909, ht := by decide },
  { original := ⟨77678, by norm_num⟩, p := 988909, hp := Block77568.hp988909, r := 829901, t := 836144, hrt := by decide, hc1 := Block77568.hc1988909, hpExp := Block77568.hpExp988909, ht := by decide },
  { original := ⟨77679, by norm_num⟩, p := 988909, hp := Block77568.hp988909, r := 970506, t := 20970, hrt := by decide, hc1 := Block77568.hc1988909, hpExp := Block77568.hpExp988909, ht := by decide },
  { original := ⟨77680, by norm_num⟩, p := 988937, hp := Block77568.hp988937, r := 23195, t := 846494, hrt := by decide, hc1 := Block77568.hc1988937, hpExp := Block77568.hpExp988937, ht := by decide },
  { original := ⟨77681, by norm_num⟩, p := 988937, hp := Block77568.hp988937, r := 52917, t := 727124, hrt := by decide, hc1 := Block77568.hc1988937, hpExp := Block77568.hpExp988937, ht := by decide },
  { original := ⟨77682, by norm_num⟩, p := 988937, hp := Block77568.hp988937, r := 183281, t := 404256, hrt := by decide, hc1 := Block77568.hc1988937, hpExp := Block77568.hpExp988937, ht := by decide },
  { original := ⟨77683, by norm_num⟩, p := 988963, hp := Block77568.hp988963, r := 497947, t := 771365, hrt := by decide, hc1 := Block77568.hc1988963, hpExp := Block77568.hpExp988963, ht := by decide },
  { original := ⟨77684, by norm_num⟩, p := 989011, hp := Block77568.hp989011, r := 109564, t := 704772, hrt := by decide, hc1 := Block77568.hc1989011, hpExp := Block77568.hpExp989011, ht := by decide },
  { original := ⟨77685, by norm_num⟩, p := 989029, hp := Block77568.hp989029, r := 83359, t := 151677, hrt := by decide, hc1 := Block77568.hc1989029, hpExp := Block77568.hpExp989029, ht := by decide },
  { original := ⟨77686, by norm_num⟩, p := 989059, hp := Block77568.hp989059, r := 127767, t := 354876, hrt := by decide, hc1 := Block77568.hc1989059, hpExp := Block77568.hpExp989059, ht := by decide },
  { original := ⟨77687, by norm_num⟩, p := 989059, hp := Block77568.hp989059, r := 618905, t := 968636, hrt := by decide, hc1 := Block77568.hc1989059, hpExp := Block77568.hpExp989059, ht := by decide },
  { original := ⟨77688, by norm_num⟩, p := 989059, hp := Block77568.hp989059, r := 985164, t := 654606, hrt := by decide, hc1 := Block77568.hc1989059, hpExp := Block77568.hpExp989059, ht := by decide },
  { original := ⟨77689, by norm_num⟩, p := 989081, hp := Block77568.hp989081, r := 1429, t := 386934, hrt := by decide, hc1 := Block77568.hc1989081, hpExp := Block77568.hpExp989081, ht := by decide },
  { original := ⟨77690, by norm_num⟩, p := 989123, hp := Block77568.hp989123, r := 354765, t := 229093, hrt := by decide, hc1 := Block77568.hc1989123, hpExp := Block77568.hpExp989123, ht := by decide },
  { original := ⟨77691, by norm_num⟩, p := 989173, hp := Block77568.hp989173, r := 271907, t := 692448, hrt := by decide, hc1 := Block77568.hc1989173, hpExp := Block77568.hpExp989173, ht := by decide },
  { original := ⟨77692, by norm_num⟩, p := 989173, hp := Block77568.hp989173, r := 449001, t := 82792, hrt := by decide, hc1 := Block77568.hc1989173, hpExp := Block77568.hpExp989173, ht := by decide },
  { original := ⟨77693, by norm_num⟩, p := 989173, hp := Block77568.hp989173, r := 556657, t := 213933, hrt := by decide, hc1 := Block77568.hc1989173, hpExp := Block77568.hpExp989173, ht := by decide },
  { original := ⟨77694, by norm_num⟩, p := 989231, hp := Block77568.hp989231, r := 565151, t := 199694, hrt := by decide, hc1 := Block77568.hc1989231, hpExp := Block77568.hpExp989231, ht := by decide },
  { original := ⟨77695, by norm_num⟩, p := 989239, hp := Block77568.hp989239, r := 616524, t := 682074, hrt := by decide, hc1 := Block77568.hc1989239, hpExp := Block77568.hpExp989239, ht := by decide },
  { original := ⟨77696, by norm_num⟩, p := 989249, hp := Block77568.hp989249, r := 509847, t := 512074, hrt := by decide, hc1 := Block77568.hc1989249, hpExp := Block77568.hpExp989249, ht := by decide },
  { original := ⟨77697, by norm_num⟩, p := 989249, hp := Block77568.hp989249, r := 588665, t := 32201, hrt := by decide, hc1 := Block77568.hc1989249, hpExp := Block77568.hpExp989249, ht := by decide },
  { original := ⟨77698, by norm_num⟩, p := 989249, hp := Block77568.hp989249, r := 907876, t := 444974, hrt := by decide, hc1 := Block77568.hc1989249, hpExp := Block77568.hpExp989249, ht := by decide },
  { original := ⟨77699, by norm_num⟩, p := 989251, hp := Block77568.hp989251, r := 869393, t := 512886, hrt := by decide, hc1 := Block77568.hc1989251, hpExp := Block77568.hpExp989251, ht := by decide },
  { original := ⟨77700, by norm_num⟩, p := 989293, hp := Block77568.hp989293, r := 417564, t := 267878, hrt := by decide, hc1 := Block77568.hc1989293, hpExp := Block77568.hpExp989293, ht := by decide },
  { original := ⟨77701, by norm_num⟩, p := 989309, hp := Block77568.hp989309, r := 484746, t := 929688, hrt := by decide, hc1 := Block77568.hc1989309, hpExp := Block77568.hpExp989309, ht := by decide },
  { original := ⟨77702, by norm_num⟩, p := 989309, hp := Block77568.hp989309, r := 813861, t := 414274, hrt := by decide, hc1 := Block77568.hc1989309, hpExp := Block77568.hpExp989309, ht := by decide },
  { original := ⟨77703, by norm_num⟩, p := 989309, hp := Block77568.hp989309, r := 921571, t := 634656, hrt := by decide, hc1 := Block77568.hc1989309, hpExp := Block77568.hpExp989309, ht := by decide },
  { original := ⟨77704, by norm_num⟩, p := 989323, hp := Block77568.hp989323, r := 461389, t := 869749, hrt := by decide, hc1 := Block77568.hc1989323, hpExp := Block77568.hpExp989323, ht := by decide },
  { original := ⟨77705, by norm_num⟩, p := 989327, hp := Block77568.hp989327, r := 730155, t := 52172, hrt := by decide, hc1 := Block77568.hc1989327, hpExp := Block77568.hpExp989327, ht := by decide },
  { original := ⟨77706, by norm_num⟩, p := 989327, hp := Block77568.hp989327, r := 755874, t := 786505, hrt := by decide, hc1 := Block77568.hc1989327, hpExp := Block77568.hpExp989327, ht := by decide },
  { original := ⟨77707, by norm_num⟩, p := 989327, hp := Block77568.hp989327, r := 785310, t := 150650, hrt := by decide, hc1 := Block77568.hc1989327, hpExp := Block77568.hpExp989327, ht := by decide },
  { original := ⟨77708, by norm_num⟩, p := 989347, hp := Block77568.hp989347, r := 806554, t := 434893, hrt := by decide, hc1 := Block77568.hc1989347, hpExp := Block77568.hpExp989347, ht := by decide },
  { original := ⟨77709, by norm_num⟩, p := 989377, hp := Block77568.hp989377, r := 31068, t := 377314, hrt := by decide, hc1 := Block77568.hc1989377, hpExp := Block77568.hpExp989377, ht := by decide },
  { original := ⟨77710, by norm_num⟩, p := 989381, hp := Block77568.hp989381, r := 116853, t := 628173, hrt := by decide, hc1 := Block77568.hc1989381, hpExp := Block77568.hpExp989381, ht := by decide },
  { original := ⟨77711, by norm_num⟩, p := 989381, hp := Block77568.hp989381, r := 539610, t := 901325, hrt := by decide, hc1 := Block77568.hc1989381, hpExp := Block77568.hpExp989381, ht := by decide },
  { original := ⟨77712, by norm_num⟩, p := 989381, hp := Block77568.hp989381, r := 729646, t := 449264, hrt := by decide, hc1 := Block77568.hc1989381, hpExp := Block77568.hpExp989381, ht := by decide },
  { original := ⟨77713, by norm_num⟩, p := 989411, hp := Block77568.hp989411, r := 160729, t := 69543, hrt := by decide, hc1 := Block77568.hc1989411, hpExp := Block77568.hpExp989411, ht := by decide },
  { original := ⟨77714, by norm_num⟩, p := 989411, hp := Block77568.hp989411, r := 358926, t := 682935, hrt := by decide, hc1 := Block77568.hc1989411, hpExp := Block77568.hpExp989411, ht := by decide },
  { original := ⟨77715, by norm_num⟩, p := 989411, hp := Block77568.hp989411, r := 544332, t := 236933, hrt := by decide, hc1 := Block77568.hc1989411, hpExp := Block77568.hpExp989411, ht := by decide },
  { original := ⟨77716, by norm_num⟩, p := 989419, hp := Block77568.hp989419, r := 10650, t := 368360, hrt := by decide, hc1 := Block77568.hc1989419, hpExp := Block77568.hpExp989419, ht := by decide },
  { original := ⟨77717, by norm_num⟩, p := 989423, hp := Block77568.hp989423, r := 12435, t := 224038, hrt := by decide, hc1 := Block77568.hc1989423, hpExp := Block77568.hpExp989423, ht := by decide },
  { original := ⟨77718, by norm_num⟩, p := 989441, hp := Block77568.hp989441, r := 87321, t := 568339, hrt := by decide, hc1 := Block77568.hc1989441, hpExp := Block77568.hpExp989441, ht := by decide },
  { original := ⟨77719, by norm_num⟩, p := 989467, hp := Block77568.hp989467, r := 119017, t := 889696, hrt := by decide, hc1 := Block77568.hc1989467, hpExp := Block77568.hpExp989467, ht := by decide },
  { original := ⟨77720, by norm_num⟩, p := 989467, hp := Block77568.hp989467, r := 799007, t := 50623, hrt := by decide, hc1 := Block77568.hc1989467, hpExp := Block77568.hpExp989467, ht := by decide },
  { original := ⟨77721, by norm_num⟩, p := 989467, hp := Block77568.hp989467, r := 830405, t := 49148, hrt := by decide, hc1 := Block77568.hc1989467, hpExp := Block77568.hpExp989467, ht := by decide },
  { original := ⟨77722, by norm_num⟩, p := 989507, hp := Block77568.hp989507, r := 482973, t := 795746, hrt := by decide, hc1 := Block77568.hc1989507, hpExp := Block77568.hpExp989507, ht := by decide },
  { original := ⟨77723, by norm_num⟩, p := 989533, hp := Block77568.hp989533, r := 198509, t := 185236, hrt := by decide, hc1 := Block77568.hc1989533, hpExp := Block77568.hpExp989533, ht := by decide },
  { original := ⟨77724, by norm_num⟩, p := 989557, hp := Block77568.hp989557, r := 109652, t := 395706, hrt := by decide, hc1 := Block77568.hc1989557, hpExp := Block77568.hpExp989557, ht := by decide },
  { original := ⟨77725, by norm_num⟩, p := 989557, hp := Block77568.hp989557, r := 250946, t := 954991, hrt := by decide, hc1 := Block77568.hc1989557, hpExp := Block77568.hpExp989557, ht := by decide },
  { original := ⟨77726, by norm_num⟩, p := 989557, hp := Block77568.hp989557, r := 654508, t := 628417, hrt := by decide, hc1 := Block77568.hc1989557, hpExp := Block77568.hpExp989557, ht := by decide },
  { original := ⟨77727, by norm_num⟩, p := 989561, hp := Block77568.hp989561, r := 271548, t := 769509, hrt := by decide, hc1 := Block77568.hc1989561, hpExp := Block77568.hpExp989561, ht := by decide },
  { original := ⟨77728, by norm_num⟩, p := 989561, hp := Block77568.hp989561, r := 427140, t := 343376, hrt := by decide, hc1 := Block77568.hc1989561, hpExp := Block77568.hpExp989561, ht := by decide },
  { original := ⟨77729, by norm_num⟩, p := 989561, hp := Block77568.hp989561, r := 630057, t := 866237, hrt := by decide, hc1 := Block77568.hc1989561, hpExp := Block77568.hpExp989561, ht := by decide },
  { original := ⟨77730, by norm_num⟩, p := 989581, hp := Block77568.hp989581, r := 431634, t := 903423, hrt := by decide, hc1 := Block77568.hc1989581, hpExp := Block77568.hpExp989581, ht := by decide },
  { original := ⟨77731, by norm_num⟩, p := 989629, hp := Block77568.hp989629, r := 70801, t := 613489, hrt := by decide, hc1 := Block77568.hc1989629, hpExp := Block77568.hpExp989629, ht := by decide },
  { original := ⟨77732, by norm_num⟩, p := 989663, hp := Block77568.hp989663, r := 499735, t := 734794, hrt := by decide, hc1 := Block77568.hc1989663, hpExp := Block77568.hpExp989663, ht := by decide },
  { original := ⟨77733, by norm_num⟩, p := 989671, hp := Block77568.hp989671, r := 449886, t := 692478, hrt := by decide, hc1 := Block77568.hc1989671, hpExp := Block77568.hpExp989671, ht := by decide },
  { original := ⟨77734, by norm_num⟩, p := 989719, hp := Block77568.hp989719, r := 545197, t := 230978, hrt := by decide, hc1 := Block77568.hc1989719, hpExp := Block77568.hpExp989719, ht := by decide },
  { original := ⟨77735, by norm_num⟩, p := 989743, hp := Block77568.hp989743, r := 409242, t := 267341, hrt := by decide, hc1 := Block77568.hc1989743, hpExp := Block77568.hpExp989743, ht := by decide },
  { original := ⟨77736, by norm_num⟩, p := 989761, hp := Block77568.hp989761, r := 690179, t := 116476, hrt := by decide, hc1 := Block77568.hc1989761, hpExp := Block77568.hpExp989761, ht := by decide },
  { original := ⟨77737, by norm_num⟩, p := 989783, hp := Block77568.hp989783, r := 63401, t := 247664, hrt := by decide, hc1 := Block77568.hc1989783, hpExp := Block77568.hpExp989783, ht := by decide },
  { original := ⟨77738, by norm_num⟩, p := 989797, hp := Block77568.hp989797, r := 976557, t := 748168, hrt := by decide, hc1 := Block77568.hc1989797, hpExp := Block77568.hpExp989797, ht := by decide },
  { original := ⟨77739, by norm_num⟩, p := 989803, hp := Block77568.hp989803, r := 235576, t := 887924, hrt := by decide, hc1 := Block77568.hc1989803, hpExp := Block77568.hpExp989803, ht := by decide },
  { original := ⟨77740, by norm_num⟩, p := 989827, hp := Block77568.hp989827, r := 354767, t := 114177, hrt := by decide, hc1 := Block77568.hc1989827, hpExp := Block77568.hpExp989827, ht := by decide },
  { original := ⟨77741, by norm_num⟩, p := 989831, hp := Block77568.hp989831, r := 853323, t := 907853, hrt := by decide, hc1 := Block77568.hc1989831, hpExp := Block77568.hpExp989831, ht := by decide },
  { original := ⟨77742, by norm_num⟩, p := 989839, hp := Block77568.hp989839, r := 790088, t := 711709, hrt := by decide, hc1 := Block77568.hc1989839, hpExp := Block77568.hpExp989839, ht := by decide },
  { original := ⟨77743, by norm_num⟩, p := 989869, hp := Block77568.hp989869, r := 474430, t := 227371, hrt := by decide, hc1 := Block77568.hc1989869, hpExp := Block77568.hpExp989869, ht := by decide },
  { original := ⟨77744, by norm_num⟩, p := 989873, hp := Block77568.hp989873, r := 623627, t := 654344, hrt := by decide, hc1 := Block77568.hc1989873, hpExp := Block77568.hpExp989873, ht := by decide },
  { original := ⟨77745, by norm_num⟩, p := 989887, hp := Block77568.hp989887, r := 246207, t := 929356, hrt := by decide, hc1 := Block77568.hc1989887, hpExp := Block77568.hpExp989887, ht := by decide },
  { original := ⟨77746, by norm_num⟩, p := 989887, hp := Block77568.hp989887, r := 714267, t := 562526, hrt := by decide, hc1 := Block77568.hc1989887, hpExp := Block77568.hpExp989887, ht := by decide },
  { original := ⟨77747, by norm_num⟩, p := 989887, hp := Block77568.hp989887, r := 805773, t := 487892, hrt := by decide, hc1 := Block77568.hc1989887, hpExp := Block77568.hpExp989887, ht := by decide },
  { original := ⟨77748, by norm_num⟩, p := 989917, hp := Block77568.hp989917, r := 191452, t := 710668, hrt := by decide, hc1 := Block77568.hc1989917, hpExp := Block77568.hpExp989917, ht := by decide },
  { original := ⟨77749, by norm_num⟩, p := 989917, hp := Block77568.hp989917, r := 437224, t := 258128, hrt := by decide, hc1 := Block77568.hc1989917, hpExp := Block77568.hpExp989917, ht := by decide },
  { original := ⟨77750, by norm_num⟩, p := 989917, hp := Block77568.hp989917, r := 927591, t := 21121, hrt := by decide, hc1 := Block77568.hc1989917, hpExp := Block77568.hpExp989917, ht := by decide },
  { original := ⟨77751, by norm_num⟩, p := 989921, hp := Block77568.hp989921, r := 830573, t := 845726, hrt := by decide, hc1 := Block77568.hc1989921, hpExp := Block77568.hpExp989921, ht := by decide },
  { original := ⟨77752, by norm_num⟩, p := 989939, hp := Block77568.hp989939, r := 56192, t := 379464, hrt := by decide, hc1 := Block77568.hc1989939, hpExp := Block77568.hpExp989939, ht := by decide },
  { original := ⟨77753, by norm_num⟩, p := 989939, hp := Block77568.hp989939, r := 666000, t := 729509, hrt := by decide, hc1 := Block77568.hc1989939, hpExp := Block77568.hpExp989939, ht := by decide },
  { original := ⟨77754, by norm_num⟩, p := 989939, hp := Block77568.hp989939, r := 710241, t := 870905, hrt := by decide, hc1 := Block77568.hc1989939, hpExp := Block77568.hpExp989939, ht := by decide },
  { original := ⟨77755, by norm_num⟩, p := 989959, hp := Block77568.hp989959, r := 670385, t := 490229, hrt := by decide, hc1 := Block77568.hc1989959, hpExp := Block77568.hpExp989959, ht := by decide },
  { original := ⟨77756, by norm_num⟩, p := 989981, hp := Block77568.hp989981, r := 31077, t := 423094, hrt := by decide, hc1 := Block77568.hc1989981, hpExp := Block77568.hpExp989981, ht := by decide },
  { original := ⟨77757, by norm_num⟩, p := 989999, hp := Block77568.hp989999, r := 321142, t := 254482, hrt := by decide, hc1 := Block77568.hc1989999, hpExp := Block77568.hpExp989999, ht := by decide },
  { original := ⟨77758, by norm_num⟩, p := 989999, hp := Block77568.hp989999, r := 402041, t := 651074, hrt := by decide, hc1 := Block77568.hc1989999, hpExp := Block77568.hpExp989999, ht := by decide },
  { original := ⟨77759, by norm_num⟩, p := 989999, hp := Block77568.hp989999, r := 554523, t := 84443, hrt := by decide, hc1 := Block77568.hc1989999, hpExp := Block77568.hpExp989999, ht := by decide },
  { original := ⟨77760, by norm_num⟩, p := 990013, hp := Block77568.hp990013, r := 380098, t := 145696, hrt := by decide, hc1 := Block77568.hc1990013, hpExp := Block77568.hpExp990013, ht := by decide },
  { original := ⟨77761, by norm_num⟩, p := 990023, hp := Block77568.hp990023, r := 348880, t := 439371, hrt := by decide, hc1 := Block77568.hc1990023, hpExp := Block77568.hpExp990023, ht := by decide },
  { original := ⟨77762, by norm_num⟩, p := 990037, hp := Block77568.hp990037, r := 347959, t := 215115, hrt := by decide, hc1 := Block77568.hc1990037, hpExp := Block77568.hpExp990037, ht := by decide },
  { original := ⟨77763, by norm_num⟩, p := 990151, hp := Block77568.hp990151, r := 270694, t := 540555, hrt := by decide, hc1 := Block77568.hc1990151, hpExp := Block77568.hpExp990151, ht := by decide },
  { original := ⟨77764, by norm_num⟩, p := 990151, hp := Block77568.hp990151, r := 335630, t := 827090, hrt := by decide, hc1 := Block77568.hc1990151, hpExp := Block77568.hpExp990151, ht := by decide },
  { original := ⟨77765, by norm_num⟩, p := 990151, hp := Block77568.hp990151, r := 571717, t := 612657, hrt := by decide, hc1 := Block77568.hc1990151, hpExp := Block77568.hpExp990151, ht := by decide },
  { original := ⟨77766, by norm_num⟩, p := 990163, hp := Block77568.hp990163, r := 67890, t := 270718, hrt := by decide, hc1 := Block77568.hc1990163, hpExp := Block77568.hpExp990163, ht := by decide },
  { original := ⟨77767, by norm_num⟩, p := 990169, hp := Block77568.hp990169, r := 930691, t := 278924, hrt := by decide, hc1 := Block77568.hc1990169, hpExp := Block77568.hpExp990169, ht := by decide },
  { original := ⟨77768, by norm_num⟩, p := 990181, hp := Block77568.hp990181, r := 70078, t := 297467, hrt := by decide, hc1 := Block77568.hc1990181, hpExp := Block77568.hpExp990181, ht := by decide },
  { original := ⟨77769, by norm_num⟩, p := 990211, hp := Block77568.hp990211, r := 128003, t := 969883, hrt := by decide, hc1 := Block77568.hc1990211, hpExp := Block77568.hpExp990211, ht := by decide },
  { original := ⟨77770, by norm_num⟩, p := 990211, hp := Block77568.hp990211, r := 192324, t := 454122, hrt := by decide, hc1 := Block77568.hc1990211, hpExp := Block77568.hpExp990211, ht := by decide },
  { original := ⟨77771, by norm_num⟩, p := 990211, hp := Block77568.hp990211, r := 559335, t := 556417, hrt := by decide, hc1 := Block77568.hc1990211, hpExp := Block77568.hpExp990211, ht := by decide },
  { original := ⟨77772, by norm_num⟩, p := 990239, hp := Block77568.hp990239, r := 405953, t := 634645, hrt := by decide, hc1 := Block77568.hc1990239, hpExp := Block77568.hpExp990239, ht := by decide },
  { original := ⟨77773, by norm_num⟩, p := 990259, hp := Block77568.hp990259, r := 308912, t := 978567, hrt := by decide, hc1 := Block77568.hc1990259, hpExp := Block77568.hpExp990259, ht := by decide },
  { original := ⟨77774, by norm_num⟩, p := 990281, hp := Block77568.hp990281, r := 498590, t := 413191, hrt := by decide, hc1 := Block77568.hc1990281, hpExp := Block77568.hpExp990281, ht := by decide },
  { original := ⟨77775, by norm_num⟩, p := 990287, hp := Block77568.hp990287, r := 6450, t := 268537, hrt := by decide, hc1 := Block77568.hc1990287, hpExp := Block77568.hpExp990287, ht := by decide },
  { original := ⟨77776, by norm_num⟩, p := 990313, hp := Block77568.hp990313, r := 228088, t := 129712, hrt := by decide, hc1 := Block77568.hc1990313, hpExp := Block77568.hpExp990313, ht := by decide },
  { original := ⟨77777, by norm_num⟩, p := 990313, hp := Block77568.hp990313, r := 586081, t := 141572, hrt := by decide, hc1 := Block77568.hc1990313, hpExp := Block77568.hpExp990313, ht := by decide },
  { original := ⟨77778, by norm_num⟩, p := 990313, hp := Block77568.hp990313, r := 690515, t := 719029, hrt := by decide, hc1 := Block77568.hc1990313, hpExp := Block77568.hpExp990313, ht := by decide },
  { original := ⟨77779, by norm_num⟩, p := 990323, hp := Block77568.hp990323, r := 193480, t := 896258, hrt := by decide, hc1 := Block77568.hc1990323, hpExp := Block77568.hpExp990323, ht := by decide },
  { original := ⟨77780, by norm_num⟩, p := 990323, hp := Block77568.hp990323, r := 772197, t := 65337, hrt := by decide, hc1 := Block77568.hc1990323, hpExp := Block77568.hpExp990323, ht := by decide },
  { original := ⟨77781, by norm_num⟩, p := 990323, hp := Block77568.hp990323, r := 943816, t := 28728, hrt := by decide, hc1 := Block77568.hc1990323, hpExp := Block77568.hpExp990323, ht := by decide },
  { original := ⟨77782, by norm_num⟩, p := 990331, hp := Block77568.hp990331, r := 444171, t := 582178, hrt := by decide, hc1 := Block77568.hc1990331, hpExp := Block77568.hpExp990331, ht := by decide },
  { original := ⟨77783, by norm_num⟩, p := 990349, hp := Block77568.hp990349, r := 952921, t := 688624, hrt := by decide, hc1 := Block77568.hc1990349, hpExp := Block77568.hpExp990349, ht := by decide },
  { original := ⟨77784, by norm_num⟩, p := 990361, hp := Block77568.hp990361, r := 910731, t := 83051, hrt := by decide, hc1 := Block77568.hc1990361, hpExp := Block77568.hpExp990361, ht := by decide },
  { original := ⟨77785, by norm_num⟩, p := 990377, hp := Block77568.hp990377, r := 27776, t := 766040, hrt := by decide, hc1 := Block77568.hc1990377, hpExp := Block77568.hpExp990377, ht := by decide },
  { original := ⟨77786, by norm_num⟩, p := 990377, hp := Block77568.hp990377, r := 390845, t := 291104, hrt := by decide, hc1 := Block77568.hc1990377, hpExp := Block77568.hpExp990377, ht := by decide },
  { original := ⟨77787, by norm_num⟩, p := 990377, hp := Block77568.hp990377, r := 411880, t := 923610, hrt := by decide, hc1 := Block77568.hc1990377, hpExp := Block77568.hpExp990377, ht := by decide },
  { original := ⟨77788, by norm_num⟩, p := 990383, hp := Block77568.hp990383, r := 136927, t := 612829, hrt := by decide, hc1 := Block77568.hc1990383, hpExp := Block77568.hpExp990383, ht := by decide },
  { original := ⟨77789, by norm_num⟩, p := 990389, hp := Block77568.hp990389, r := 96669, t := 607474, hrt := by decide, hc1 := Block77568.hc1990389, hpExp := Block77568.hpExp990389, ht := by decide },
  { original := ⟨77790, by norm_num⟩, p := 990389, hp := Block77568.hp990389, r := 242683, t := 862266, hrt := by decide, hc1 := Block77568.hc1990389, hpExp := Block77568.hpExp990389, ht := by decide },
  { original := ⟨77791, by norm_num⟩, p := 990389, hp := Block77568.hp990389, r := 369720, t := 511038, hrt := by decide, hc1 := Block77568.hc1990389, hpExp := Block77568.hpExp990389, ht := by decide },
  { original := ⟨77792, by norm_num⟩, p := 990469, hp := Block77568.hp990469, r := 198977, t := 418167, hrt := by decide, hc1 := Block77568.hc1990469, hpExp := Block77568.hpExp990469, ht := by decide },
  { original := ⟨77793, by norm_num⟩, p := 990487, hp := Block77568.hp990487, r := 107712, t := 870178, hrt := by decide, hc1 := Block77568.hc1990487, hpExp := Block77568.hpExp990487, ht := by decide },
  { original := ⟨77794, by norm_num⟩, p := 990487, hp := Block77568.hp990487, r := 308353, t := 612295, hrt := by decide, hc1 := Block77568.hc1990487, hpExp := Block77568.hpExp990487, ht := by decide },
  { original := ⟨77795, by norm_num⟩, p := 990487, hp := Block77568.hp990487, r := 876682, t := 498501, hrt := by decide, hc1 := Block77568.hc1990487, hpExp := Block77568.hpExp990487, ht := by decide },
  { original := ⟨77796, by norm_num⟩, p := 990503, hp := Block77568.hp990503, r := 402914, t := 585632, hrt := by decide, hc1 := Block77568.hc1990503, hpExp := Block77568.hpExp990503, ht := by decide },
  { original := ⟨77797, by norm_num⟩, p := 990503, hp := Block77568.hp990503, r := 663846, t := 474066, hrt := by decide, hc1 := Block77568.hc1990503, hpExp := Block77568.hpExp990503, ht := by decide },
  { original := ⟨77798, by norm_num⟩, p := 990503, hp := Block77568.hp990503, r := 922053, t := 921308, hrt := by decide, hc1 := Block77568.hc1990503, hpExp := Block77568.hpExp990503, ht := by decide },
  { original := ⟨77799, by norm_num⟩, p := 990511, hp := Block77568.hp990511, r := 894586, t := 405043, hrt := by decide, hc1 := Block77568.hc1990511, hpExp := Block77568.hpExp990511, ht := by decide },
  { original := ⟨77800, by norm_num⟩, p := 990529, hp := Block77568.hp990529, r := 225621, t := 416690, hrt := by decide, hc1 := Block77568.hc1990529, hpExp := Block77568.hpExp990529, ht := by decide },
  { original := ⟨77801, by norm_num⟩, p := 990547, hp := Block77568.hp990547, r := 132316, t := 177645, hrt := by decide, hc1 := Block77568.hc1990547, hpExp := Block77568.hpExp990547, ht := by decide },
  { original := ⟨77802, by norm_num⟩, p := 990559, hp := Block77568.hp990559, r := 132328, t := 169189, hrt := by decide, hc1 := Block77568.hc1990559, hpExp := Block77568.hpExp990559, ht := by decide },
  { original := ⟨77803, by norm_num⟩, p := 990593, hp := Block77568.hp990593, r := 905946, t := 151236, hrt := by decide, hc1 := Block77568.hc1990593, hpExp := Block77568.hpExp990593, ht := by decide },
  { original := ⟨77804, by norm_num⟩, p := 990631, hp := Block77568.hp990631, r := 900188, t := 13415, hrt := by decide, hc1 := Block77568.hc1990631, hpExp := Block77568.hpExp990631, ht := by decide },
  { original := ⟨77805, by norm_num⟩, p := 990643, hp := Block77568.hp990643, r := 898185, t := 180456, hrt := by decide, hc1 := Block77568.hc1990643, hpExp := Block77568.hpExp990643, ht := by decide },
  { original := ⟨77806, by norm_num⟩, p := 990673, hp := Block77568.hp990673, r := 708662, t := 19695, hrt := by decide, hc1 := Block77568.hc1990673, hpExp := Block77568.hpExp990673, ht := by decide },
  { original := ⟨77807, by norm_num⟩, p := 990707, hp := Block77568.hp990707, r := 451960, t := 737695, hrt := by decide, hc1 := Block77568.hc1990707, hpExp := Block77568.hpExp990707, ht := by decide },
  { original := ⟨77808, by norm_num⟩, p := 990733, hp := Block77568.hp990733, r := 565758, t := 607194, hrt := by decide, hc1 := Block77568.hc1990733, hpExp := Block77568.hpExp990733, ht := by decide },
  { original := ⟨77809, by norm_num⟩, p := 990761, hp := Block77568.hp990761, r := 392208, t := 605250, hrt := by decide, hc1 := Block77568.hc1990761, hpExp := Block77568.hpExp990761, ht := by decide },
  { original := ⟨77810, by norm_num⟩, p := 990767, hp := Block77568.hp990767, r := 46445, t := 85019, hrt := by decide, hc1 := Block77568.hc1990767, hpExp := Block77568.hpExp990767, ht := by decide },
  { original := ⟨77811, by norm_num⟩, p := 990797, hp := Block77568.hp990797, r := 629312, t := 184445, hrt := by decide, hc1 := Block77568.hc1990797, hpExp := Block77568.hpExp990797, ht := by decide },
  { original := ⟨77812, by norm_num⟩, p := 990797, hp := Block77568.hp990797, r := 761904, t := 127253, hrt := by decide, hc1 := Block77568.hc1990797, hpExp := Block77568.hpExp990797, ht := by decide },
  { original := ⟨77813, by norm_num⟩, p := 990797, hp := Block77568.hp990797, r := 977519, t := 679099, hrt := by decide, hc1 := Block77568.hc1990797, hpExp := Block77568.hpExp990797, ht := by decide },
  { original := ⟨77814, by norm_num⟩, p := 990799, hp := Block77568.hp990799, r := 12821, t := 811308, hrt := by decide, hc1 := Block77568.hc1990799, hpExp := Block77568.hpExp990799, ht := by decide },
  { original := ⟨77815, by norm_num⟩, p := 990799, hp := Block77568.hp990799, r := 46531, t := 788819, hrt := by decide, hc1 := Block77568.hc1990799, hpExp := Block77568.hpExp990799, ht := by decide },
  { original := ⟨77816, by norm_num⟩, p := 990799, hp := Block77568.hp990799, r := 601263, t := 381471, hrt := by decide, hc1 := Block77568.hc1990799, hpExp := Block77568.hpExp990799, ht := by decide },
  { original := ⟨77817, by norm_num⟩, p := 990809, hp := Block77568.hp990809, r := 28629, t := 17257, hrt := by decide, hc1 := Block77568.hc1990809, hpExp := Block77568.hpExp990809, ht := by decide },
  { original := ⟨77818, by norm_num⟩, p := 990851, hp := Block77568.hp990851, r := 435667, t := 447870, hrt := by decide, hc1 := Block77568.hc1990851, hpExp := Block77568.hpExp990851, ht := by decide },
  { original := ⟨77819, by norm_num⟩, p := 990881, hp := Block77568.hp990881, r := 952265, t := 878603, hrt := by decide, hc1 := Block77568.hc1990881, hpExp := Block77568.hpExp990881, ht := by decide },
  { original := ⟨77820, by norm_num⟩, p := 990889, hp := Block77568.hp990889, r := 211141, t := 800085, hrt := by decide, hc1 := Block77568.hc1990889, hpExp := Block77568.hpExp990889, ht := by decide },
  { original := ⟨77821, by norm_num⟩, p := 990893, hp := Block77568.hp990893, r := 66177, t := 885232, hrt := by decide, hc1 := Block77568.hc1990893, hpExp := Block77568.hpExp990893, ht := by decide },
  { original := ⟨77822, by norm_num⟩, p := 990917, hp := Block77568.hp990917, r := 320566, t := 841544, hrt := by decide, hc1 := Block77568.hc1990917, hpExp := Block77568.hpExp990917, ht := by decide },
  { original := ⟨77823, by norm_num⟩, p := 990917, hp := Block77568.hp990917, r := 496371, t := 449488, hrt := by decide, hc1 := Block77568.hc1990917, hpExp := Block77568.hpExp990917, ht := by decide },
  { original := ⟨77824, by norm_num⟩, p := 990917, hp := Block77568.hp990917, r := 648700, t := 690802, hrt := by decide, hc1 := Block77568.hc1990917, hpExp := Block77568.hpExp990917, ht := by decide },
  { original := ⟨77825, by norm_num⟩, p := 990923, hp := Block77568.hp990923, r := 538744, t := 845440, hrt := by decide, hc1 := Block77568.hc1990923, hpExp := Block77568.hpExp990923, ht := by decide },
  { original := ⟨77826, by norm_num⟩, p := 990961, hp := Block77568.hp990961, r := 63236, t := 776559, hrt := by decide, hc1 := Block77568.hc1990961, hpExp := Block77568.hpExp990961, ht := by decide },
  { original := ⟨77827, by norm_num⟩, p := 990967, hp := Block77568.hp990967, r := 29563, t := 361133, hrt := by decide, hc1 := Block77568.hc1990967, hpExp := Block77568.hpExp990967, ht := by decide },
  { original := ⟨77828, by norm_num⟩, p := 990973, hp := Block77568.hp990973, r := 751270, t := 546078, hrt := by decide, hc1 := Block77568.hc1990973, hpExp := Block77568.hpExp990973, ht := by decide },
  { original := ⟨77829, by norm_num⟩, p := 990989, hp := Block77568.hp990989, r := 455448, t := 933365, hrt := by decide, hc1 := Block77568.hc1990989, hpExp := Block77568.hpExp990989, ht := by decide },
  { original := ⟨77830, by norm_num⟩, p := 991009, hp := Block77568.hp991009, r := 913084, t := 760472, hrt := by decide, hc1 := Block77568.hc1991009, hpExp := Block77568.hpExp991009, ht := by decide },
  { original := ⟨77831, by norm_num⟩, p := 991027, hp := Block77568.hp991027, r := 125971, t := 168102, hrt := by decide, hc1 := Block77568.hc1991027, hpExp := Block77568.hpExp991027, ht := by decide },
  { original := ⟨77832, by norm_num⟩, p := 991031, hp := Block77568.hp991031, r := 655453, t := 364084, hrt := by decide, hc1 := Block77568.hc1991031, hpExp := Block77568.hpExp991031, ht := by decide },
  { original := ⟨77833, by norm_num⟩, p := 991037, hp := Block77568.hp991037, r := 297100, t := 417956, hrt := by decide, hc1 := Block77568.hc1991037, hpExp := Block77568.hpExp991037, ht := by decide },
  { original := ⟨77834, by norm_num⟩, p := 991037, hp := Block77568.hp991037, r := 659200, t := 652757, hrt := by decide, hc1 := Block77568.hc1991037, hpExp := Block77568.hpExp991037, ht := by decide },
  { original := ⟨77835, by norm_num⟩, p := 991037, hp := Block77568.hp991037, r := 827137, t := 911361, hrt := by decide, hc1 := Block77568.hc1991037, hpExp := Block77568.hpExp991037, ht := by decide },
  { original := ⟨77836, by norm_num⟩, p := 991043, hp := Block77568.hp991043, r := 166055, t := 769794, hrt := by decide, hc1 := Block77568.hc1991043, hpExp := Block77568.hpExp991043, ht := by decide },
  { original := ⟨77837, by norm_num⟩, p := 991073, hp := Block77568.hp991073, r := 161303, t := 813127, hrt := by decide, hc1 := Block77568.hc1991073, hpExp := Block77568.hpExp991073, ht := by decide },
  { original := ⟨77838, by norm_num⟩, p := 991079, hp := Block77568.hp991079, r := 720823, t := 165690, hrt := by decide, hc1 := Block77568.hc1991079, hpExp := Block77568.hpExp991079, ht := by decide },
  { original := ⟨77839, by norm_num⟩, p := 991127, hp := Block77568.hp991127, r := 432508, t := 773724, hrt := by decide, hc1 := Block77568.hc1991127, hpExp := Block77568.hpExp991127, ht := by decide },
  { original := ⟨77840, by norm_num⟩, p := 991127, hp := Block77568.hp991127, r := 587912, t := 157087, hrt := by decide, hc1 := Block77568.hc1991127, hpExp := Block77568.hpExp991127, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime77568 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert77568 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert77568_original : CertSeq 77568 cert77568 := by intro i; fin_cases i <;> rfl

theorem cert77568_rawRoot (i : Fin 256) : rawEval (cert77568 i).p (cert77568 i).r = 0 := by
  exact cert_rawRoot (cert77568 i)

@[simp] theorem prime77568_absNorm (i : Fin 256) :
    (prime77568 i).asIdeal.absNorm = (cert77568 i).p := by
  simp [prime77568]

@[simp] theorem prime77568_inertiaDeg (i : Fin 256) :
    (prime77568 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime77568]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert77568_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert77568_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime77568_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime77568_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
