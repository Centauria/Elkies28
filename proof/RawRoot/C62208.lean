import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block62208
theorem hp779591 : Nat.Prime 779591 := by norm_num
theorem hc1779591 : (K28Cubic.c1 : ZMod 779591) ≠ 0 := by decide
theorem hpExp779591 : ¬ 779591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 779591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp779599 : Nat.Prime 779599 := by norm_num
theorem hc1779599 : (K28Cubic.c1 : ZMod 779599) ≠ 0 := by decide
theorem hpExp779599 : ¬ 779599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 779599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp779609 : Nat.Prime 779609 := by norm_num
theorem hc1779609 : (K28Cubic.c1 : ZMod 779609) ≠ 0 := by decide
theorem hpExp779609 : ¬ 779609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 779609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp779621 : Nat.Prime 779621 := by norm_num
theorem hc1779621 : (K28Cubic.c1 : ZMod 779621) ≠ 0 := by decide
theorem hpExp779621 : ¬ 779621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 779621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp779657 : Nat.Prime 779657 := by norm_num
theorem hc1779657 : (K28Cubic.c1 : ZMod 779657) ≠ 0 := by decide
theorem hpExp779657 : ¬ 779657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 779657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp779659 : Nat.Prime 779659 := by norm_num
theorem hc1779659 : (K28Cubic.c1 : ZMod 779659) ≠ 0 := by decide
theorem hpExp779659 : ¬ 779659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 779659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp779699 : Nat.Prime 779699 := by norm_num
theorem hc1779699 : (K28Cubic.c1 : ZMod 779699) ≠ 0 := by decide
theorem hpExp779699 : ¬ 779699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 779699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp779731 : Nat.Prime 779731 := by norm_num
theorem hc1779731 : (K28Cubic.c1 : ZMod 779731) ≠ 0 := by decide
theorem hpExp779731 : ¬ 779731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 779731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp779747 : Nat.Prime 779747 := by norm_num
theorem hc1779747 : (K28Cubic.c1 : ZMod 779747) ≠ 0 := by decide
theorem hpExp779747 : ¬ 779747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 779747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp779749 : Nat.Prime 779749 := by norm_num
theorem hc1779749 : (K28Cubic.c1 : ZMod 779749) ≠ 0 := by decide
theorem hpExp779749 : ¬ 779749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 779749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp779761 : Nat.Prime 779761 := by norm_num
theorem hc1779761 : (K28Cubic.c1 : ZMod 779761) ≠ 0 := by decide
theorem hpExp779761 : ¬ 779761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 779761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp779771 : Nat.Prime 779771 := by norm_num
theorem hc1779771 : (K28Cubic.c1 : ZMod 779771) ≠ 0 := by decide
theorem hpExp779771 : ¬ 779771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 779771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp779791 : Nat.Prime 779791 := by norm_num
theorem hc1779791 : (K28Cubic.c1 : ZMod 779791) ≠ 0 := by decide
theorem hpExp779791 : ¬ 779791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 779791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp779797 : Nat.Prime 779797 := by norm_num
theorem hc1779797 : (K28Cubic.c1 : ZMod 779797) ≠ 0 := by decide
theorem hpExp779797 : ¬ 779797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 779797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp779827 : Nat.Prime 779827 := by norm_num
theorem hc1779827 : (K28Cubic.c1 : ZMod 779827) ≠ 0 := by decide
theorem hpExp779827 : ¬ 779827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 779827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp779837 : Nat.Prime 779837 := by norm_num
theorem hc1779837 : (K28Cubic.c1 : ZMod 779837) ≠ 0 := by decide
theorem hpExp779837 : ¬ 779837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 779837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp779869 : Nat.Prime 779869 := by norm_num
theorem hc1779869 : (K28Cubic.c1 : ZMod 779869) ≠ 0 := by decide
theorem hpExp779869 : ¬ 779869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 779869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp779873 : Nat.Prime 779873 := by norm_num
theorem hc1779873 : (K28Cubic.c1 : ZMod 779873) ≠ 0 := by decide
theorem hpExp779873 : ¬ 779873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 779873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp779887 : Nat.Prime 779887 := by norm_num
theorem hc1779887 : (K28Cubic.c1 : ZMod 779887) ≠ 0 := by decide
theorem hpExp779887 : ¬ 779887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 779887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp779899 : Nat.Prime 779899 := by norm_num
theorem hc1779899 : (K28Cubic.c1 : ZMod 779899) ≠ 0 := by decide
theorem hpExp779899 : ¬ 779899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 779899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp779927 : Nat.Prime 779927 := by norm_num
theorem hc1779927 : (K28Cubic.c1 : ZMod 779927) ≠ 0 := by decide
theorem hpExp779927 : ¬ 779927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 779927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp779939 : Nat.Prime 779939 := by norm_num
theorem hc1779939 : (K28Cubic.c1 : ZMod 779939) ≠ 0 := by decide
theorem hpExp779939 : ¬ 779939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 779939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp779971 : Nat.Prime 779971 := by norm_num
theorem hc1779971 : (K28Cubic.c1 : ZMod 779971) ≠ 0 := by decide
theorem hpExp779971 : ¬ 779971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 779971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp779981 : Nat.Prime 779981 := by norm_num
theorem hc1779981 : (K28Cubic.c1 : ZMod 779981) ≠ 0 := by decide
theorem hpExp779981 : ¬ 779981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 779981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp779983 : Nat.Prime 779983 := by norm_num
theorem hc1779983 : (K28Cubic.c1 : ZMod 779983) ≠ 0 := by decide
theorem hpExp779983 : ¬ 779983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 779983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp779993 : Nat.Prime 779993 := by norm_num
theorem hc1779993 : (K28Cubic.c1 : ZMod 779993) ≠ 0 := by decide
theorem hpExp779993 : ¬ 779993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 779993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp780029 : Nat.Prime 780029 := by norm_num
theorem hc1780029 : (K28Cubic.c1 : ZMod 780029) ≠ 0 := by decide
theorem hpExp780029 : ¬ 780029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 780029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp780037 : Nat.Prime 780037 := by norm_num
theorem hc1780037 : (K28Cubic.c1 : ZMod 780037) ≠ 0 := by decide
theorem hpExp780037 : ¬ 780037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 780037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp780041 : Nat.Prime 780041 := by norm_num
theorem hc1780041 : (K28Cubic.c1 : ZMod 780041) ≠ 0 := by decide
theorem hpExp780041 : ¬ 780041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 780041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp780049 : Nat.Prime 780049 := by norm_num
theorem hc1780049 : (K28Cubic.c1 : ZMod 780049) ≠ 0 := by decide
theorem hpExp780049 : ¬ 780049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 780049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp780061 : Nat.Prime 780061 := by norm_num
theorem hc1780061 : (K28Cubic.c1 : ZMod 780061) ≠ 0 := by decide
theorem hpExp780061 : ¬ 780061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 780061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp780119 : Nat.Prime 780119 := by norm_num
theorem hc1780119 : (K28Cubic.c1 : ZMod 780119) ≠ 0 := by decide
theorem hpExp780119 : ¬ 780119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 780119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp780163 : Nat.Prime 780163 := by norm_num
theorem hc1780163 : (K28Cubic.c1 : ZMod 780163) ≠ 0 := by decide
theorem hpExp780163 : ¬ 780163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 780163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp780173 : Nat.Prime 780173 := by norm_num
theorem hc1780173 : (K28Cubic.c1 : ZMod 780173) ≠ 0 := by decide
theorem hpExp780173 : ¬ 780173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 780173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp780179 : Nat.Prime 780179 := by norm_num
theorem hc1780179 : (K28Cubic.c1 : ZMod 780179) ≠ 0 := by decide
theorem hpExp780179 : ¬ 780179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 780179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp780191 : Nat.Prime 780191 := by norm_num
theorem hc1780191 : (K28Cubic.c1 : ZMod 780191) ≠ 0 := by decide
theorem hpExp780191 : ¬ 780191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 780191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp780211 : Nat.Prime 780211 := by norm_num
theorem hc1780211 : (K28Cubic.c1 : ZMod 780211) ≠ 0 := by decide
theorem hpExp780211 : ¬ 780211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 780211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp780223 : Nat.Prime 780223 := by norm_num
theorem hc1780223 : (K28Cubic.c1 : ZMod 780223) ≠ 0 := by decide
theorem hpExp780223 : ¬ 780223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 780223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp780233 : Nat.Prime 780233 := by norm_num
theorem hc1780233 : (K28Cubic.c1 : ZMod 780233) ≠ 0 := by decide
theorem hpExp780233 : ¬ 780233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 780233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp780257 : Nat.Prime 780257 := by norm_num
theorem hc1780257 : (K28Cubic.c1 : ZMod 780257) ≠ 0 := by decide
theorem hpExp780257 : ¬ 780257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 780257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp780323 : Nat.Prime 780323 := by norm_num
theorem hc1780323 : (K28Cubic.c1 : ZMod 780323) ≠ 0 := by decide
theorem hpExp780323 : ¬ 780323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 780323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp780343 : Nat.Prime 780343 := by norm_num
theorem hc1780343 : (K28Cubic.c1 : ZMod 780343) ≠ 0 := by decide
theorem hpExp780343 : ¬ 780343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 780343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp780347 : Nat.Prime 780347 := by norm_num
theorem hc1780347 : (K28Cubic.c1 : ZMod 780347) ≠ 0 := by decide
theorem hpExp780347 : ¬ 780347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 780347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp780371 : Nat.Prime 780371 := by norm_num
theorem hc1780371 : (K28Cubic.c1 : ZMod 780371) ≠ 0 := by decide
theorem hpExp780371 : ¬ 780371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 780371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp780379 : Nat.Prime 780379 := by norm_num
theorem hc1780379 : (K28Cubic.c1 : ZMod 780379) ≠ 0 := by decide
theorem hpExp780379 : ¬ 780379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 780379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp780383 : Nat.Prime 780383 := by norm_num
theorem hc1780383 : (K28Cubic.c1 : ZMod 780383) ≠ 0 := by decide
theorem hpExp780383 : ¬ 780383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 780383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp780389 : Nat.Prime 780389 := by norm_num
theorem hc1780389 : (K28Cubic.c1 : ZMod 780389) ≠ 0 := by decide
theorem hpExp780389 : ¬ 780389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 780389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp780401 : Nat.Prime 780401 := by norm_num
theorem hc1780401 : (K28Cubic.c1 : ZMod 780401) ≠ 0 := by decide
theorem hpExp780401 : ¬ 780401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 780401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp780433 : Nat.Prime 780433 := by norm_num
theorem hc1780433 : (K28Cubic.c1 : ZMod 780433) ≠ 0 := by decide
theorem hpExp780433 : ¬ 780433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 780433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp780457 : Nat.Prime 780457 := by norm_num
theorem hc1780457 : (K28Cubic.c1 : ZMod 780457) ≠ 0 := by decide
theorem hpExp780457 : ¬ 780457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 780457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp780523 : Nat.Prime 780523 := by norm_num
theorem hc1780523 : (K28Cubic.c1 : ZMod 780523) ≠ 0 := by decide
theorem hpExp780523 : ¬ 780523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 780523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp780587 : Nat.Prime 780587 := by norm_num
theorem hc1780587 : (K28Cubic.c1 : ZMod 780587) ≠ 0 := by decide
theorem hpExp780587 : ¬ 780587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 780587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp780613 : Nat.Prime 780613 := by norm_num
theorem hc1780613 : (K28Cubic.c1 : ZMod 780613) ≠ 0 := by decide
theorem hpExp780613 : ¬ 780613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 780613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp780649 : Nat.Prime 780649 := by norm_num
theorem hc1780649 : (K28Cubic.c1 : ZMod 780649) ≠ 0 := by decide
theorem hpExp780649 : ¬ 780649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 780649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp780667 : Nat.Prime 780667 := by norm_num
theorem hc1780667 : (K28Cubic.c1 : ZMod 780667) ≠ 0 := by decide
theorem hpExp780667 : ¬ 780667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 780667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp780671 : Nat.Prime 780671 := by norm_num
theorem hc1780671 : (K28Cubic.c1 : ZMod 780671) ≠ 0 := by decide
theorem hpExp780671 : ¬ 780671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 780671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp780679 : Nat.Prime 780679 := by norm_num
theorem hc1780679 : (K28Cubic.c1 : ZMod 780679) ≠ 0 := by decide
theorem hpExp780679 : ¬ 780679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 780679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp780683 : Nat.Prime 780683 := by norm_num
theorem hc1780683 : (K28Cubic.c1 : ZMod 780683) ≠ 0 := by decide
theorem hpExp780683 : ¬ 780683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 780683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp780697 : Nat.Prime 780697 := by norm_num
theorem hc1780697 : (K28Cubic.c1 : ZMod 780697) ≠ 0 := by decide
theorem hpExp780697 : ¬ 780697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 780697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp780707 : Nat.Prime 780707 := by norm_num
theorem hc1780707 : (K28Cubic.c1 : ZMod 780707) ≠ 0 := by decide
theorem hpExp780707 : ¬ 780707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 780707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp780721 : Nat.Prime 780721 := by norm_num
theorem hc1780721 : (K28Cubic.c1 : ZMod 780721) ≠ 0 := by decide
theorem hpExp780721 : ¬ 780721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 780721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp780799 : Nat.Prime 780799 := by norm_num
theorem hc1780799 : (K28Cubic.c1 : ZMod 780799) ≠ 0 := by decide
theorem hpExp780799 : ¬ 780799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 780799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp780817 : Nat.Prime 780817 := by norm_num
theorem hc1780817 : (K28Cubic.c1 : ZMod 780817) ≠ 0 := by decide
theorem hpExp780817 : ¬ 780817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 780817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp780833 : Nat.Prime 780833 := by norm_num
theorem hc1780833 : (K28Cubic.c1 : ZMod 780833) ≠ 0 := by decide
theorem hpExp780833 : ¬ 780833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 780833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp780841 : Nat.Prime 780841 := by norm_num
theorem hc1780841 : (K28Cubic.c1 : ZMod 780841) ≠ 0 := by decide
theorem hpExp780841 : ¬ 780841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 780841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp780851 : Nat.Prime 780851 := by norm_num
theorem hc1780851 : (K28Cubic.c1 : ZMod 780851) ≠ 0 := by decide
theorem hpExp780851 : ¬ 780851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 780851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp780853 : Nat.Prime 780853 := by norm_num
theorem hc1780853 : (K28Cubic.c1 : ZMod 780853) ≠ 0 := by decide
theorem hpExp780853 : ¬ 780853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 780853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp780877 : Nat.Prime 780877 := by norm_num
theorem hc1780877 : (K28Cubic.c1 : ZMod 780877) ≠ 0 := by decide
theorem hpExp780877 : ¬ 780877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 780877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp780889 : Nat.Prime 780889 := by norm_num
theorem hc1780889 : (K28Cubic.c1 : ZMod 780889) ≠ 0 := by decide
theorem hpExp780889 : ¬ 780889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 780889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp780917 : Nat.Prime 780917 := by norm_num
theorem hc1780917 : (K28Cubic.c1 : ZMod 780917) ≠ 0 := by decide
theorem hpExp780917 : ¬ 780917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 780917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp780931 : Nat.Prime 780931 := by norm_num
theorem hc1780931 : (K28Cubic.c1 : ZMod 780931) ≠ 0 := by decide
theorem hpExp780931 : ¬ 780931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 780931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp780973 : Nat.Prime 780973 := by norm_num
theorem hc1780973 : (K28Cubic.c1 : ZMod 780973) ≠ 0 := by decide
theorem hpExp780973 : ¬ 780973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 780973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp780991 : Nat.Prime 780991 := by norm_num
theorem hc1780991 : (K28Cubic.c1 : ZMod 780991) ≠ 0 := by decide
theorem hpExp780991 : ¬ 780991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 780991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp781003 : Nat.Prime 781003 := by norm_num
theorem hc1781003 : (K28Cubic.c1 : ZMod 781003) ≠ 0 := by decide
theorem hpExp781003 : ¬ 781003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 781003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp781007 : Nat.Prime 781007 := by norm_num
theorem hc1781007 : (K28Cubic.c1 : ZMod 781007) ≠ 0 := by decide
theorem hpExp781007 : ¬ 781007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 781007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp781043 : Nat.Prime 781043 := by norm_num
theorem hc1781043 : (K28Cubic.c1 : ZMod 781043) ≠ 0 := by decide
theorem hpExp781043 : ¬ 781043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 781043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp781063 : Nat.Prime 781063 := by norm_num
theorem hc1781063 : (K28Cubic.c1 : ZMod 781063) ≠ 0 := by decide
theorem hpExp781063 : ¬ 781063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 781063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp781087 : Nat.Prime 781087 := by norm_num
theorem hc1781087 : (K28Cubic.c1 : ZMod 781087) ≠ 0 := by decide
theorem hpExp781087 : ¬ 781087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 781087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp781111 : Nat.Prime 781111 := by norm_num
theorem hc1781111 : (K28Cubic.c1 : ZMod 781111) ≠ 0 := by decide
theorem hpExp781111 : ¬ 781111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 781111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp781127 : Nat.Prime 781127 := by norm_num
theorem hc1781127 : (K28Cubic.c1 : ZMod 781127) ≠ 0 := by decide
theorem hpExp781127 : ¬ 781127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 781127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp781129 : Nat.Prime 781129 := by norm_num
theorem hc1781129 : (K28Cubic.c1 : ZMod 781129) ≠ 0 := by decide
theorem hpExp781129 : ¬ 781129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 781129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp781139 : Nat.Prime 781139 := by norm_num
theorem hc1781139 : (K28Cubic.c1 : ZMod 781139) ≠ 0 := by decide
theorem hpExp781139 : ¬ 781139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 781139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp781163 : Nat.Prime 781163 := by norm_num
theorem hc1781163 : (K28Cubic.c1 : ZMod 781163) ≠ 0 := by decide
theorem hpExp781163 : ¬ 781163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 781163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp781171 : Nat.Prime 781171 := by norm_num
theorem hc1781171 : (K28Cubic.c1 : ZMod 781171) ≠ 0 := by decide
theorem hpExp781171 : ¬ 781171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 781171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp781199 : Nat.Prime 781199 := by norm_num
theorem hc1781199 : (K28Cubic.c1 : ZMod 781199) ≠ 0 := by decide
theorem hpExp781199 : ¬ 781199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 781199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp781211 : Nat.Prime 781211 := by norm_num
theorem hc1781211 : (K28Cubic.c1 : ZMod 781211) ≠ 0 := by decide
theorem hpExp781211 : ¬ 781211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 781211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp781217 : Nat.Prime 781217 := by norm_num
theorem hc1781217 : (K28Cubic.c1 : ZMod 781217) ≠ 0 := by decide
theorem hpExp781217 : ¬ 781217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 781217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp781243 : Nat.Prime 781243 := by norm_num
theorem hc1781243 : (K28Cubic.c1 : ZMod 781243) ≠ 0 := by decide
theorem hpExp781243 : ¬ 781243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 781243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp781247 : Nat.Prime 781247 := by norm_num
theorem hc1781247 : (K28Cubic.c1 : ZMod 781247) ≠ 0 := by decide
theorem hpExp781247 : ¬ 781247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 781247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp781271 : Nat.Prime 781271 := by norm_num
theorem hc1781271 : (K28Cubic.c1 : ZMod 781271) ≠ 0 := by decide
theorem hpExp781271 : ¬ 781271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 781271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp781307 : Nat.Prime 781307 := by norm_num
theorem hc1781307 : (K28Cubic.c1 : ZMod 781307) ≠ 0 := by decide
theorem hpExp781307 : ¬ 781307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 781307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp781309 : Nat.Prime 781309 := by norm_num
theorem hc1781309 : (K28Cubic.c1 : ZMod 781309) ≠ 0 := by decide
theorem hpExp781309 : ¬ 781309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 781309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp781327 : Nat.Prime 781327 := by norm_num
theorem hc1781327 : (K28Cubic.c1 : ZMod 781327) ≠ 0 := by decide
theorem hpExp781327 : ¬ 781327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 781327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp781351 : Nat.Prime 781351 := by norm_num
theorem hc1781351 : (K28Cubic.c1 : ZMod 781351) ≠ 0 := by decide
theorem hpExp781351 : ¬ 781351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 781351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp781397 : Nat.Prime 781397 := by norm_num
theorem hc1781397 : (K28Cubic.c1 : ZMod 781397) ≠ 0 := by decide
theorem hpExp781397 : ¬ 781397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 781397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp781399 : Nat.Prime 781399 := by norm_num
theorem hc1781399 : (K28Cubic.c1 : ZMod 781399) ≠ 0 := by decide
theorem hpExp781399 : ¬ 781399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 781399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp781409 : Nat.Prime 781409 := by norm_num
theorem hc1781409 : (K28Cubic.c1 : ZMod 781409) ≠ 0 := by decide
theorem hpExp781409 : ¬ 781409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 781409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp781423 : Nat.Prime 781423 := by norm_num
theorem hc1781423 : (K28Cubic.c1 : ZMod 781423) ≠ 0 := by decide
theorem hpExp781423 : ¬ 781423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 781423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp781427 : Nat.Prime 781427 := by norm_num
theorem hc1781427 : (K28Cubic.c1 : ZMod 781427) ≠ 0 := by decide
theorem hpExp781427 : ¬ 781427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 781427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp781433 : Nat.Prime 781433 := by norm_num
theorem hc1781433 : (K28Cubic.c1 : ZMod 781433) ≠ 0 := by decide
theorem hpExp781433 : ¬ 781433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 781433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp781453 : Nat.Prime 781453 := by norm_num
theorem hc1781453 : (K28Cubic.c1 : ZMod 781453) ≠ 0 := by decide
theorem hpExp781453 : ¬ 781453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 781453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp781481 : Nat.Prime 781481 := by norm_num
theorem hc1781481 : (K28Cubic.c1 : ZMod 781481) ≠ 0 := by decide
theorem hpExp781481 : ¬ 781481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 781481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp781511 : Nat.Prime 781511 := by norm_num
theorem hc1781511 : (K28Cubic.c1 : ZMod 781511) ≠ 0 := by decide
theorem hpExp781511 : ¬ 781511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 781511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp781513 : Nat.Prime 781513 := by norm_num
theorem hc1781513 : (K28Cubic.c1 : ZMod 781513) ≠ 0 := by decide
theorem hpExp781513 : ¬ 781513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 781513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp781519 : Nat.Prime 781519 := by norm_num
theorem hc1781519 : (K28Cubic.c1 : ZMod 781519) ≠ 0 := by decide
theorem hpExp781519 : ¬ 781519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 781519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp781523 : Nat.Prime 781523 := by norm_num
theorem hc1781523 : (K28Cubic.c1 : ZMod 781523) ≠ 0 := by decide
theorem hpExp781523 : ¬ 781523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 781523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp781559 : Nat.Prime 781559 := by norm_num
theorem hc1781559 : (K28Cubic.c1 : ZMod 781559) ≠ 0 := by decide
theorem hpExp781559 : ¬ 781559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 781559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp781567 : Nat.Prime 781567 := by norm_num
theorem hc1781567 : (K28Cubic.c1 : ZMod 781567) ≠ 0 := by decide
theorem hpExp781567 : ¬ 781567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 781567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp781589 : Nat.Prime 781589 := by norm_num
theorem hc1781589 : (K28Cubic.c1 : ZMod 781589) ≠ 0 := by decide
theorem hpExp781589 : ¬ 781589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 781589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp781601 : Nat.Prime 781601 := by norm_num
theorem hc1781601 : (K28Cubic.c1 : ZMod 781601) ≠ 0 := by decide
theorem hpExp781601 : ¬ 781601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 781601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp781607 : Nat.Prime 781607 := by norm_num
theorem hc1781607 : (K28Cubic.c1 : ZMod 781607) ≠ 0 := by decide
theorem hpExp781607 : ¬ 781607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 781607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp781619 : Nat.Prime 781619 := by norm_num
theorem hc1781619 : (K28Cubic.c1 : ZMod 781619) ≠ 0 := by decide
theorem hpExp781619 : ¬ 781619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 781619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp781631 : Nat.Prime 781631 := by norm_num
theorem hc1781631 : (K28Cubic.c1 : ZMod 781631) ≠ 0 := by decide
theorem hpExp781631 : ¬ 781631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 781631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp781633 : Nat.Prime 781633 := by norm_num
theorem hc1781633 : (K28Cubic.c1 : ZMod 781633) ≠ 0 := by decide
theorem hpExp781633 : ¬ 781633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 781633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp781661 : Nat.Prime 781661 := by norm_num
theorem hc1781661 : (K28Cubic.c1 : ZMod 781661) ≠ 0 := by decide
theorem hpExp781661 : ¬ 781661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 781661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp781681 : Nat.Prime 781681 := by norm_num
theorem hc1781681 : (K28Cubic.c1 : ZMod 781681) ≠ 0 := by decide
theorem hpExp781681 : ¬ 781681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 781681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp781721 : Nat.Prime 781721 := by norm_num
theorem hc1781721 : (K28Cubic.c1 : ZMod 781721) ≠ 0 := by decide
theorem hpExp781721 : ¬ 781721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 781721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp781741 : Nat.Prime 781741 := by norm_num
theorem hc1781741 : (K28Cubic.c1 : ZMod 781741) ≠ 0 := by decide
theorem hpExp781741 : ¬ 781741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 781741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp781799 : Nat.Prime 781799 := by norm_num
theorem hc1781799 : (K28Cubic.c1 : ZMod 781799) ≠ 0 := by decide
theorem hpExp781799 : ¬ 781799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 781799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp781819 : Nat.Prime 781819 := by norm_num
theorem hc1781819 : (K28Cubic.c1 : ZMod 781819) ≠ 0 := by decide
theorem hpExp781819 : ¬ 781819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 781819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp781853 : Nat.Prime 781853 := by norm_num
theorem hc1781853 : (K28Cubic.c1 : ZMod 781853) ≠ 0 := by decide
theorem hpExp781853 : ¬ 781853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 781853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp781861 : Nat.Prime 781861 := by norm_num
theorem hc1781861 : (K28Cubic.c1 : ZMod 781861) ≠ 0 := by decide
theorem hpExp781861 : ¬ 781861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 781861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp781897 : Nat.Prime 781897 := by norm_num
theorem hc1781897 : (K28Cubic.c1 : ZMod 781897) ≠ 0 := by decide
theorem hpExp781897 : ¬ 781897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 781897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp781919 : Nat.Prime 781919 := by norm_num
theorem hc1781919 : (K28Cubic.c1 : ZMod 781919) ≠ 0 := by decide
theorem hpExp781919 : ¬ 781919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 781919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp781967 : Nat.Prime 781967 := by norm_num
theorem hc1781967 : (K28Cubic.c1 : ZMod 781967) ≠ 0 := by decide
theorem hpExp781967 : ¬ 781967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 781967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp781969 : Nat.Prime 781969 := by norm_num
theorem hc1781969 : (K28Cubic.c1 : ZMod 781969) ≠ 0 := by decide
theorem hpExp781969 : ¬ 781969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 781969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp781987 : Nat.Prime 781987 := by norm_num
theorem hc1781987 : (K28Cubic.c1 : ZMod 781987) ≠ 0 := by decide
theorem hpExp781987 : ¬ 781987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 781987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp781999 : Nat.Prime 781999 := by norm_num
theorem hc1781999 : (K28Cubic.c1 : ZMod 781999) ≠ 0 := by decide
theorem hpExp781999 : ¬ 781999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 781999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp782003 : Nat.Prime 782003 := by norm_num
theorem hc1782003 : (K28Cubic.c1 : ZMod 782003) ≠ 0 := by decide
theorem hpExp782003 : ¬ 782003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 782003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp782009 : Nat.Prime 782009 := by norm_num
theorem hc1782009 : (K28Cubic.c1 : ZMod 782009) ≠ 0 := by decide
theorem hpExp782009 : ¬ 782009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 782009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp782087 : Nat.Prime 782087 := by norm_num
theorem hc1782087 : (K28Cubic.c1 : ZMod 782087) ≠ 0 := by decide
theorem hpExp782087 : ¬ 782087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 782087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp782107 : Nat.Prime 782107 := by norm_num
theorem hc1782107 : (K28Cubic.c1 : ZMod 782107) ≠ 0 := by decide
theorem hpExp782107 : ¬ 782107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 782107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp782129 : Nat.Prime 782129 := by norm_num
theorem hc1782129 : (K28Cubic.c1 : ZMod 782129) ≠ 0 := by decide
theorem hpExp782129 : ¬ 782129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 782129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp782147 : Nat.Prime 782147 := by norm_num
theorem hc1782147 : (K28Cubic.c1 : ZMod 782147) ≠ 0 := by decide
theorem hpExp782147 : ¬ 782147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 782147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp782183 : Nat.Prime 782183 := by norm_num
theorem hc1782183 : (K28Cubic.c1 : ZMod 782183) ≠ 0 := by decide
theorem hpExp782183 : ¬ 782183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 782183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp782189 : Nat.Prime 782189 := by norm_num
theorem hc1782189 : (K28Cubic.c1 : ZMod 782189) ≠ 0 := by decide
theorem hpExp782189 : ¬ 782189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 782189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp782191 : Nat.Prime 782191 := by norm_num
theorem hc1782191 : (K28Cubic.c1 : ZMod 782191) ≠ 0 := by decide
theorem hpExp782191 : ¬ 782191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 782191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp782209 : Nat.Prime 782209 := by norm_num
theorem hc1782209 : (K28Cubic.c1 : ZMod 782209) ≠ 0 := by decide
theorem hpExp782209 : ¬ 782209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 782209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp782219 : Nat.Prime 782219 := by norm_num
theorem hc1782219 : (K28Cubic.c1 : ZMod 782219) ≠ 0 := by decide
theorem hpExp782219 : ¬ 782219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 782219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp782231 : Nat.Prime 782231 := by norm_num
theorem hc1782231 : (K28Cubic.c1 : ZMod 782231) ≠ 0 := by decide
theorem hpExp782231 : ¬ 782231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 782231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp782251 : Nat.Prime 782251 := by norm_num
theorem hc1782251 : (K28Cubic.c1 : ZMod 782251) ≠ 0 := by decide
theorem hpExp782251 : ¬ 782251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 782251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp782263 : Nat.Prime 782263 := by norm_num
theorem hc1782263 : (K28Cubic.c1 : ZMod 782263) ≠ 0 := by decide
theorem hpExp782263 : ¬ 782263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 782263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp782267 : Nat.Prime 782267 := by norm_num
theorem hc1782267 : (K28Cubic.c1 : ZMod 782267) ≠ 0 := by decide
theorem hpExp782267 : ¬ 782267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 782267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp782297 : Nat.Prime 782297 := by norm_num
theorem hc1782297 : (K28Cubic.c1 : ZMod 782297) ≠ 0 := by decide
theorem hpExp782297 : ¬ 782297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 782297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp782329 : Nat.Prime 782329 := by norm_num
theorem hc1782329 : (K28Cubic.c1 : ZMod 782329) ≠ 0 := by decide
theorem hpExp782329 : ¬ 782329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 782329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp782339 : Nat.Prime 782339 := by norm_num
theorem hc1782339 : (K28Cubic.c1 : ZMod 782339) ≠ 0 := by decide
theorem hpExp782339 : ¬ 782339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 782339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp782371 : Nat.Prime 782371 := by norm_num
theorem hc1782371 : (K28Cubic.c1 : ZMod 782371) ≠ 0 := by decide
theorem hpExp782371 : ¬ 782371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 782371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp782381 : Nat.Prime 782381 := by norm_num
theorem hc1782381 : (K28Cubic.c1 : ZMod 782381) ≠ 0 := by decide
theorem hpExp782381 : ¬ 782381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 782381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp782389 : Nat.Prime 782389 := by norm_num
theorem hc1782389 : (K28Cubic.c1 : ZMod 782389) ≠ 0 := by decide
theorem hpExp782389 : ¬ 782389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 782389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp782393 : Nat.Prime 782393 := by norm_num
theorem hc1782393 : (K28Cubic.c1 : ZMod 782393) ≠ 0 := by decide
theorem hpExp782393 : ¬ 782393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 782393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp782443 : Nat.Prime 782443 := by norm_num
theorem hc1782443 : (K28Cubic.c1 : ZMod 782443) ≠ 0 := by decide
theorem hpExp782443 : ¬ 782443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 782443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp782461 : Nat.Prime 782461 := by norm_num
theorem hc1782461 : (K28Cubic.c1 : ZMod 782461) ≠ 0 := by decide
theorem hpExp782461 : ¬ 782461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 782461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp782473 : Nat.Prime 782473 := by norm_num
theorem hc1782473 : (K28Cubic.c1 : ZMod 782473) ≠ 0 := by decide
theorem hpExp782473 : ¬ 782473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 782473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp782489 : Nat.Prime 782489 := by norm_num
theorem hc1782489 : (K28Cubic.c1 : ZMod 782489) ≠ 0 := by decide
theorem hpExp782489 : ¬ 782489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 782489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp782497 : Nat.Prime 782497 := by norm_num
theorem hc1782497 : (K28Cubic.c1 : ZMod 782497) ≠ 0 := by decide
theorem hpExp782497 : ¬ 782497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 782497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp782501 : Nat.Prime 782501 := by norm_num
theorem hc1782501 : (K28Cubic.c1 : ZMod 782501) ≠ 0 := by decide
theorem hpExp782501 : ¬ 782501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 782501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp782581 : Nat.Prime 782581 := by norm_num
theorem hc1782581 : (K28Cubic.c1 : ZMod 782581) ≠ 0 := by decide
theorem hpExp782581 : ¬ 782581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 782581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp782611 : Nat.Prime 782611 := by norm_num
theorem hc1782611 : (K28Cubic.c1 : ZMod 782611) ≠ 0 := by decide
theorem hpExp782611 : ¬ 782611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 782611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp782641 : Nat.Prime 782641 := by norm_num
theorem hc1782641 : (K28Cubic.c1 : ZMod 782641) ≠ 0 := by decide
theorem hpExp782641 : ¬ 782641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 782641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp782669 : Nat.Prime 782669 := by norm_num
theorem hc1782669 : (K28Cubic.c1 : ZMod 782669) ≠ 0 := by decide
theorem hpExp782669 : ¬ 782669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 782669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp782671 : Nat.Prime 782671 := by norm_num
theorem hc1782671 : (K28Cubic.c1 : ZMod 782671) ≠ 0 := by decide
theorem hpExp782671 : ¬ 782671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 782671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp782687 : Nat.Prime 782687 := by norm_num
theorem hc1782687 : (K28Cubic.c1 : ZMod 782687) ≠ 0 := by decide
theorem hpExp782687 : ¬ 782687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 782687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp782689 : Nat.Prime 782689 := by norm_num
theorem hc1782689 : (K28Cubic.c1 : ZMod 782689) ≠ 0 := by decide
theorem hpExp782689 : ¬ 782689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 782689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp782707 : Nat.Prime 782707 := by norm_num
theorem hc1782707 : (K28Cubic.c1 : ZMod 782707) ≠ 0 := by decide
theorem hpExp782707 : ¬ 782707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 782707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp782711 : Nat.Prime 782711 := by norm_num
theorem hc1782711 : (K28Cubic.c1 : ZMod 782711) ≠ 0 := by decide
theorem hpExp782711 : ¬ 782711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 782711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp782723 : Nat.Prime 782723 := by norm_num
theorem hc1782723 : (K28Cubic.c1 : ZMod 782723) ≠ 0 := by decide
theorem hpExp782723 : ¬ 782723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 782723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp782791 : Nat.Prime 782791 := by norm_num
theorem hc1782791 : (K28Cubic.c1 : ZMod 782791) ≠ 0 := by decide
theorem hpExp782791 : ¬ 782791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 782791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp782849 : Nat.Prime 782849 := by norm_num
theorem hc1782849 : (K28Cubic.c1 : ZMod 782849) ≠ 0 := by decide
theorem hpExp782849 : ¬ 782849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 782849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp782861 : Nat.Prime 782861 := by norm_num
theorem hc1782861 : (K28Cubic.c1 : ZMod 782861) ≠ 0 := by decide
theorem hpExp782861 : ¬ 782861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 782861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp782911 : Nat.Prime 782911 := by norm_num
theorem hc1782911 : (K28Cubic.c1 : ZMod 782911) ≠ 0 := by decide
theorem hpExp782911 : ¬ 782911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 782911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block62208

/-- Raw-root certificates 62208 through 62463; original columns are stored explicitly. -/
def cert62208 : Fin 256 → RootCert := ![
  { original := ⟨62225, by norm_num⟩, p := 779591, hp := Block62208.hp779591, r := 46113, t := 201055, hrt := by decide, hc1 := Block62208.hc1779591, hpExp := Block62208.hpExp779591, ht := by decide },
  { original := ⟨62226, by norm_num⟩, p := 779591, hp := Block62208.hp779591, r := 336282, t := 54282, hrt := by decide, hc1 := Block62208.hc1779591, hpExp := Block62208.hpExp779591, ht := by decide },
  { original := ⟨62227, by norm_num⟩, p := 779591, hp := Block62208.hp779591, r := 690149, t := 524254, hrt := by decide, hc1 := Block62208.hc1779591, hpExp := Block62208.hpExp779591, ht := by decide },
  { original := ⟨62228, by norm_num⟩, p := 779599, hp := Block62208.hp779599, r := 87937, t := 565384, hrt := by decide, hc1 := Block62208.hc1779599, hpExp := Block62208.hpExp779599, ht := by decide },
  { original := ⟨62229, by norm_num⟩, p := 779599, hp := Block62208.hp779599, r := 540231, t := 679765, hrt := by decide, hc1 := Block62208.hc1779599, hpExp := Block62208.hpExp779599, ht := by decide },
  { original := ⟨62230, by norm_num⟩, p := 779599, hp := Block62208.hp779599, r := 632792, t := 314049, hrt := by decide, hc1 := Block62208.hc1779599, hpExp := Block62208.hpExp779599, ht := by decide },
  { original := ⟨62231, by norm_num⟩, p := 779609, hp := Block62208.hp779609, r := 469915, t := 610404, hrt := by decide, hc1 := Block62208.hc1779609, hpExp := Block62208.hpExp779609, ht := by decide },
  { original := ⟨62232, by norm_num⟩, p := 779621, hp := Block62208.hp779621, r := 90887, t := 723124, hrt := by decide, hc1 := Block62208.hc1779621, hpExp := Block62208.hpExp779621, ht := by decide },
  { original := ⟨62233, by norm_num⟩, p := 779621, hp := Block62208.hp779621, r := 528915, t := 297184, hrt := by decide, hc1 := Block62208.hc1779621, hpExp := Block62208.hpExp779621, ht := by decide },
  { original := ⟨62234, by norm_num⟩, p := 779621, hp := Block62208.hp779621, r := 608926, t := 538934, hrt := by decide, hc1 := Block62208.hc1779621, hpExp := Block62208.hpExp779621, ht := by decide },
  { original := ⟨62235, by norm_num⟩, p := 779657, hp := Block62208.hp779657, r := 274343, t := 384433, hrt := by decide, hc1 := Block62208.hc1779657, hpExp := Block62208.hpExp779657, ht := by decide },
  { original := ⟨62236, by norm_num⟩, p := 779659, hp := Block62208.hp779659, r := 108182, t := 612172, hrt := by decide, hc1 := Block62208.hc1779659, hpExp := Block62208.hpExp779659, ht := by decide },
  { original := ⟨62237, by norm_num⟩, p := 779659, hp := Block62208.hp779659, r := 343186, t := 377403, hrt := by decide, hc1 := Block62208.hc1779659, hpExp := Block62208.hpExp779659, ht := by decide },
  { original := ⟨62238, by norm_num⟩, p := 779659, hp := Block62208.hp779659, r := 404820, t := 569743, hrt := by decide, hc1 := Block62208.hc1779659, hpExp := Block62208.hpExp779659, ht := by decide },
  { original := ⟨62239, by norm_num⟩, p := 779699, hp := Block62208.hp779699, r := 240972, t := 36328, hrt := by decide, hc1 := Block62208.hc1779699, hpExp := Block62208.hpExp779699, ht := by decide },
  { original := ⟨62240, by norm_num⟩, p := 779731, hp := Block62208.hp779731, r := 322125, t := 476565, hrt := by decide, hc1 := Block62208.hc1779731, hpExp := Block62208.hpExp779731, ht := by decide },
  { original := ⟨62241, by norm_num⟩, p := 779747, hp := Block62208.hp779747, r := 690789, t := 221938, hrt := by decide, hc1 := Block62208.hc1779747, hpExp := Block62208.hpExp779747, ht := by decide },
  { original := ⟨62242, by norm_num⟩, p := 779749, hp := Block62208.hp779749, r := 777059, t := 744138, hrt := by decide, hc1 := Block62208.hc1779749, hpExp := Block62208.hpExp779749, ht := by decide },
  { original := ⟨62243, by norm_num⟩, p := 779761, hp := Block62208.hp779761, r := 92483, t := 101239, hrt := by decide, hc1 := Block62208.hc1779761, hpExp := Block62208.hpExp779761, ht := by decide },
  { original := ⟨62244, by norm_num⟩, p := 779761, hp := Block62208.hp779761, r := 593448, t := 779612, hrt := by decide, hc1 := Block62208.hc1779761, hpExp := Block62208.hpExp779761, ht := by decide },
  { original := ⟨62245, by norm_num⟩, p := 779761, hp := Block62208.hp779761, r := 752599, t := 678671, hrt := by decide, hc1 := Block62208.hc1779761, hpExp := Block62208.hpExp779761, ht := by decide },
  { original := ⟨62246, by norm_num⟩, p := 779771, hp := Block62208.hp779771, r := 770319, t := 406740, hrt := by decide, hc1 := Block62208.hc1779771, hpExp := Block62208.hpExp779771, ht := by decide },
  { original := ⟨62247, by norm_num⟩, p := 779791, hp := Block62208.hp779791, r := 479261, t := 113627, hrt := by decide, hc1 := Block62208.hc1779791, hpExp := Block62208.hpExp779791, ht := by decide },
  { original := ⟨62248, by norm_num⟩, p := 779791, hp := Block62208.hp779791, r := 602146, t := 276247, hrt := by decide, hc1 := Block62208.hc1779791, hpExp := Block62208.hpExp779791, ht := by decide },
  { original := ⟨62249, by norm_num⟩, p := 779791, hp := Block62208.hp779791, r := 604174, t := 389917, hrt := by decide, hc1 := Block62208.hc1779791, hpExp := Block62208.hpExp779791, ht := by decide },
  { original := ⟨62250, by norm_num⟩, p := 779797, hp := Block62208.hp779797, r := 664792, t := 426635, hrt := by decide, hc1 := Block62208.hc1779797, hpExp := Block62208.hpExp779797, ht := by decide },
  { original := ⟨62251, by norm_num⟩, p := 779827, hp := Block62208.hp779827, r := 530275, t := 385777, hrt := by decide, hc1 := Block62208.hc1779827, hpExp := Block62208.hpExp779827, ht := by decide },
  { original := ⟨62252, by norm_num⟩, p := 779827, hp := Block62208.hp779827, r := 600632, t := 15216, hrt := by decide, hc1 := Block62208.hc1779827, hpExp := Block62208.hpExp779827, ht := by decide },
  { original := ⟨62253, by norm_num⟩, p := 779827, hp := Block62208.hp779827, r := 713182, t := 378834, hrt := by decide, hc1 := Block62208.hc1779827, hpExp := Block62208.hpExp779827, ht := by decide },
  { original := ⟨62254, by norm_num⟩, p := 779837, hp := Block62208.hp779837, r := 389526, t := 87236, hrt := by decide, hc1 := Block62208.hc1779837, hpExp := Block62208.hpExp779837, ht := by decide },
  { original := ⟨62255, by norm_num⟩, p := 779869, hp := Block62208.hp779869, r := 642836, t := 73517, hrt := by decide, hc1 := Block62208.hc1779869, hpExp := Block62208.hpExp779869, ht := by decide },
  { original := ⟨62256, by norm_num⟩, p := 779873, hp := Block62208.hp779873, r := 214466, t := 409139, hrt := by decide, hc1 := Block62208.hc1779873, hpExp := Block62208.hpExp779873, ht := by decide },
  { original := ⟨62257, by norm_num⟩, p := 779887, hp := Block62208.hp779887, r := 16985, t := 450164, hrt := by decide, hc1 := Block62208.hc1779887, hpExp := Block62208.hpExp779887, ht := by decide },
  { original := ⟨62258, by norm_num⟩, p := 779887, hp := Block62208.hp779887, r := 565987, t := 723987, hrt := by decide, hc1 := Block62208.hc1779887, hpExp := Block62208.hpExp779887, ht := by decide },
  { original := ⟨62259, by norm_num⟩, p := 779887, hp := Block62208.hp779887, r := 764293, t := 385623, hrt := by decide, hc1 := Block62208.hc1779887, hpExp := Block62208.hpExp779887, ht := by decide },
  { original := ⟨62260, by norm_num⟩, p := 779899, hp := Block62208.hp779899, r := 504546, t := 530478, hrt := by decide, hc1 := Block62208.hc1779899, hpExp := Block62208.hpExp779899, ht := by decide },
  { original := ⟨62261, by norm_num⟩, p := 779927, hp := Block62208.hp779927, r := 21874, t := 705060, hrt := by decide, hc1 := Block62208.hc1779927, hpExp := Block62208.hpExp779927, ht := by decide },
  { original := ⟨62262, by norm_num⟩, p := 779939, hp := Block62208.hp779939, r := 267266, t := 524484, hrt := by decide, hc1 := Block62208.hc1779939, hpExp := Block62208.hpExp779939, ht := by decide },
  { original := ⟨62263, by norm_num⟩, p := 779971, hp := Block62208.hp779971, r := 544979, t := 207794, hrt := by decide, hc1 := Block62208.hc1779971, hpExp := Block62208.hpExp779971, ht := by decide },
  { original := ⟨62264, by norm_num⟩, p := 779981, hp := Block62208.hp779981, r := 100244, t := 552203, hrt := by decide, hc1 := Block62208.hc1779981, hpExp := Block62208.hpExp779981, ht := by decide },
  { original := ⟨62265, by norm_num⟩, p := 779983, hp := Block62208.hp779983, r := 392818, t := 279494, hrt := by decide, hc1 := Block62208.hc1779983, hpExp := Block62208.hpExp779983, ht := by decide },
  { original := ⟨62266, by norm_num⟩, p := 779993, hp := Block62208.hp779993, r := 327571, t := 716702, hrt := by decide, hc1 := Block62208.hc1779993, hpExp := Block62208.hpExp779993, ht := by decide },
  { original := ⟨62267, by norm_num⟩, p := 780029, hp := Block62208.hp780029, r := 209829, t := 133493, hrt := by decide, hc1 := Block62208.hc1780029, hpExp := Block62208.hpExp780029, ht := by decide },
  { original := ⟨62268, by norm_num⟩, p := 780037, hp := Block62208.hp780037, r := 204611, t := 180728, hrt := by decide, hc1 := Block62208.hc1780037, hpExp := Block62208.hpExp780037, ht := by decide },
  { original := ⟨62269, by norm_num⟩, p := 780041, hp := Block62208.hp780041, r := 176738, t := 758484, hrt := by decide, hc1 := Block62208.hc1780041, hpExp := Block62208.hpExp780041, ht := by decide },
  { original := ⟨62270, by norm_num⟩, p := 780049, hp := Block62208.hp780049, r := 759130, t := 578500, hrt := by decide, hc1 := Block62208.hc1780049, hpExp := Block62208.hpExp780049, ht := by decide },
  { original := ⟨62271, by norm_num⟩, p := 780061, hp := Block62208.hp780061, r := 82053, t := 523130, hrt := by decide, hc1 := Block62208.hc1780061, hpExp := Block62208.hpExp780061, ht := by decide },
  { original := ⟨62272, by norm_num⟩, p := 780119, hp := Block62208.hp780119, r := 462275, t := 569947, hrt := by decide, hc1 := Block62208.hc1780119, hpExp := Block62208.hpExp780119, ht := by decide },
  { original := ⟨62273, by norm_num⟩, p := 780163, hp := Block62208.hp780163, r := 31215, t := 134129, hrt := by decide, hc1 := Block62208.hc1780163, hpExp := Block62208.hpExp780163, ht := by decide },
  { original := ⟨62274, by norm_num⟩, p := 780163, hp := Block62208.hp780163, r := 38354, t := 83341, hrt := by decide, hc1 := Block62208.hc1780163, hpExp := Block62208.hpExp780163, ht := by decide },
  { original := ⟨62275, by norm_num⟩, p := 780163, hp := Block62208.hp780163, r := 383022, t := 562693, hrt := by decide, hc1 := Block62208.hc1780163, hpExp := Block62208.hpExp780163, ht := by decide },
  { original := ⟨62276, by norm_num⟩, p := 780173, hp := Block62208.hp780173, r := 33566, t := 65403, hrt := by decide, hc1 := Block62208.hc1780173, hpExp := Block62208.hpExp780173, ht := by decide },
  { original := ⟨62277, by norm_num⟩, p := 780173, hp := Block62208.hp780173, r := 521347, t := 332199, hrt := by decide, hc1 := Block62208.hc1780173, hpExp := Block62208.hpExp780173, ht := by decide },
  { original := ⟨62278, by norm_num⟩, p := 780173, hp := Block62208.hp780173, r := 761747, t := 382571, hrt := by decide, hc1 := Block62208.hc1780173, hpExp := Block62208.hpExp780173, ht := by decide },
  { original := ⟨62279, by norm_num⟩, p := 780179, hp := Block62208.hp780179, r := 618257, t := 295827, hrt := by decide, hc1 := Block62208.hc1780179, hpExp := Block62208.hpExp780179, ht := by decide },
  { original := ⟨62280, by norm_num⟩, p := 780191, hp := Block62208.hp780191, r := 219566, t := 4704, hrt := by decide, hc1 := Block62208.hc1780191, hpExp := Block62208.hpExp780191, ht := by decide },
  { original := ⟨62281, by norm_num⟩, p := 780211, hp := Block62208.hp780211, r := 653945, t := 283025, hrt := by decide, hc1 := Block62208.hc1780211, hpExp := Block62208.hpExp780211, ht := by decide },
  { original := ⟨62282, by norm_num⟩, p := 780223, hp := Block62208.hp780223, r := 39188, t := 659200, hrt := by decide, hc1 := Block62208.hc1780223, hpExp := Block62208.hpExp780223, ht := by decide },
  { original := ⟨62283, by norm_num⟩, p := 780233, hp := Block62208.hp780233, r := 692113, t := 31040, hrt := by decide, hc1 := Block62208.hc1780233, hpExp := Block62208.hpExp780233, ht := by decide },
  { original := ⟨62284, by norm_num⟩, p := 780257, hp := Block62208.hp780257, r := 387512, t := 487602, hrt := by decide, hc1 := Block62208.hc1780257, hpExp := Block62208.hpExp780257, ht := by decide },
  { original := ⟨62285, by norm_num⟩, p := 780323, hp := Block62208.hp780323, r := 55424, t := 673867, hrt := by decide, hc1 := Block62208.hc1780323, hpExp := Block62208.hpExp780323, ht := by decide },
  { original := ⟨62286, by norm_num⟩, p := 780343, hp := Block62208.hp780343, r := 74324, t := 50542, hrt := by decide, hc1 := Block62208.hc1780343, hpExp := Block62208.hpExp780343, ht := by decide },
  { original := ⟨62287, by norm_num⟩, p := 780343, hp := Block62208.hp780343, r := 436957, t := 2315, hrt := by decide, hc1 := Block62208.hc1780343, hpExp := Block62208.hpExp780343, ht := by decide },
  { original := ⟨62288, by norm_num⟩, p := 780343, hp := Block62208.hp780343, r := 547907, t := 727486, hrt := by decide, hc1 := Block62208.hc1780343, hpExp := Block62208.hpExp780343, ht := by decide },
  { original := ⟨62289, by norm_num⟩, p := 780347, hp := Block62208.hp780347, r := 695777, t := 12530, hrt := by decide, hc1 := Block62208.hc1780347, hpExp := Block62208.hpExp780347, ht := by decide },
  { original := ⟨62290, by norm_num⟩, p := 780371, hp := Block62208.hp780371, r := 729179, t := 416647, hrt := by decide, hc1 := Block62208.hc1780371, hpExp := Block62208.hpExp780371, ht := by decide },
  { original := ⟨62291, by norm_num⟩, p := 780379, hp := Block62208.hp780379, r := 676878, t := 394453, hrt := by decide, hc1 := Block62208.hc1780379, hpExp := Block62208.hpExp780379, ht := by decide },
  { original := ⟨62292, by norm_num⟩, p := 780383, hp := Block62208.hp780383, r := 711594, t := 490761, hrt := by decide, hc1 := Block62208.hc1780383, hpExp := Block62208.hpExp780383, ht := by decide },
  { original := ⟨62293, by norm_num⟩, p := 780389, hp := Block62208.hp780389, r := 161697, t := 634081, hrt := by decide, hc1 := Block62208.hc1780389, hpExp := Block62208.hpExp780389, ht := by decide },
  { original := ⟨62294, by norm_num⟩, p := 780389, hp := Block62208.hp780389, r := 247451, t := 65840, hrt := by decide, hc1 := Block62208.hc1780389, hpExp := Block62208.hpExp780389, ht := by decide },
  { original := ⟨62295, by norm_num⟩, p := 780389, hp := Block62208.hp780389, r := 397797, t := 80468, hrt := by decide, hc1 := Block62208.hc1780389, hpExp := Block62208.hpExp780389, ht := by decide },
  { original := ⟨62296, by norm_num⟩, p := 780401, hp := Block62208.hp780401, r := 532741, t := 392407, hrt := by decide, hc1 := Block62208.hc1780401, hpExp := Block62208.hpExp780401, ht := by decide },
  { original := ⟨62297, by norm_num⟩, p := 780433, hp := Block62208.hp780433, r := 61817, t := 323987, hrt := by decide, hc1 := Block62208.hc1780433, hpExp := Block62208.hpExp780433, ht := by decide },
  { original := ⟨62298, by norm_num⟩, p := 780433, hp := Block62208.hp780433, r := 307346, t := 39766, hrt := by decide, hc1 := Block62208.hc1780433, hpExp := Block62208.hpExp780433, ht := by decide },
  { original := ⟨62299, by norm_num⟩, p := 780433, hp := Block62208.hp780433, r := 775710, t := 416680, hrt := by decide, hc1 := Block62208.hc1780433, hpExp := Block62208.hpExp780433, ht := by decide },
  { original := ⟨62300, by norm_num⟩, p := 780457, hp := Block62208.hp780457, r := 649158, t := 357886, hrt := by decide, hc1 := Block62208.hc1780457, hpExp := Block62208.hpExp780457, ht := by decide },
  { original := ⟨62301, by norm_num⟩, p := 780523, hp := Block62208.hp780523, r := 90034, t := 385087, hrt := by decide, hc1 := Block62208.hc1780523, hpExp := Block62208.hpExp780523, ht := by decide },
  { original := ⟨62302, by norm_num⟩, p := 780587, hp := Block62208.hp780587, r := 35469, t := 460144, hrt := by decide, hc1 := Block62208.hc1780587, hpExp := Block62208.hpExp780587, ht := by decide },
  { original := ⟨62303, by norm_num⟩, p := 780613, hp := Block62208.hp780613, r := 412765, t := 289163, hrt := by decide, hc1 := Block62208.hc1780613, hpExp := Block62208.hpExp780613, ht := by decide },
  { original := ⟨62304, by norm_num⟩, p := 780649, hp := Block62208.hp780649, r := 531091, t := 500681, hrt := by decide, hc1 := Block62208.hc1780649, hpExp := Block62208.hpExp780649, ht := by decide },
  { original := ⟨62305, by norm_num⟩, p := 780667, hp := Block62208.hp780667, r := 593279, t := 263154, hrt := by decide, hc1 := Block62208.hc1780667, hpExp := Block62208.hpExp780667, ht := by decide },
  { original := ⟨62306, by norm_num⟩, p := 780671, hp := Block62208.hp780671, r := 58206, t := 30739, hrt := by decide, hc1 := Block62208.hc1780671, hpExp := Block62208.hpExp780671, ht := by decide },
  { original := ⟨62307, by norm_num⟩, p := 780671, hp := Block62208.hp780671, r := 71958, t := 572001, hrt := by decide, hc1 := Block62208.hc1780671, hpExp := Block62208.hpExp780671, ht := by decide },
  { original := ⟨62308, by norm_num⟩, p := 780671, hp := Block62208.hp780671, r := 162005, t := 177931, hrt := by decide, hc1 := Block62208.hc1780671, hpExp := Block62208.hpExp780671, ht := by decide },
  { original := ⟨62309, by norm_num⟩, p := 780679, hp := Block62208.hp780679, r := 132403, t := 493523, hrt := by decide, hc1 := Block62208.hc1780679, hpExp := Block62208.hpExp780679, ht := by decide },
  { original := ⟨62310, by norm_num⟩, p := 780679, hp := Block62208.hp780679, r := 360317, t := 672268, hrt := by decide, hc1 := Block62208.hc1780679, hpExp := Block62208.hpExp780679, ht := by decide },
  { original := ⟨62311, by norm_num⟩, p := 780679, hp := Block62208.hp780679, r := 775628, t := 395567, hrt := by decide, hc1 := Block62208.hc1780679, hpExp := Block62208.hpExp780679, ht := by decide },
  { original := ⟨62312, by norm_num⟩, p := 780683, hp := Block62208.hp780683, r := 713920, t := 306773, hrt := by decide, hc1 := Block62208.hc1780683, hpExp := Block62208.hpExp780683, ht := by decide },
  { original := ⟨62313, by norm_num⟩, p := 780697, hp := Block62208.hp780697, r := 77864, t := 527189, hrt := by decide, hc1 := Block62208.hc1780697, hpExp := Block62208.hpExp780697, ht := by decide },
  { original := ⟨62314, by norm_num⟩, p := 780707, hp := Block62208.hp780707, r := 1950, t := 536423, hrt := by decide, hc1 := Block62208.hc1780707, hpExp := Block62208.hpExp780707, ht := by decide },
  { original := ⟨62315, by norm_num⟩, p := 780721, hp := Block62208.hp780721, r := 298325, t := 104608, hrt := by decide, hc1 := Block62208.hc1780721, hpExp := Block62208.hpExp780721, ht := by decide },
  { original := ⟨62316, by norm_num⟩, p := 780799, hp := Block62208.hp780799, r := 731267, t := 709441, hrt := by decide, hc1 := Block62208.hc1780799, hpExp := Block62208.hpExp780799, ht := by decide },
  { original := ⟨62317, by norm_num⟩, p := 780817, hp := Block62208.hp780817, r := 130549, t := 295447, hrt := by decide, hc1 := Block62208.hc1780817, hpExp := Block62208.hpExp780817, ht := by decide },
  { original := ⟨62318, by norm_num⟩, p := 780833, hp := Block62208.hp780833, r := 744382, t := 179347, hrt := by decide, hc1 := Block62208.hc1780833, hpExp := Block62208.hpExp780833, ht := by decide },
  { original := ⟨62319, by norm_num⟩, p := 780841, hp := Block62208.hp780841, r := 114725, t := 120968, hrt := by decide, hc1 := Block62208.hc1780841, hpExp := Block62208.hpExp780841, ht := by decide },
  { original := ⟨62320, by norm_num⟩, p := 780851, hp := Block62208.hp780851, r := 147638, t := 240854, hrt := by decide, hc1 := Block62208.hc1780851, hpExp := Block62208.hpExp780851, ht := by decide },
  { original := ⟨62321, by norm_num⟩, p := 780853, hp := Block62208.hp780853, r := 286489, t := 595816, hrt := by decide, hc1 := Block62208.hc1780853, hpExp := Block62208.hpExp780853, ht := by decide },
  { original := ⟨62322, by norm_num⟩, p := 780853, hp := Block62208.hp780853, r := 307845, t := 119982, hrt := by decide, hc1 := Block62208.hc1780853, hpExp := Block62208.hpExp780853, ht := by decide },
  { original := ⟨62323, by norm_num⟩, p := 780853, hp := Block62208.hp780853, r := 520876, t := 65055, hrt := by decide, hc1 := Block62208.hc1780853, hpExp := Block62208.hpExp780853, ht := by decide },
  { original := ⟨62324, by norm_num⟩, p := 780877, hp := Block62208.hp780877, r := 315623, t := 55401, hrt := by decide, hc1 := Block62208.hc1780877, hpExp := Block62208.hpExp780877, ht := by decide },
  { original := ⟨62325, by norm_num⟩, p := 780889, hp := Block62208.hp780889, r := 67521, t := 466120, hrt := by decide, hc1 := Block62208.hc1780889, hpExp := Block62208.hpExp780889, ht := by decide },
  { original := ⟨62326, by norm_num⟩, p := 780917, hp := Block62208.hp780917, r := 164295, t := 410647, hrt := by decide, hc1 := Block62208.hc1780917, hpExp := Block62208.hpExp780917, ht := by decide },
  { original := ⟨62327, by norm_num⟩, p := 780917, hp := Block62208.hp780917, r := 379545, t := 607978, hrt := by decide, hc1 := Block62208.hc1780917, hpExp := Block62208.hpExp780917, ht := by decide },
  { original := ⟨62328, by norm_num⟩, p := 780917, hp := Block62208.hp780917, r := 609997, t := 543209, hrt := by decide, hc1 := Block62208.hc1780917, hpExp := Block62208.hpExp780917, ht := by decide },
  { original := ⟨62329, by norm_num⟩, p := 780931, hp := Block62208.hp780931, r := 478629, t := 384172, hrt := by decide, hc1 := Block62208.hc1780931, hpExp := Block62208.hpExp780931, ht := by decide },
  { original := ⟨62330, by norm_num⟩, p := 780973, hp := Block62208.hp780973, r := 107257, t := 641371, hrt := by decide, hc1 := Block62208.hc1780973, hpExp := Block62208.hpExp780973, ht := by decide },
  { original := ⟨62331, by norm_num⟩, p := 780991, hp := Block62208.hp780991, r := 125272, t := 378734, hrt := by decide, hc1 := Block62208.hc1780991, hpExp := Block62208.hpExp780991, ht := by decide },
  { original := ⟨62332, by norm_num⟩, p := 781003, hp := Block62208.hp781003, r := 93615, t := 511993, hrt := by decide, hc1 := Block62208.hc1781003, hpExp := Block62208.hpExp781003, ht := by decide },
  { original := ⟨62333, by norm_num⟩, p := 781003, hp := Block62208.hp781003, r := 180588, t := 14442, hrt := by decide, hc1 := Block62208.hc1781003, hpExp := Block62208.hpExp781003, ht := by decide },
  { original := ⟨62334, by norm_num⟩, p := 781003, hp := Block62208.hp781003, r := 633097, t := 254568, hrt := by decide, hc1 := Block62208.hc1781003, hpExp := Block62208.hpExp781003, ht := by decide },
  { original := ⟨62335, by norm_num⟩, p := 781007, hp := Block62208.hp781007, r := 671692, t := 600135, hrt := by decide, hc1 := Block62208.hc1781007, hpExp := Block62208.hpExp781007, ht := by decide },
  { original := ⟨62336, by norm_num⟩, p := 781043, hp := Block62208.hp781043, r := 220665, t := 71646, hrt := by decide, hc1 := Block62208.hc1781043, hpExp := Block62208.hpExp781043, ht := by decide },
  { original := ⟨62337, by norm_num⟩, p := 781063, hp := Block62208.hp781063, r := 179386, t := 736898, hrt := by decide, hc1 := Block62208.hc1781063, hpExp := Block62208.hpExp781063, ht := by decide },
  { original := ⟨62338, by norm_num⟩, p := 781087, hp := Block62208.hp781087, r := 131921, t := 548090, hrt := by decide, hc1 := Block62208.hc1781087, hpExp := Block62208.hpExp781087, ht := by decide },
  { original := ⟨62339, by norm_num⟩, p := 781111, hp := Block62208.hp781111, r := 7851, t := 433618, hrt := by decide, hc1 := Block62208.hc1781111, hpExp := Block62208.hpExp781111, ht := by decide },
  { original := ⟨62340, by norm_num⟩, p := 781111, hp := Block62208.hp781111, r := 33144, t := 727115, hrt := by decide, hc1 := Block62208.hc1781111, hpExp := Block62208.hpExp781111, ht := by decide },
  { original := ⟨62341, by norm_num⟩, p := 781111, hp := Block62208.hp781111, r := 537132, t := 401489, hrt := by decide, hc1 := Block62208.hc1781111, hpExp := Block62208.hpExp781111, ht := by decide },
  { original := ⟨62342, by norm_num⟩, p := 781127, hp := Block62208.hp781127, r := 255073, t := 64504, hrt := by decide, hc1 := Block62208.hc1781127, hpExp := Block62208.hpExp781127, ht := by decide },
  { original := ⟨62343, by norm_num⟩, p := 781127, hp := Block62208.hp781127, r := 359415, t := 359304, hrt := by decide, hc1 := Block62208.hc1781127, hpExp := Block62208.hpExp781127, ht := by decide },
  { original := ⟨62344, by norm_num⟩, p := 781127, hp := Block62208.hp781127, r := 736054, t := 357319, hrt := by decide, hc1 := Block62208.hc1781127, hpExp := Block62208.hpExp781127, ht := by decide },
  { original := ⟨62345, by norm_num⟩, p := 781129, hp := Block62208.hp781129, r := 766011, t := 230239, hrt := by decide, hc1 := Block62208.hc1781129, hpExp := Block62208.hpExp781129, ht := by decide },
  { original := ⟨62346, by norm_num⟩, p := 781139, hp := Block62208.hp781139, r := 274239, t := 289806, hrt := by decide, hc1 := Block62208.hc1781139, hpExp := Block62208.hpExp781139, ht := by decide },
  { original := ⟨62347, by norm_num⟩, p := 781139, hp := Block62208.hp781139, r := 439482, t := 143837, hrt := by decide, hc1 := Block62208.hc1781139, hpExp := Block62208.hpExp781139, ht := by decide },
  { original := ⟨62348, by norm_num⟩, p := 781139, hp := Block62208.hp781139, r := 473141, t := 347496, hrt := by decide, hc1 := Block62208.hc1781139, hpExp := Block62208.hpExp781139, ht := by decide },
  { original := ⟨62349, by norm_num⟩, p := 781163, hp := Block62208.hp781163, r := 290554, t := 560063, hrt := by decide, hc1 := Block62208.hc1781163, hpExp := Block62208.hpExp781163, ht := by decide },
  { original := ⟨62350, by norm_num⟩, p := 781163, hp := Block62208.hp781163, r := 534949, t := 618516, hrt := by decide, hc1 := Block62208.hc1781163, hpExp := Block62208.hpExp781163, ht := by decide },
  { original := ⟨62351, by norm_num⟩, p := 781163, hp := Block62208.hp781163, r := 539213, t := 383747, hrt := by decide, hc1 := Block62208.hc1781163, hpExp := Block62208.hpExp781163, ht := by decide },
  { original := ⟨62352, by norm_num⟩, p := 781171, hp := Block62208.hp781171, r := 450408, t := 322172, hrt := by decide, hc1 := Block62208.hc1781171, hpExp := Block62208.hpExp781171, ht := by decide },
  { original := ⟨62353, by norm_num⟩, p := 781199, hp := Block62208.hp781199, r := 32276, t := 162871, hrt := by decide, hc1 := Block62208.hc1781199, hpExp := Block62208.hpExp781199, ht := by decide },
  { original := ⟨62354, by norm_num⟩, p := 781199, hp := Block62208.hp781199, r := 346951, t := 370306, hrt := by decide, hc1 := Block62208.hc1781199, hpExp := Block62208.hpExp781199, ht := by decide },
  { original := ⟨62355, by norm_num⟩, p := 781199, hp := Block62208.hp781199, r := 386203, t := 248022, hrt := by decide, hc1 := Block62208.hc1781199, hpExp := Block62208.hpExp781199, ht := by decide },
  { original := ⟨62356, by norm_num⟩, p := 781211, hp := Block62208.hp781211, r := 58255, t := 562702, hrt := by decide, hc1 := Block62208.hc1781211, hpExp := Block62208.hpExp781211, ht := by decide },
  { original := ⟨62357, by norm_num⟩, p := 781211, hp := Block62208.hp781211, r := 327330, t := 542050, hrt := by decide, hc1 := Block62208.hc1781211, hpExp := Block62208.hpExp781211, ht := by decide },
  { original := ⟨62358, by norm_num⟩, p := 781211, hp := Block62208.hp781211, r := 548517, t := 457670, hrt := by decide, hc1 := Block62208.hc1781211, hpExp := Block62208.hpExp781211, ht := by decide },
  { original := ⟨62359, by norm_num⟩, p := 781217, hp := Block62208.hp781217, r := 726250, t := 394849, hrt := by decide, hc1 := Block62208.hc1781217, hpExp := Block62208.hpExp781217, ht := by decide },
  { original := ⟨62360, by norm_num⟩, p := 781243, hp := Block62208.hp781243, r := 269575, t := 456784, hrt := by decide, hc1 := Block62208.hc1781243, hpExp := Block62208.hpExp781243, ht := by decide },
  { original := ⟨62361, by norm_num⟩, p := 781247, hp := Block62208.hp781247, r := 657879, t := 332822, hrt := by decide, hc1 := Block62208.hc1781247, hpExp := Block62208.hpExp781247, ht := by decide },
  { original := ⟨62362, by norm_num⟩, p := 781271, hp := Block62208.hp781271, r := 726156, t := 18203, hrt := by decide, hc1 := Block62208.hc1781271, hpExp := Block62208.hpExp781271, ht := by decide },
  { original := ⟨62363, by norm_num⟩, p := 781307, hp := Block62208.hp781307, r := 592852, t := 89299, hrt := by decide, hc1 := Block62208.hc1781307, hpExp := Block62208.hpExp781307, ht := by decide },
  { original := ⟨62364, by norm_num⟩, p := 781309, hp := Block62208.hp781309, r := 677751, t := 499760, hrt := by decide, hc1 := Block62208.hc1781309, hpExp := Block62208.hpExp781309, ht := by decide },
  { original := ⟨62365, by norm_num⟩, p := 781327, hp := Block62208.hp781327, r := 748616, t := 674932, hrt := by decide, hc1 := Block62208.hc1781327, hpExp := Block62208.hpExp781327, ht := by decide },
  { original := ⟨62366, by norm_num⟩, p := 781351, hp := Block62208.hp781351, r := 778945, t := 470766, hrt := by decide, hc1 := Block62208.hc1781351, hpExp := Block62208.hpExp781351, ht := by decide },
  { original := ⟨62367, by norm_num⟩, p := 781397, hp := Block62208.hp781397, r := 736426, t := 502720, hrt := by decide, hc1 := Block62208.hc1781397, hpExp := Block62208.hpExp781397, ht := by decide },
  { original := ⟨62368, by norm_num⟩, p := 781399, hp := Block62208.hp781399, r := 382194, t := 450444, hrt := by decide, hc1 := Block62208.hc1781399, hpExp := Block62208.hpExp781399, ht := by decide },
  { original := ⟨62369, by norm_num⟩, p := 781409, hp := Block62208.hp781409, r := 23407, t := 432280, hrt := by decide, hc1 := Block62208.hc1781409, hpExp := Block62208.hpExp781409, ht := by decide },
  { original := ⟨62370, by norm_num⟩, p := 781409, hp := Block62208.hp781409, r := 291204, t := 287626, hrt := by decide, hc1 := Block62208.hc1781409, hpExp := Block62208.hpExp781409, ht := by decide },
  { original := ⟨62371, by norm_num⟩, p := 781409, hp := Block62208.hp781409, r := 647783, t := 61503, hrt := by decide, hc1 := Block62208.hc1781409, hpExp := Block62208.hpExp781409, ht := by decide },
  { original := ⟨62372, by norm_num⟩, p := 781423, hp := Block62208.hp781423, r := 479607, t := 707388, hrt := by decide, hc1 := Block62208.hc1781423, hpExp := Block62208.hpExp781423, ht := by decide },
  { original := ⟨62373, by norm_num⟩, p := 781427, hp := Block62208.hp781427, r := 468953, t := 614248, hrt := by decide, hc1 := Block62208.hc1781427, hpExp := Block62208.hpExp781427, ht := by decide },
  { original := ⟨62374, by norm_num⟩, p := 781433, hp := Block62208.hp781433, r := 185673, t := 722045, hrt := by decide, hc1 := Block62208.hc1781433, hpExp := Block62208.hpExp781433, ht := by decide },
  { original := ⟨62375, by norm_num⟩, p := 781433, hp := Block62208.hp781433, r := 244828, t := 481912, hrt := by decide, hc1 := Block62208.hc1781433, hpExp := Block62208.hpExp781433, ht := by decide },
  { original := ⟨62376, by norm_num⟩, p := 781433, hp := Block62208.hp781433, r := 517086, t := 358909, hrt := by decide, hc1 := Block62208.hc1781433, hpExp := Block62208.hpExp781433, ht := by decide },
  { original := ⟨62377, by norm_num⟩, p := 781453, hp := Block62208.hp781453, r := 151836, t := 386737, hrt := by decide, hc1 := Block62208.hc1781453, hpExp := Block62208.hpExp781453, ht := by decide },
  { original := ⟨62378, by norm_num⟩, p := 781453, hp := Block62208.hp781453, r := 189841, t := 538390, hrt := by decide, hc1 := Block62208.hc1781453, hpExp := Block62208.hpExp781453, ht := by decide },
  { original := ⟨62379, by norm_num⟩, p := 781453, hp := Block62208.hp781453, r := 620560, t := 637779, hrt := by decide, hc1 := Block62208.hc1781453, hpExp := Block62208.hpExp781453, ht := by decide },
  { original := ⟨62380, by norm_num⟩, p := 781481, hp := Block62208.hp781481, r := 337984, t := 585437, hrt := by decide, hc1 := Block62208.hc1781481, hpExp := Block62208.hpExp781481, ht := by decide },
  { original := ⟨62381, by norm_num⟩, p := 781511, hp := Block62208.hp781511, r := 319943, t := 209101, hrt := by decide, hc1 := Block62208.hc1781511, hpExp := Block62208.hpExp781511, ht := by decide },
  { original := ⟨62382, by norm_num⟩, p := 781513, hp := Block62208.hp781513, r := 397649, t := 593240, hrt := by decide, hc1 := Block62208.hc1781513, hpExp := Block62208.hpExp781513, ht := by decide },
  { original := ⟨62383, by norm_num⟩, p := 781519, hp := Block62208.hp781519, r := 763650, t := 632609, hrt := by decide, hc1 := Block62208.hc1781519, hpExp := Block62208.hpExp781519, ht := by decide },
  { original := ⟨62384, by norm_num⟩, p := 781523, hp := Block62208.hp781523, r := 400141, t := 578054, hrt := by decide, hc1 := Block62208.hc1781523, hpExp := Block62208.hpExp781523, ht := by decide },
  { original := ⟨62385, by norm_num⟩, p := 781559, hp := Block62208.hp781559, r := 488946, t := 296169, hrt := by decide, hc1 := Block62208.hc1781559, hpExp := Block62208.hpExp781559, ht := by decide },
  { original := ⟨62386, by norm_num⟩, p := 781559, hp := Block62208.hp781559, r := 573456, t := 617370, hrt := by decide, hc1 := Block62208.hc1781559, hpExp := Block62208.hpExp781559, ht := by decide },
  { original := ⟨62387, by norm_num⟩, p := 781559, hp := Block62208.hp781559, r := 607640, t := 649579, hrt := by decide, hc1 := Block62208.hc1781559, hpExp := Block62208.hpExp781559, ht := by decide },
  { original := ⟨62388, by norm_num⟩, p := 781567, hp := Block62208.hp781567, r := 763399, t := 526176, hrt := by decide, hc1 := Block62208.hc1781567, hpExp := Block62208.hpExp781567, ht := by decide },
  { original := ⟨62389, by norm_num⟩, p := 781589, hp := Block62208.hp781589, r := 303522, t := 20069, hrt := by decide, hc1 := Block62208.hc1781589, hpExp := Block62208.hpExp781589, ht := by decide },
  { original := ⟨62390, by norm_num⟩, p := 781601, hp := Block62208.hp781601, r := 526563, t := 707533, hrt := by decide, hc1 := Block62208.hc1781601, hpExp := Block62208.hpExp781601, ht := by decide },
  { original := ⟨62391, by norm_num⟩, p := 781607, hp := Block62208.hp781607, r := 579402, t := 24150, hrt := by decide, hc1 := Block62208.hc1781607, hpExp := Block62208.hpExp781607, ht := by decide },
  { original := ⟨62392, by norm_num⟩, p := 781619, hp := Block62208.hp781619, r := 152938, t := 712521, hrt := by decide, hc1 := Block62208.hc1781619, hpExp := Block62208.hpExp781619, ht := by decide },
  { original := ⟨62393, by norm_num⟩, p := 781631, hp := Block62208.hp781631, r := 446025, t := 34736, hrt := by decide, hc1 := Block62208.hc1781631, hpExp := Block62208.hpExp781631, ht := by decide },
  { original := ⟨62394, by norm_num⟩, p := 781633, hp := Block62208.hp781633, r := 123871, t := 424347, hrt := by decide, hc1 := Block62208.hc1781633, hpExp := Block62208.hpExp781633, ht := by decide },
  { original := ⟨62395, by norm_num⟩, p := 781633, hp := Block62208.hp781633, r := 393128, t := 587866, hrt := by decide, hc1 := Block62208.hc1781633, hpExp := Block62208.hpExp781633, ht := by decide },
  { original := ⟨62396, by norm_num⟩, p := 781633, hp := Block62208.hp781633, r := 764715, t := 551053, hrt := by decide, hc1 := Block62208.hc1781633, hpExp := Block62208.hpExp781633, ht := by decide },
  { original := ⟨62397, by norm_num⟩, p := 781661, hp := Block62208.hp781661, r := 51553, t := 479177, hrt := by decide, hc1 := Block62208.hc1781661, hpExp := Block62208.hpExp781661, ht := by decide },
  { original := ⟨62398, by norm_num⟩, p := 781681, hp := Block62208.hp781681, r := 152745, t := 499631, hrt := by decide, hc1 := Block62208.hc1781681, hpExp := Block62208.hpExp781681, ht := by decide },
  { original := ⟨62399, by norm_num⟩, p := 781721, hp := Block62208.hp781721, r := 551118, t := 239944, hrt := by decide, hc1 := Block62208.hc1781721, hpExp := Block62208.hpExp781721, ht := by decide },
  { original := ⟨62400, by norm_num⟩, p := 781741, hp := Block62208.hp781741, r := 255397, t := 95128, hrt := by decide, hc1 := Block62208.hc1781741, hpExp := Block62208.hpExp781741, ht := by decide },
  { original := ⟨62401, by norm_num⟩, p := 781741, hp := Block62208.hp781741, r := 479464, t := 398331, hrt := by decide, hc1 := Block62208.hc1781741, hpExp := Block62208.hpExp781741, ht := by decide },
  { original := ⟨62402, by norm_num⟩, p := 781741, hp := Block62208.hp781741, r := 545494, t := 288282, hrt := by decide, hc1 := Block62208.hc1781741, hpExp := Block62208.hpExp781741, ht := by decide },
  { original := ⟨62403, by norm_num⟩, p := 781799, hp := Block62208.hp781799, r := 229656, t := 94326, hrt := by decide, hc1 := Block62208.hc1781799, hpExp := Block62208.hpExp781799, ht := by decide },
  { original := ⟨62404, by norm_num⟩, p := 781819, hp := Block62208.hp781819, r := 598228, t := 314643, hrt := by decide, hc1 := Block62208.hc1781819, hpExp := Block62208.hpExp781819, ht := by decide },
  { original := ⟨62405, by norm_num⟩, p := 781853, hp := Block62208.hp781853, r := 775510, t := 76435, hrt := by decide, hc1 := Block62208.hc1781853, hpExp := Block62208.hpExp781853, ht := by decide },
  { original := ⟨62406, by norm_num⟩, p := 781861, hp := Block62208.hp781861, r := 121522, t := 532866, hrt := by decide, hc1 := Block62208.hc1781861, hpExp := Block62208.hpExp781861, ht := by decide },
  { original := ⟨62407, by norm_num⟩, p := 781897, hp := Block62208.hp781897, r := 199332, t := 221369, hrt := by decide, hc1 := Block62208.hc1781897, hpExp := Block62208.hpExp781897, ht := by decide },
  { original := ⟨62408, by norm_num⟩, p := 781897, hp := Block62208.hp781897, r := 546310, t := 562788, hrt := by decide, hc1 := Block62208.hc1781897, hpExp := Block62208.hpExp781897, ht := by decide },
  { original := ⟨62409, by norm_num⟩, p := 781897, hp := Block62208.hp781897, r := 750629, t := 779637, hrt := by decide, hc1 := Block62208.hc1781897, hpExp := Block62208.hpExp781897, ht := by decide },
  { original := ⟨62410, by norm_num⟩, p := 781919, hp := Block62208.hp781919, r := 494739, t := 629240, hrt := by decide, hc1 := Block62208.hc1781919, hpExp := Block62208.hpExp781919, ht := by decide },
  { original := ⟨62411, by norm_num⟩, p := 781967, hp := Block62208.hp781967, r := 369271, t := 305253, hrt := by decide, hc1 := Block62208.hc1781967, hpExp := Block62208.hpExp781967, ht := by decide },
  { original := ⟨62412, by norm_num⟩, p := 781967, hp := Block62208.hp781967, r := 391206, t := 557757, hrt := by decide, hc1 := Block62208.hc1781967, hpExp := Block62208.hpExp781967, ht := by decide },
  { original := ⟨62413, by norm_num⟩, p := 781967, hp := Block62208.hp781967, r := 743804, t := 700924, hrt := by decide, hc1 := Block62208.hc1781967, hpExp := Block62208.hpExp781967, ht := by decide },
  { original := ⟨62414, by norm_num⟩, p := 781969, hp := Block62208.hp781969, r := 441787, t := 134868, hrt := by decide, hc1 := Block62208.hc1781969, hpExp := Block62208.hpExp781969, ht := by decide },
  { original := ⟨62415, by norm_num⟩, p := 781987, hp := Block62208.hp781987, r := 657910, t := 66738, hrt := by decide, hc1 := Block62208.hc1781987, hpExp := Block62208.hpExp781987, ht := by decide },
  { original := ⟨62416, by norm_num⟩, p := 781999, hp := Block62208.hp781999, r := 388459, t := 614759, hrt := by decide, hc1 := Block62208.hc1781999, hpExp := Block62208.hpExp781999, ht := by decide },
  { original := ⟨62417, by norm_num⟩, p := 781999, hp := Block62208.hp781999, r := 416800, t := 369315, hrt := by decide, hc1 := Block62208.hc1781999, hpExp := Block62208.hpExp781999, ht := by decide },
  { original := ⟨62418, by norm_num⟩, p := 781999, hp := Block62208.hp781999, r := 492291, t := 579924, hrt := by decide, hc1 := Block62208.hc1781999, hpExp := Block62208.hpExp781999, ht := by decide },
  { original := ⟨62419, by norm_num⟩, p := 782003, hp := Block62208.hp782003, r := 455955, t := 216103, hrt := by decide, hc1 := Block62208.hc1782003, hpExp := Block62208.hpExp782003, ht := by decide },
  { original := ⟨62420, by norm_num⟩, p := 782009, hp := Block62208.hp782009, r := 528261, t := 544431, hrt := by decide, hc1 := Block62208.hc1782009, hpExp := Block62208.hpExp782009, ht := by decide },
  { original := ⟨62421, by norm_num⟩, p := 782087, hp := Block62208.hp782087, r := 338817, t := 575164, hrt := by decide, hc1 := Block62208.hc1782087, hpExp := Block62208.hpExp782087, ht := by decide },
  { original := ⟨62422, by norm_num⟩, p := 782107, hp := Block62208.hp782107, r := 685922, t := 649417, hrt := by decide, hc1 := Block62208.hc1782107, hpExp := Block62208.hpExp782107, ht := by decide },
  { original := ⟨62423, by norm_num⟩, p := 782129, hp := Block62208.hp782129, r := 196322, t := 758270, hrt := by decide, hc1 := Block62208.hc1782129, hpExp := Block62208.hpExp782129, ht := by decide },
  { original := ⟨62424, by norm_num⟩, p := 782147, hp := Block62208.hp782147, r := 21537, t := 13305, hrt := by decide, hc1 := Block62208.hc1782147, hpExp := Block62208.hpExp782147, ht := by decide },
  { original := ⟨62425, by norm_num⟩, p := 782147, hp := Block62208.hp782147, r := 190125, t := 332307, hrt := by decide, hc1 := Block62208.hc1782147, hpExp := Block62208.hpExp782147, ht := by decide },
  { original := ⟨62426, by norm_num⟩, p := 782147, hp := Block62208.hp782147, r := 355365, t := 436535, hrt := by decide, hc1 := Block62208.hc1782147, hpExp := Block62208.hpExp782147, ht := by decide },
  { original := ⟨62427, by norm_num⟩, p := 782183, hp := Block62208.hp782183, r := 671628, t := 496587, hrt := by decide, hc1 := Block62208.hc1782183, hpExp := Block62208.hpExp782183, ht := by decide },
  { original := ⟨62428, by norm_num⟩, p := 782189, hp := Block62208.hp782189, r := 433245, t := 658315, hrt := by decide, hc1 := Block62208.hc1782189, hpExp := Block62208.hpExp782189, ht := by decide },
  { original := ⟨62429, by norm_num⟩, p := 782191, hp := Block62208.hp782191, r := 63347, t := 385718, hrt := by decide, hc1 := Block62208.hc1782191, hpExp := Block62208.hpExp782191, ht := by decide },
  { original := ⟨62430, by norm_num⟩, p := 782209, hp := Block62208.hp782209, r := 305793, t := 645618, hrt := by decide, hc1 := Block62208.hc1782209, hpExp := Block62208.hpExp782209, ht := by decide },
  { original := ⟨62431, by norm_num⟩, p := 782209, hp := Block62208.hp782209, r := 338406, t := 558814, hrt := by decide, hc1 := Block62208.hc1782209, hpExp := Block62208.hpExp782209, ht := by decide },
  { original := ⟨62432, by norm_num⟩, p := 782209, hp := Block62208.hp782209, r := 567163, t := 359986, hrt := by decide, hc1 := Block62208.hc1782209, hpExp := Block62208.hpExp782209, ht := by decide },
  { original := ⟨62433, by norm_num⟩, p := 782219, hp := Block62208.hp782219, r := 220647, t := 296179, hrt := by decide, hc1 := Block62208.hc1782219, hpExp := Block62208.hpExp782219, ht := by decide },
  { original := ⟨62434, by norm_num⟩, p := 782231, hp := Block62208.hp782231, r := 47975, t := 162950, hrt := by decide, hc1 := Block62208.hc1782231, hpExp := Block62208.hpExp782231, ht := by decide },
  { original := ⟨62435, by norm_num⟩, p := 782231, hp := Block62208.hp782231, r := 352756, t := 412094, hrt := by decide, hc1 := Block62208.hc1782231, hpExp := Block62208.hpExp782231, ht := by decide },
  { original := ⟨62436, by norm_num⟩, p := 782231, hp := Block62208.hp782231, r := 405311, t := 207187, hrt := by decide, hc1 := Block62208.hc1782231, hpExp := Block62208.hpExp782231, ht := by decide },
  { original := ⟨62437, by norm_num⟩, p := 782251, hp := Block62208.hp782251, r := 656040, t := 404754, hrt := by decide, hc1 := Block62208.hc1782251, hpExp := Block62208.hpExp782251, ht := by decide },
  { original := ⟨62438, by norm_num⟩, p := 782263, hp := Block62208.hp782263, r := 306014, t := 423192, hrt := by decide, hc1 := Block62208.hc1782263, hpExp := Block62208.hpExp782263, ht := by decide },
  { original := ⟨62439, by norm_num⟩, p := 782267, hp := Block62208.hp782267, r := 124840, t := 524103, hrt := by decide, hc1 := Block62208.hc1782267, hpExp := Block62208.hpExp782267, ht := by decide },
  { original := ⟨62440, by norm_num⟩, p := 782267, hp := Block62208.hp782267, r := 550029, t := 88860, hrt := by decide, hc1 := Block62208.hc1782267, hpExp := Block62208.hpExp782267, ht := by decide },
  { original := ⟨62441, by norm_num⟩, p := 782267, hp := Block62208.hp782267, r := 766488, t := 169304, hrt := by decide, hc1 := Block62208.hc1782267, hpExp := Block62208.hpExp782267, ht := by decide },
  { original := ⟨62442, by norm_num⟩, p := 782297, hp := Block62208.hp782297, r := 744240, t := 536740, hrt := by decide, hc1 := Block62208.hc1782297, hpExp := Block62208.hpExp782297, ht := by decide },
  { original := ⟨62443, by norm_num⟩, p := 782329, hp := Block62208.hp782329, r := 208225, t := 328236, hrt := by decide, hc1 := Block62208.hc1782329, hpExp := Block62208.hpExp782329, ht := by decide },
  { original := ⟨62444, by norm_num⟩, p := 782339, hp := Block62208.hp782339, r := 156205, t := 752623, hrt := by decide, hc1 := Block62208.hc1782339, hpExp := Block62208.hpExp782339, ht := by decide },
  { original := ⟨62445, by norm_num⟩, p := 782371, hp := Block62208.hp782371, r := 43578, t := 171372, hrt := by decide, hc1 := Block62208.hc1782371, hpExp := Block62208.hpExp782371, ht := by decide },
  { original := ⟨62446, by norm_num⟩, p := 782371, hp := Block62208.hp782371, r := 131070, t := 171519, hrt := by decide, hc1 := Block62208.hc1782371, hpExp := Block62208.hpExp782371, ht := by decide },
  { original := ⟨62447, by norm_num⟩, p := 782371, hp := Block62208.hp782371, r := 556268, t := 439480, hrt := by decide, hc1 := Block62208.hc1782371, hpExp := Block62208.hpExp782371, ht := by decide },
  { original := ⟨62448, by norm_num⟩, p := 782381, hp := Block62208.hp782381, r := 458940, t := 394405, hrt := by decide, hc1 := Block62208.hc1782381, hpExp := Block62208.hpExp782381, ht := by decide },
  { original := ⟨62449, by norm_num⟩, p := 782381, hp := Block62208.hp782381, r := 616806, t := 172046, hrt := by decide, hc1 := Block62208.hc1782381, hpExp := Block62208.hpExp782381, ht := by decide },
  { original := ⟨62450, by norm_num⟩, p := 782381, hp := Block62208.hp782381, r := 623946, t := 215930, hrt := by decide, hc1 := Block62208.hc1782381, hpExp := Block62208.hpExp782381, ht := by decide },
  { original := ⟨62451, by norm_num⟩, p := 782389, hp := Block62208.hp782389, r := 579918, t := 152520, hrt := by decide, hc1 := Block62208.hc1782389, hpExp := Block62208.hpExp782389, ht := by decide },
  { original := ⟨62452, by norm_num⟩, p := 782389, hp := Block62208.hp782389, r := 693675, t := 726700, hrt := by decide, hc1 := Block62208.hc1782389, hpExp := Block62208.hpExp782389, ht := by decide },
  { original := ⟨62453, by norm_num⟩, p := 782389, hp := Block62208.hp782389, r := 752791, t := 685558, hrt := by decide, hc1 := Block62208.hc1782389, hpExp := Block62208.hpExp782389, ht := by decide },
  { original := ⟨62454, by norm_num⟩, p := 782393, hp := Block62208.hp782393, r := 209962, t := 359668, hrt := by decide, hc1 := Block62208.hc1782393, hpExp := Block62208.hpExp782393, ht := by decide },
  { original := ⟨62455, by norm_num⟩, p := 782443, hp := Block62208.hp782443, r := 687082, t := 146994, hrt := by decide, hc1 := Block62208.hc1782443, hpExp := Block62208.hpExp782443, ht := by decide },
  { original := ⟨62456, by norm_num⟩, p := 782461, hp := Block62208.hp782461, r := 779261, t := 173453, hrt := by decide, hc1 := Block62208.hc1782461, hpExp := Block62208.hpExp782461, ht := by decide },
  { original := ⟨62457, by norm_num⟩, p := 782473, hp := Block62208.hp782473, r := 345117, t := 608787, hrt := by decide, hc1 := Block62208.hc1782473, hpExp := Block62208.hpExp782473, ht := by decide },
  { original := ⟨62458, by norm_num⟩, p := 782489, hp := Block62208.hp782489, r := 313742, t := 547551, hrt := by decide, hc1 := Block62208.hc1782489, hpExp := Block62208.hpExp782489, ht := by decide },
  { original := ⟨62459, by norm_num⟩, p := 782497, hp := Block62208.hp782497, r := 702985, t := 308683, hrt := by decide, hc1 := Block62208.hc1782497, hpExp := Block62208.hpExp782497, ht := by decide },
  { original := ⟨62460, by norm_num⟩, p := 782501, hp := Block62208.hp782501, r := 277170, t := 294596, hrt := by decide, hc1 := Block62208.hc1782501, hpExp := Block62208.hpExp782501, ht := by decide },
  { original := ⟨62461, by norm_num⟩, p := 782501, hp := Block62208.hp782501, r := 408261, t := 86212, hrt := by decide, hc1 := Block62208.hc1782501, hpExp := Block62208.hpExp782501, ht := by decide },
  { original := ⟨62462, by norm_num⟩, p := 782501, hp := Block62208.hp782501, r := 550335, t := 401693, hrt := by decide, hc1 := Block62208.hc1782501, hpExp := Block62208.hpExp782501, ht := by decide },
  { original := ⟨62463, by norm_num⟩, p := 782581, hp := Block62208.hp782581, r := 405646, t := 3746, hrt := by decide, hc1 := Block62208.hc1782581, hpExp := Block62208.hpExp782581, ht := by decide },
  { original := ⟨62464, by norm_num⟩, p := 782611, hp := Block62208.hp782611, r := 425569, t := 518984, hrt := by decide, hc1 := Block62208.hc1782611, hpExp := Block62208.hpExp782611, ht := by decide },
  { original := ⟨62465, by norm_num⟩, p := 782641, hp := Block62208.hp782641, r := 17908, t := 645577, hrt := by decide, hc1 := Block62208.hc1782641, hpExp := Block62208.hpExp782641, ht := by decide },
  { original := ⟨62466, by norm_num⟩, p := 782641, hp := Block62208.hp782641, r := 300920, t := 661795, hrt := by decide, hc1 := Block62208.hc1782641, hpExp := Block62208.hpExp782641, ht := by decide },
  { original := ⟨62467, by norm_num⟩, p := 782641, hp := Block62208.hp782641, r := 584121, t := 257910, hrt := by decide, hc1 := Block62208.hc1782641, hpExp := Block62208.hpExp782641, ht := by decide },
  { original := ⟨62468, by norm_num⟩, p := 782669, hp := Block62208.hp782669, r := 526255, t := 471216, hrt := by decide, hc1 := Block62208.hc1782669, hpExp := Block62208.hpExp782669, ht := by decide },
  { original := ⟨62469, by norm_num⟩, p := 782671, hp := Block62208.hp782671, r := 598381, t := 146569, hrt := by decide, hc1 := Block62208.hc1782671, hpExp := Block62208.hpExp782671, ht := by decide },
  { original := ⟨62470, by norm_num⟩, p := 782687, hp := Block62208.hp782687, r := 221809, t := 726685, hrt := by decide, hc1 := Block62208.hc1782687, hpExp := Block62208.hpExp782687, ht := by decide },
  { original := ⟨62471, by norm_num⟩, p := 782689, hp := Block62208.hp782689, r := 262352, t := 780064, hrt := by decide, hc1 := Block62208.hc1782689, hpExp := Block62208.hpExp782689, ht := by decide },
  { original := ⟨62472, by norm_num⟩, p := 782707, hp := Block62208.hp782707, r := 123291, t := 517873, hrt := by decide, hc1 := Block62208.hc1782707, hpExp := Block62208.hpExp782707, ht := by decide },
  { original := ⟨62473, by norm_num⟩, p := 782711, hp := Block62208.hp782711, r := 20949, t := 740619, hrt := by decide, hc1 := Block62208.hc1782711, hpExp := Block62208.hpExp782711, ht := by decide },
  { original := ⟨62474, by norm_num⟩, p := 782711, hp := Block62208.hp782711, r := 197979, t := 547584, hrt := by decide, hc1 := Block62208.hc1782711, hpExp := Block62208.hpExp782711, ht := by decide },
  { original := ⟨62475, by norm_num⟩, p := 782711, hp := Block62208.hp782711, r := 680394, t := 277219, hrt := by decide, hc1 := Block62208.hc1782711, hpExp := Block62208.hpExp782711, ht := by decide },
  { original := ⟨62476, by norm_num⟩, p := 782723, hp := Block62208.hp782723, r := 659806, t := 673473, hrt := by decide, hc1 := Block62208.hc1782723, hpExp := Block62208.hpExp782723, ht := by decide },
  { original := ⟨62477, by norm_num⟩, p := 782791, hp := Block62208.hp782791, r := 7266, t := 728970, hrt := by decide, hc1 := Block62208.hc1782791, hpExp := Block62208.hpExp782791, ht := by decide },
  { original := ⟨62478, by norm_num⟩, p := 782849, hp := Block62208.hp782849, r := 71059, t := 214386, hrt := by decide, hc1 := Block62208.hc1782849, hpExp := Block62208.hpExp782849, ht := by decide },
  { original := ⟨62479, by norm_num⟩, p := 782861, hp := Block62208.hp782861, r := 11483, t := 42844, hrt := by decide, hc1 := Block62208.hc1782861, hpExp := Block62208.hpExp782861, ht := by decide },
  { original := ⟨62480, by norm_num⟩, p := 782911, hp := Block62208.hp782911, r := 172150, t := 314387, hrt := by decide, hc1 := Block62208.hc1782911, hpExp := Block62208.hpExp782911, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime62208 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert62208 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert62208_original : CertSeq 62208 cert62208 := by intro i; fin_cases i <;> rfl

theorem cert62208_rawRoot (i : Fin 256) : rawEval (cert62208 i).p (cert62208 i).r = 0 := by
  exact cert_rawRoot (cert62208 i)

@[simp] theorem prime62208_absNorm (i : Fin 256) :
    (prime62208 i).asIdeal.absNorm = (cert62208 i).p := by
  simp [prime62208]

@[simp] theorem prime62208_inertiaDeg (i : Fin 256) :
    (prime62208 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime62208]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert62208_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert62208_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime62208_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime62208_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
