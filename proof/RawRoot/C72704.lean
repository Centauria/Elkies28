import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block72704
theorem hp920869 : Nat.Prime 920869 := by norm_num
theorem hc1920869 : (K28Cubic.c1 : ZMod 920869) ≠ 0 := by decide
theorem hpExp920869 : ¬ 920869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 920869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp920921 : Nat.Prime 920921 := by norm_num
theorem hc1920921 : (K28Cubic.c1 : ZMod 920921) ≠ 0 := by decide
theorem hpExp920921 : ¬ 920921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 920921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp920947 : Nat.Prime 920947 := by norm_num
theorem hc1920947 : (K28Cubic.c1 : ZMod 920947) ≠ 0 := by decide
theorem hpExp920947 : ¬ 920947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 920947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp920951 : Nat.Prime 920951 := by norm_num
theorem hc1920951 : (K28Cubic.c1 : ZMod 920951) ≠ 0 := by decide
theorem hpExp920951 : ¬ 920951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 920951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp920957 : Nat.Prime 920957 := by norm_num
theorem hc1920957 : (K28Cubic.c1 : ZMod 920957) ≠ 0 := by decide
theorem hpExp920957 : ¬ 920957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 920957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp920963 : Nat.Prime 920963 := by norm_num
theorem hc1920963 : (K28Cubic.c1 : ZMod 920963) ≠ 0 := by decide
theorem hpExp920963 : ¬ 920963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 920963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp920971 : Nat.Prime 920971 := by norm_num
theorem hc1920971 : (K28Cubic.c1 : ZMod 920971) ≠ 0 := by decide
theorem hpExp920971 : ¬ 920971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 920971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp920999 : Nat.Prime 920999 := by norm_num
theorem hc1920999 : (K28Cubic.c1 : ZMod 920999) ≠ 0 := by decide
theorem hpExp920999 : ¬ 920999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 920999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp921007 : Nat.Prime 921007 := by norm_num
theorem hc1921007 : (K28Cubic.c1 : ZMod 921007) ≠ 0 := by decide
theorem hpExp921007 : ¬ 921007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 921007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp921029 : Nat.Prime 921029 := by norm_num
theorem hc1921029 : (K28Cubic.c1 : ZMod 921029) ≠ 0 := by decide
theorem hpExp921029 : ¬ 921029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 921029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp921031 : Nat.Prime 921031 := by norm_num
theorem hc1921031 : (K28Cubic.c1 : ZMod 921031) ≠ 0 := by decide
theorem hpExp921031 : ¬ 921031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 921031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp921073 : Nat.Prime 921073 := by norm_num
theorem hc1921073 : (K28Cubic.c1 : ZMod 921073) ≠ 0 := by decide
theorem hpExp921073 : ¬ 921073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 921073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp921079 : Nat.Prime 921079 := by norm_num
theorem hc1921079 : (K28Cubic.c1 : ZMod 921079) ≠ 0 := by decide
theorem hpExp921079 : ¬ 921079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 921079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp921133 : Nat.Prime 921133 := by norm_num
theorem hc1921133 : (K28Cubic.c1 : ZMod 921133) ≠ 0 := by decide
theorem hpExp921133 : ¬ 921133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 921133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp921157 : Nat.Prime 921157 := by norm_num
theorem hc1921157 : (K28Cubic.c1 : ZMod 921157) ≠ 0 := by decide
theorem hpExp921157 : ¬ 921157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 921157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp921191 : Nat.Prime 921191 := by norm_num
theorem hc1921191 : (K28Cubic.c1 : ZMod 921191) ≠ 0 := by decide
theorem hpExp921191 : ¬ 921191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 921191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp921197 : Nat.Prime 921197 := by norm_num
theorem hc1921197 : (K28Cubic.c1 : ZMod 921197) ≠ 0 := by decide
theorem hpExp921197 : ¬ 921197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 921197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp921199 : Nat.Prime 921199 := by norm_num
theorem hc1921199 : (K28Cubic.c1 : ZMod 921199) ≠ 0 := by decide
theorem hpExp921199 : ¬ 921199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 921199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp921223 : Nat.Prime 921223 := by norm_num
theorem hc1921223 : (K28Cubic.c1 : ZMod 921223) ≠ 0 := by decide
theorem hpExp921223 : ¬ 921223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 921223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp921241 : Nat.Prime 921241 := by norm_num
theorem hc1921241 : (K28Cubic.c1 : ZMod 921241) ≠ 0 := by decide
theorem hpExp921241 : ¬ 921241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 921241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp921257 : Nat.Prime 921257 := by norm_num
theorem hc1921257 : (K28Cubic.c1 : ZMod 921257) ≠ 0 := by decide
theorem hpExp921257 : ¬ 921257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 921257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp921287 : Nat.Prime 921287 := by norm_num
theorem hc1921287 : (K28Cubic.c1 : ZMod 921287) ≠ 0 := by decide
theorem hpExp921287 : ¬ 921287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 921287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp921293 : Nat.Prime 921293 := by norm_num
theorem hc1921293 : (K28Cubic.c1 : ZMod 921293) ≠ 0 := by decide
theorem hpExp921293 : ¬ 921293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 921293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp921331 : Nat.Prime 921331 := by norm_num
theorem hc1921331 : (K28Cubic.c1 : ZMod 921331) ≠ 0 := by decide
theorem hpExp921331 : ¬ 921331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 921331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp921353 : Nat.Prime 921353 := by norm_num
theorem hc1921353 : (K28Cubic.c1 : ZMod 921353) ≠ 0 := by decide
theorem hpExp921353 : ¬ 921353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 921353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp921373 : Nat.Prime 921373 := by norm_num
theorem hc1921373 : (K28Cubic.c1 : ZMod 921373) ≠ 0 := by decide
theorem hpExp921373 : ¬ 921373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 921373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp921379 : Nat.Prime 921379 := by norm_num
theorem hc1921379 : (K28Cubic.c1 : ZMod 921379) ≠ 0 := by decide
theorem hpExp921379 : ¬ 921379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 921379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp921407 : Nat.Prime 921407 := by norm_num
theorem hc1921407 : (K28Cubic.c1 : ZMod 921407) ≠ 0 := by decide
theorem hpExp921407 : ¬ 921407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 921407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp921409 : Nat.Prime 921409 := by norm_num
theorem hc1921409 : (K28Cubic.c1 : ZMod 921409) ≠ 0 := by decide
theorem hpExp921409 : ¬ 921409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 921409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp921457 : Nat.Prime 921457 := by norm_num
theorem hc1921457 : (K28Cubic.c1 : ZMod 921457) ≠ 0 := by decide
theorem hpExp921457 : ¬ 921457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 921457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp921463 : Nat.Prime 921463 := by norm_num
theorem hc1921463 : (K28Cubic.c1 : ZMod 921463) ≠ 0 := by decide
theorem hpExp921463 : ¬ 921463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 921463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp921491 : Nat.Prime 921491 := by norm_num
theorem hc1921491 : (K28Cubic.c1 : ZMod 921491) ≠ 0 := by decide
theorem hpExp921491 : ¬ 921491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 921491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp921497 : Nat.Prime 921497 := by norm_num
theorem hc1921497 : (K28Cubic.c1 : ZMod 921497) ≠ 0 := by decide
theorem hpExp921497 : ¬ 921497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 921497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp921499 : Nat.Prime 921499 := by norm_num
theorem hc1921499 : (K28Cubic.c1 : ZMod 921499) ≠ 0 := by decide
theorem hpExp921499 : ¬ 921499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 921499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp921517 : Nat.Prime 921517 := by norm_num
theorem hc1921517 : (K28Cubic.c1 : ZMod 921517) ≠ 0 := by decide
theorem hpExp921517 : ¬ 921517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 921517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp921523 : Nat.Prime 921523 := by norm_num
theorem hc1921523 : (K28Cubic.c1 : ZMod 921523) ≠ 0 := by decide
theorem hpExp921523 : ¬ 921523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 921523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp921563 : Nat.Prime 921563 := by norm_num
theorem hc1921563 : (K28Cubic.c1 : ZMod 921563) ≠ 0 := by decide
theorem hpExp921563 : ¬ 921563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 921563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp921581 : Nat.Prime 921581 := by norm_num
theorem hc1921581 : (K28Cubic.c1 : ZMod 921581) ≠ 0 := by decide
theorem hpExp921581 : ¬ 921581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 921581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp921589 : Nat.Prime 921589 := by norm_num
theorem hc1921589 : (K28Cubic.c1 : ZMod 921589) ≠ 0 := by decide
theorem hpExp921589 : ¬ 921589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 921589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp921601 : Nat.Prime 921601 := by norm_num
theorem hc1921601 : (K28Cubic.c1 : ZMod 921601) ≠ 0 := by decide
theorem hpExp921601 : ¬ 921601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 921601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp921629 : Nat.Prime 921629 := by norm_num
theorem hc1921629 : (K28Cubic.c1 : ZMod 921629) ≠ 0 := by decide
theorem hpExp921629 : ¬ 921629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 921629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp921637 : Nat.Prime 921637 := by norm_num
theorem hc1921637 : (K28Cubic.c1 : ZMod 921637) ≠ 0 := by decide
theorem hpExp921637 : ¬ 921637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 921637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp921643 : Nat.Prime 921643 := by norm_num
theorem hc1921643 : (K28Cubic.c1 : ZMod 921643) ≠ 0 := by decide
theorem hpExp921643 : ¬ 921643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 921643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp921647 : Nat.Prime 921647 := by norm_num
theorem hc1921647 : (K28Cubic.c1 : ZMod 921647) ≠ 0 := by decide
theorem hpExp921647 : ¬ 921647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 921647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp921677 : Nat.Prime 921677 := by norm_num
theorem hc1921677 : (K28Cubic.c1 : ZMod 921677) ≠ 0 := by decide
theorem hpExp921677 : ¬ 921677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 921677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp921733 : Nat.Prime 921733 := by norm_num
theorem hc1921733 : (K28Cubic.c1 : ZMod 921733) ≠ 0 := by decide
theorem hpExp921733 : ¬ 921733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 921733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp921737 : Nat.Prime 921737 := by norm_num
theorem hc1921737 : (K28Cubic.c1 : ZMod 921737) ≠ 0 := by decide
theorem hpExp921737 : ¬ 921737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 921737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp921743 : Nat.Prime 921743 := by norm_num
theorem hc1921743 : (K28Cubic.c1 : ZMod 921743) ≠ 0 := by decide
theorem hpExp921743 : ¬ 921743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 921743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp921749 : Nat.Prime 921749 := by norm_num
theorem hc1921749 : (K28Cubic.c1 : ZMod 921749) ≠ 0 := by decide
theorem hpExp921749 : ¬ 921749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 921749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp921751 : Nat.Prime 921751 := by norm_num
theorem hc1921751 : (K28Cubic.c1 : ZMod 921751) ≠ 0 := by decide
theorem hpExp921751 : ¬ 921751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 921751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp921779 : Nat.Prime 921779 := by norm_num
theorem hc1921779 : (K28Cubic.c1 : ZMod 921779) ≠ 0 := by decide
theorem hpExp921779 : ¬ 921779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 921779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp921787 : Nat.Prime 921787 := by norm_num
theorem hc1921787 : (K28Cubic.c1 : ZMod 921787) ≠ 0 := by decide
theorem hpExp921787 : ¬ 921787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 921787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp921821 : Nat.Prime 921821 := by norm_num
theorem hc1921821 : (K28Cubic.c1 : ZMod 921821) ≠ 0 := by decide
theorem hpExp921821 : ¬ 921821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 921821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp921841 : Nat.Prime 921841 := by norm_num
theorem hc1921841 : (K28Cubic.c1 : ZMod 921841) ≠ 0 := by decide
theorem hpExp921841 : ¬ 921841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 921841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp921871 : Nat.Prime 921871 := by norm_num
theorem hc1921871 : (K28Cubic.c1 : ZMod 921871) ≠ 0 := by decide
theorem hpExp921871 : ¬ 921871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 921871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp921887 : Nat.Prime 921887 := by norm_num
theorem hc1921887 : (K28Cubic.c1 : ZMod 921887) ≠ 0 := by decide
theorem hpExp921887 : ¬ 921887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 921887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp921901 : Nat.Prime 921901 := by norm_num
theorem hc1921901 : (K28Cubic.c1 : ZMod 921901) ≠ 0 := by decide
theorem hpExp921901 : ¬ 921901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 921901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp921911 : Nat.Prime 921911 := by norm_num
theorem hc1921911 : (K28Cubic.c1 : ZMod 921911) ≠ 0 := by decide
theorem hpExp921911 : ¬ 921911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 921911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp921913 : Nat.Prime 921913 := by norm_num
theorem hc1921913 : (K28Cubic.c1 : ZMod 921913) ≠ 0 := by decide
theorem hpExp921913 : ¬ 921913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 921913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp922021 : Nat.Prime 922021 := by norm_num
theorem hc1922021 : (K28Cubic.c1 : ZMod 922021) ≠ 0 := by decide
theorem hpExp922021 : ¬ 922021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 922021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp922037 : Nat.Prime 922037 := by norm_num
theorem hc1922037 : (K28Cubic.c1 : ZMod 922037) ≠ 0 := by decide
theorem hpExp922037 : ¬ 922037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 922037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp922039 : Nat.Prime 922039 := by norm_num
theorem hc1922039 : (K28Cubic.c1 : ZMod 922039) ≠ 0 := by decide
theorem hpExp922039 : ¬ 922039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 922039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp922067 : Nat.Prime 922067 := by norm_num
theorem hc1922067 : (K28Cubic.c1 : ZMod 922067) ≠ 0 := by decide
theorem hpExp922067 : ¬ 922067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 922067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp922069 : Nat.Prime 922069 := by norm_num
theorem hc1922069 : (K28Cubic.c1 : ZMod 922069) ≠ 0 := by decide
theorem hpExp922069 : ¬ 922069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 922069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp922073 : Nat.Prime 922073 := by norm_num
theorem hc1922073 : (K28Cubic.c1 : ZMod 922073) ≠ 0 := by decide
theorem hpExp922073 : ¬ 922073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 922073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp922081 : Nat.Prime 922081 := by norm_num
theorem hc1922081 : (K28Cubic.c1 : ZMod 922081) ≠ 0 := by decide
theorem hpExp922081 : ¬ 922081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 922081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp922087 : Nat.Prime 922087 := by norm_num
theorem hc1922087 : (K28Cubic.c1 : ZMod 922087) ≠ 0 := by decide
theorem hpExp922087 : ¬ 922087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 922087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp922099 : Nat.Prime 922099 := by norm_num
theorem hc1922099 : (K28Cubic.c1 : ZMod 922099) ≠ 0 := by decide
theorem hpExp922099 : ¬ 922099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 922099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp922123 : Nat.Prime 922123 := by norm_num
theorem hc1922123 : (K28Cubic.c1 : ZMod 922123) ≠ 0 := by decide
theorem hpExp922123 : ¬ 922123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 922123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp922169 : Nat.Prime 922169 := by norm_num
theorem hc1922169 : (K28Cubic.c1 : ZMod 922169) ≠ 0 := by decide
theorem hpExp922169 : ¬ 922169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 922169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp922211 : Nat.Prime 922211 := by norm_num
theorem hc1922211 : (K28Cubic.c1 : ZMod 922211) ≠ 0 := by decide
theorem hpExp922211 : ¬ 922211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 922211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp922217 : Nat.Prime 922217 := by norm_num
theorem hc1922217 : (K28Cubic.c1 : ZMod 922217) ≠ 0 := by decide
theorem hpExp922217 : ¬ 922217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 922217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp922223 : Nat.Prime 922223 := by norm_num
theorem hc1922223 : (K28Cubic.c1 : ZMod 922223) ≠ 0 := by decide
theorem hpExp922223 : ¬ 922223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 922223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp922237 : Nat.Prime 922237 := by norm_num
theorem hc1922237 : (K28Cubic.c1 : ZMod 922237) ≠ 0 := by decide
theorem hpExp922237 : ¬ 922237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 922237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp922283 : Nat.Prime 922283 := by norm_num
theorem hc1922283 : (K28Cubic.c1 : ZMod 922283) ≠ 0 := by decide
theorem hpExp922283 : ¬ 922283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 922283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp922289 : Nat.Prime 922289 := by norm_num
theorem hc1922289 : (K28Cubic.c1 : ZMod 922289) ≠ 0 := by decide
theorem hpExp922289 : ¬ 922289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 922289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp922291 : Nat.Prime 922291 := by norm_num
theorem hc1922291 : (K28Cubic.c1 : ZMod 922291) ≠ 0 := by decide
theorem hpExp922291 : ¬ 922291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 922291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp922303 : Nat.Prime 922303 := by norm_num
theorem hc1922303 : (K28Cubic.c1 : ZMod 922303) ≠ 0 := by decide
theorem hpExp922303 : ¬ 922303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 922303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp922309 : Nat.Prime 922309 := by norm_num
theorem hc1922309 : (K28Cubic.c1 : ZMod 922309) ≠ 0 := by decide
theorem hpExp922309 : ¬ 922309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 922309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp922321 : Nat.Prime 922321 := by norm_num
theorem hc1922321 : (K28Cubic.c1 : ZMod 922321) ≠ 0 := by decide
theorem hpExp922321 : ¬ 922321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 922321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp922331 : Nat.Prime 922331 := by norm_num
theorem hc1922331 : (K28Cubic.c1 : ZMod 922331) ≠ 0 := by decide
theorem hpExp922331 : ¬ 922331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 922331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp922333 : Nat.Prime 922333 := by norm_num
theorem hc1922333 : (K28Cubic.c1 : ZMod 922333) ≠ 0 := by decide
theorem hpExp922333 : ¬ 922333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 922333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp922351 : Nat.Prime 922351 := by norm_num
theorem hc1922351 : (K28Cubic.c1 : ZMod 922351) ≠ 0 := by decide
theorem hpExp922351 : ¬ 922351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 922351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp922357 : Nat.Prime 922357 := by norm_num
theorem hc1922357 : (K28Cubic.c1 : ZMod 922357) ≠ 0 := by decide
theorem hpExp922357 : ¬ 922357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 922357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp922367 : Nat.Prime 922367 := by norm_num
theorem hc1922367 : (K28Cubic.c1 : ZMod 922367) ≠ 0 := by decide
theorem hpExp922367 : ¬ 922367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 922367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp922391 : Nat.Prime 922391 := by norm_num
theorem hc1922391 : (K28Cubic.c1 : ZMod 922391) ≠ 0 := by decide
theorem hpExp922391 : ¬ 922391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 922391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp922423 : Nat.Prime 922423 := by norm_num
theorem hc1922423 : (K28Cubic.c1 : ZMod 922423) ≠ 0 := by decide
theorem hpExp922423 : ¬ 922423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 922423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp922451 : Nat.Prime 922451 := by norm_num
theorem hc1922451 : (K28Cubic.c1 : ZMod 922451) ≠ 0 := by decide
theorem hpExp922451 : ¬ 922451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 922451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp922463 : Nat.Prime 922463 := by norm_num
theorem hc1922463 : (K28Cubic.c1 : ZMod 922463) ≠ 0 := by decide
theorem hpExp922463 : ¬ 922463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 922463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp922487 : Nat.Prime 922487 := by norm_num
theorem hc1922487 : (K28Cubic.c1 : ZMod 922487) ≠ 0 := by decide
theorem hpExp922487 : ¬ 922487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 922487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp922489 : Nat.Prime 922489 := by norm_num
theorem hc1922489 : (K28Cubic.c1 : ZMod 922489) ≠ 0 := by decide
theorem hpExp922489 : ¬ 922489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 922489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp922499 : Nat.Prime 922499 := by norm_num
theorem hc1922499 : (K28Cubic.c1 : ZMod 922499) ≠ 0 := by decide
theorem hpExp922499 : ¬ 922499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 922499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp922513 : Nat.Prime 922513 := by norm_num
theorem hc1922513 : (K28Cubic.c1 : ZMod 922513) ≠ 0 := by decide
theorem hpExp922513 : ¬ 922513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 922513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp922531 : Nat.Prime 922531 := by norm_num
theorem hc1922531 : (K28Cubic.c1 : ZMod 922531) ≠ 0 := by decide
theorem hpExp922531 : ¬ 922531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 922531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp922549 : Nat.Prime 922549 := by norm_num
theorem hc1922549 : (K28Cubic.c1 : ZMod 922549) ≠ 0 := by decide
theorem hpExp922549 : ¬ 922549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 922549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp922561 : Nat.Prime 922561 := by norm_num
theorem hc1922561 : (K28Cubic.c1 : ZMod 922561) ≠ 0 := by decide
theorem hpExp922561 : ¬ 922561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 922561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp922601 : Nat.Prime 922601 := by norm_num
theorem hc1922601 : (K28Cubic.c1 : ZMod 922601) ≠ 0 := by decide
theorem hpExp922601 : ¬ 922601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 922601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp922613 : Nat.Prime 922613 := by norm_num
theorem hc1922613 : (K28Cubic.c1 : ZMod 922613) ≠ 0 := by decide
theorem hpExp922613 : ¬ 922613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 922613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp922619 : Nat.Prime 922619 := by norm_num
theorem hc1922619 : (K28Cubic.c1 : ZMod 922619) ≠ 0 := by decide
theorem hpExp922619 : ¬ 922619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 922619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp922627 : Nat.Prime 922627 := by norm_num
theorem hc1922627 : (K28Cubic.c1 : ZMod 922627) ≠ 0 := by decide
theorem hpExp922627 : ¬ 922627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 922627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp922631 : Nat.Prime 922631 := by norm_num
theorem hc1922631 : (K28Cubic.c1 : ZMod 922631) ≠ 0 := by decide
theorem hpExp922631 : ¬ 922631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 922631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp922637 : Nat.Prime 922637 := by norm_num
theorem hc1922637 : (K28Cubic.c1 : ZMod 922637) ≠ 0 := by decide
theorem hpExp922637 : ¬ 922637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 922637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp922639 : Nat.Prime 922639 := by norm_num
theorem hc1922639 : (K28Cubic.c1 : ZMod 922639) ≠ 0 := by decide
theorem hpExp922639 : ¬ 922639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 922639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp922643 : Nat.Prime 922643 := by norm_num
theorem hc1922643 : (K28Cubic.c1 : ZMod 922643) ≠ 0 := by decide
theorem hpExp922643 : ¬ 922643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 922643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp922667 : Nat.Prime 922667 := by norm_num
theorem hc1922667 : (K28Cubic.c1 : ZMod 922667) ≠ 0 := by decide
theorem hpExp922667 : ¬ 922667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 922667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp922679 : Nat.Prime 922679 := by norm_num
theorem hc1922679 : (K28Cubic.c1 : ZMod 922679) ≠ 0 := by decide
theorem hpExp922679 : ¬ 922679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 922679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp922681 : Nat.Prime 922681 := by norm_num
theorem hc1922681 : (K28Cubic.c1 : ZMod 922681) ≠ 0 := by decide
theorem hpExp922681 : ¬ 922681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 922681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp922699 : Nat.Prime 922699 := by norm_num
theorem hc1922699 : (K28Cubic.c1 : ZMod 922699) ≠ 0 := by decide
theorem hpExp922699 : ¬ 922699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 922699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp922717 : Nat.Prime 922717 := by norm_num
theorem hc1922717 : (K28Cubic.c1 : ZMod 922717) ≠ 0 := by decide
theorem hpExp922717 : ¬ 922717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 922717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp922729 : Nat.Prime 922729 := by norm_num
theorem hc1922729 : (K28Cubic.c1 : ZMod 922729) ≠ 0 := by decide
theorem hpExp922729 : ¬ 922729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 922729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp922741 : Nat.Prime 922741 := by norm_num
theorem hc1922741 : (K28Cubic.c1 : ZMod 922741) ≠ 0 := by decide
theorem hpExp922741 : ¬ 922741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 922741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp922781 : Nat.Prime 922781 := by norm_num
theorem hc1922781 : (K28Cubic.c1 : ZMod 922781) ≠ 0 := by decide
theorem hpExp922781 : ¬ 922781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 922781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp922807 : Nat.Prime 922807 := by norm_num
theorem hc1922807 : (K28Cubic.c1 : ZMod 922807) ≠ 0 := by decide
theorem hpExp922807 : ¬ 922807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 922807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp922813 : Nat.Prime 922813 := by norm_num
theorem hc1922813 : (K28Cubic.c1 : ZMod 922813) ≠ 0 := by decide
theorem hpExp922813 : ¬ 922813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 922813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp922993 : Nat.Prime 922993 := by norm_num
theorem hc1922993 : (K28Cubic.c1 : ZMod 922993) ≠ 0 := by decide
theorem hpExp922993 : ¬ 922993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 922993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp923023 : Nat.Prime 923023 := by norm_num
theorem hc1923023 : (K28Cubic.c1 : ZMod 923023) ≠ 0 := by decide
theorem hpExp923023 : ¬ 923023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 923023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp923053 : Nat.Prime 923053 := by norm_num
theorem hc1923053 : (K28Cubic.c1 : ZMod 923053) ≠ 0 := by decide
theorem hpExp923053 : ¬ 923053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 923053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp923107 : Nat.Prime 923107 := by norm_num
theorem hc1923107 : (K28Cubic.c1 : ZMod 923107) ≠ 0 := by decide
theorem hpExp923107 : ¬ 923107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 923107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp923123 : Nat.Prime 923123 := by norm_num
theorem hc1923123 : (K28Cubic.c1 : ZMod 923123) ≠ 0 := by decide
theorem hpExp923123 : ¬ 923123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 923123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp923129 : Nat.Prime 923129 := by norm_num
theorem hc1923129 : (K28Cubic.c1 : ZMod 923129) ≠ 0 := by decide
theorem hpExp923129 : ¬ 923129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 923129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp923141 : Nat.Prime 923141 := by norm_num
theorem hc1923141 : (K28Cubic.c1 : ZMod 923141) ≠ 0 := by decide
theorem hpExp923141 : ¬ 923141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 923141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp923147 : Nat.Prime 923147 := by norm_num
theorem hc1923147 : (K28Cubic.c1 : ZMod 923147) ≠ 0 := by decide
theorem hpExp923147 : ¬ 923147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 923147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp923177 : Nat.Prime 923177 := by norm_num
theorem hc1923177 : (K28Cubic.c1 : ZMod 923177) ≠ 0 := by decide
theorem hpExp923177 : ¬ 923177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 923177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp923179 : Nat.Prime 923179 := by norm_num
theorem hc1923179 : (K28Cubic.c1 : ZMod 923179) ≠ 0 := by decide
theorem hpExp923179 : ¬ 923179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 923179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp923201 : Nat.Prime 923201 := by norm_num
theorem hc1923201 : (K28Cubic.c1 : ZMod 923201) ≠ 0 := by decide
theorem hpExp923201 : ¬ 923201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 923201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp923203 : Nat.Prime 923203 := by norm_num
theorem hc1923203 : (K28Cubic.c1 : ZMod 923203) ≠ 0 := by decide
theorem hpExp923203 : ¬ 923203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 923203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp923233 : Nat.Prime 923233 := by norm_num
theorem hc1923233 : (K28Cubic.c1 : ZMod 923233) ≠ 0 := by decide
theorem hpExp923233 : ¬ 923233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 923233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp923239 : Nat.Prime 923239 := by norm_num
theorem hc1923239 : (K28Cubic.c1 : ZMod 923239) ≠ 0 := by decide
theorem hpExp923239 : ¬ 923239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 923239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp923249 : Nat.Prime 923249 := by norm_num
theorem hc1923249 : (K28Cubic.c1 : ZMod 923249) ≠ 0 := by decide
theorem hpExp923249 : ¬ 923249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 923249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp923311 : Nat.Prime 923311 := by norm_num
theorem hc1923311 : (K28Cubic.c1 : ZMod 923311) ≠ 0 := by decide
theorem hpExp923311 : ¬ 923311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 923311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp923347 : Nat.Prime 923347 := by norm_num
theorem hc1923347 : (K28Cubic.c1 : ZMod 923347) ≠ 0 := by decide
theorem hpExp923347 : ¬ 923347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 923347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp923369 : Nat.Prime 923369 := by norm_num
theorem hc1923369 : (K28Cubic.c1 : ZMod 923369) ≠ 0 := by decide
theorem hpExp923369 : ¬ 923369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 923369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp923387 : Nat.Prime 923387 := by norm_num
theorem hc1923387 : (K28Cubic.c1 : ZMod 923387) ≠ 0 := by decide
theorem hpExp923387 : ¬ 923387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 923387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp923411 : Nat.Prime 923411 := by norm_num
theorem hc1923411 : (K28Cubic.c1 : ZMod 923411) ≠ 0 := by decide
theorem hpExp923411 : ¬ 923411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 923411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp923437 : Nat.Prime 923437 := by norm_num
theorem hc1923437 : (K28Cubic.c1 : ZMod 923437) ≠ 0 := by decide
theorem hpExp923437 : ¬ 923437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 923437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp923441 : Nat.Prime 923441 := by norm_num
theorem hc1923441 : (K28Cubic.c1 : ZMod 923441) ≠ 0 := by decide
theorem hpExp923441 : ¬ 923441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 923441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp923453 : Nat.Prime 923453 := by norm_num
theorem hc1923453 : (K28Cubic.c1 : ZMod 923453) ≠ 0 := by decide
theorem hpExp923453 : ¬ 923453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 923453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp923471 : Nat.Prime 923471 := by norm_num
theorem hc1923471 : (K28Cubic.c1 : ZMod 923471) ≠ 0 := by decide
theorem hpExp923471 : ¬ 923471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 923471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp923501 : Nat.Prime 923501 := by norm_num
theorem hc1923501 : (K28Cubic.c1 : ZMod 923501) ≠ 0 := by decide
theorem hpExp923501 : ¬ 923501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 923501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp923509 : Nat.Prime 923509 := by norm_num
theorem hc1923509 : (K28Cubic.c1 : ZMod 923509) ≠ 0 := by decide
theorem hpExp923509 : ¬ 923509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 923509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp923513 : Nat.Prime 923513 := by norm_num
theorem hc1923513 : (K28Cubic.c1 : ZMod 923513) ≠ 0 := by decide
theorem hpExp923513 : ¬ 923513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 923513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp923551 : Nat.Prime 923551 := by norm_num
theorem hc1923551 : (K28Cubic.c1 : ZMod 923551) ≠ 0 := by decide
theorem hpExp923551 : ¬ 923551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 923551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp923561 : Nat.Prime 923561 := by norm_num
theorem hc1923561 : (K28Cubic.c1 : ZMod 923561) ≠ 0 := by decide
theorem hpExp923561 : ¬ 923561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 923561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp923567 : Nat.Prime 923567 := by norm_num
theorem hc1923567 : (K28Cubic.c1 : ZMod 923567) ≠ 0 := by decide
theorem hpExp923567 : ¬ 923567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 923567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp923579 : Nat.Prime 923579 := by norm_num
theorem hc1923579 : (K28Cubic.c1 : ZMod 923579) ≠ 0 := by decide
theorem hpExp923579 : ¬ 923579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 923579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp923591 : Nat.Prime 923591 := by norm_num
theorem hc1923591 : (K28Cubic.c1 : ZMod 923591) ≠ 0 := by decide
theorem hpExp923591 : ¬ 923591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 923591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp923599 : Nat.Prime 923599 := by norm_num
theorem hc1923599 : (K28Cubic.c1 : ZMod 923599) ≠ 0 := by decide
theorem hpExp923599 : ¬ 923599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 923599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp923617 : Nat.Prime 923617 := by norm_num
theorem hc1923617 : (K28Cubic.c1 : ZMod 923617) ≠ 0 := by decide
theorem hpExp923617 : ¬ 923617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 923617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp923641 : Nat.Prime 923641 := by norm_num
theorem hc1923641 : (K28Cubic.c1 : ZMod 923641) ≠ 0 := by decide
theorem hpExp923641 : ¬ 923641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 923641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp923653 : Nat.Prime 923653 := by norm_num
theorem hc1923653 : (K28Cubic.c1 : ZMod 923653) ≠ 0 := by decide
theorem hpExp923653 : ¬ 923653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 923653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp923701 : Nat.Prime 923701 := by norm_num
theorem hc1923701 : (K28Cubic.c1 : ZMod 923701) ≠ 0 := by decide
theorem hpExp923701 : ¬ 923701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 923701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp923711 : Nat.Prime 923711 := by norm_num
theorem hc1923711 : (K28Cubic.c1 : ZMod 923711) ≠ 0 := by decide
theorem hpExp923711 : ¬ 923711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 923711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp923719 : Nat.Prime 923719 := by norm_num
theorem hc1923719 : (K28Cubic.c1 : ZMod 923719) ≠ 0 := by decide
theorem hpExp923719 : ¬ 923719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 923719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp923743 : Nat.Prime 923743 := by norm_num
theorem hc1923743 : (K28Cubic.c1 : ZMod 923743) ≠ 0 := by decide
theorem hpExp923743 : ¬ 923743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 923743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp923773 : Nat.Prime 923773 := by norm_num
theorem hc1923773 : (K28Cubic.c1 : ZMod 923773) ≠ 0 := by decide
theorem hpExp923773 : ¬ 923773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 923773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp923809 : Nat.Prime 923809 := by norm_num
theorem hc1923809 : (K28Cubic.c1 : ZMod 923809) ≠ 0 := by decide
theorem hpExp923809 : ¬ 923809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 923809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp923833 : Nat.Prime 923833 := by norm_num
theorem hc1923833 : (K28Cubic.c1 : ZMod 923833) ≠ 0 := by decide
theorem hpExp923833 : ¬ 923833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 923833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp923849 : Nat.Prime 923849 := by norm_num
theorem hc1923849 : (K28Cubic.c1 : ZMod 923849) ≠ 0 := by decide
theorem hpExp923849 : ¬ 923849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 923849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp923851 : Nat.Prime 923851 := by norm_num
theorem hc1923851 : (K28Cubic.c1 : ZMod 923851) ≠ 0 := by decide
theorem hpExp923851 : ¬ 923851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 923851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp923869 : Nat.Prime 923869 := by norm_num
theorem hc1923869 : (K28Cubic.c1 : ZMod 923869) ≠ 0 := by decide
theorem hpExp923869 : ¬ 923869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 923869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp923903 : Nat.Prime 923903 := by norm_num
theorem hc1923903 : (K28Cubic.c1 : ZMod 923903) ≠ 0 := by decide
theorem hpExp923903 : ¬ 923903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 923903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp923929 : Nat.Prime 923929 := by norm_num
theorem hc1923929 : (K28Cubic.c1 : ZMod 923929) ≠ 0 := by decide
theorem hpExp923929 : ¬ 923929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 923929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp923939 : Nat.Prime 923939 := by norm_num
theorem hc1923939 : (K28Cubic.c1 : ZMod 923939) ≠ 0 := by decide
theorem hpExp923939 : ¬ 923939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 923939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp923947 : Nat.Prime 923947 := by norm_num
theorem hc1923947 : (K28Cubic.c1 : ZMod 923947) ≠ 0 := by decide
theorem hpExp923947 : ¬ 923947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 923947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp923953 : Nat.Prime 923953 := by norm_num
theorem hc1923953 : (K28Cubic.c1 : ZMod 923953) ≠ 0 := by decide
theorem hpExp923953 : ¬ 923953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 923953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp923959 : Nat.Prime 923959 := by norm_num
theorem hc1923959 : (K28Cubic.c1 : ZMod 923959) ≠ 0 := by decide
theorem hpExp923959 : ¬ 923959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 923959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp923971 : Nat.Prime 923971 := by norm_num
theorem hc1923971 : (K28Cubic.c1 : ZMod 923971) ≠ 0 := by decide
theorem hpExp923971 : ¬ 923971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 923971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp923983 : Nat.Prime 923983 := by norm_num
theorem hc1923983 : (K28Cubic.c1 : ZMod 923983) ≠ 0 := by decide
theorem hpExp923983 : ¬ 923983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 923983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp924023 : Nat.Prime 924023 := by norm_num
theorem hc1924023 : (K28Cubic.c1 : ZMod 924023) ≠ 0 := by decide
theorem hpExp924023 : ¬ 924023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 924023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp924059 : Nat.Prime 924059 := by norm_num
theorem hc1924059 : (K28Cubic.c1 : ZMod 924059) ≠ 0 := by decide
theorem hpExp924059 : ¬ 924059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 924059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp924073 : Nat.Prime 924073 := by norm_num
theorem hc1924073 : (K28Cubic.c1 : ZMod 924073) ≠ 0 := by decide
theorem hpExp924073 : ¬ 924073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 924073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp924083 : Nat.Prime 924083 := by norm_num
theorem hc1924083 : (K28Cubic.c1 : ZMod 924083) ≠ 0 := by decide
theorem hpExp924083 : ¬ 924083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 924083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp924097 : Nat.Prime 924097 := by norm_num
theorem hc1924097 : (K28Cubic.c1 : ZMod 924097) ≠ 0 := by decide
theorem hpExp924097 : ¬ 924097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 924097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp924101 : Nat.Prime 924101 := by norm_num
theorem hc1924101 : (K28Cubic.c1 : ZMod 924101) ≠ 0 := by decide
theorem hpExp924101 : ¬ 924101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 924101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp924191 : Nat.Prime 924191 := by norm_num
theorem hc1924191 : (K28Cubic.c1 : ZMod 924191) ≠ 0 := by decide
theorem hpExp924191 : ¬ 924191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 924191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp924197 : Nat.Prime 924197 := by norm_num
theorem hc1924197 : (K28Cubic.c1 : ZMod 924197) ≠ 0 := by decide
theorem hpExp924197 : ¬ 924197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 924197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp924241 : Nat.Prime 924241 := by norm_num
theorem hc1924241 : (K28Cubic.c1 : ZMod 924241) ≠ 0 := by decide
theorem hpExp924241 : ¬ 924241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 924241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp924269 : Nat.Prime 924269 := by norm_num
theorem hc1924269 : (K28Cubic.c1 : ZMod 924269) ≠ 0 := by decide
theorem hpExp924269 : ¬ 924269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 924269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp924281 : Nat.Prime 924281 := by norm_num
theorem hc1924281 : (K28Cubic.c1 : ZMod 924281) ≠ 0 := by decide
theorem hpExp924281 : ¬ 924281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 924281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp924283 : Nat.Prime 924283 := by norm_num
theorem hc1924283 : (K28Cubic.c1 : ZMod 924283) ≠ 0 := by decide
theorem hpExp924283 : ¬ 924283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 924283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block72704

/-- Raw-root certificates 72704 through 72959; original columns are stored explicitly. -/
def cert72704 : Fin 256 → RootCert := ![
  { original := ⟨72721, by norm_num⟩, p := 920869, hp := Block72704.hp920869, r := 89487, t := 195028, hrt := by decide, hc1 := Block72704.hc1920869, hpExp := Block72704.hpExp920869, ht := by decide },
  { original := ⟨72722, by norm_num⟩, p := 920921, hp := Block72704.hp920921, r := 413486, t := 650078, hrt := by decide, hc1 := Block72704.hc1920921, hpExp := Block72704.hpExp920921, ht := by decide },
  { original := ⟨72723, by norm_num⟩, p := 920947, hp := Block72704.hp920947, r := 140920, t := 723060, hrt := by decide, hc1 := Block72704.hc1920947, hpExp := Block72704.hpExp920947, ht := by decide },
  { original := ⟨72724, by norm_num⟩, p := 920947, hp := Block72704.hp920947, r := 252190, t := 6004, hrt := by decide, hc1 := Block72704.hc1920947, hpExp := Block72704.hpExp920947, ht := by decide },
  { original := ⟨72725, by norm_num⟩, p := 920947, hp := Block72704.hp920947, r := 387719, t := 191883, hrt := by decide, hc1 := Block72704.hc1920947, hpExp := Block72704.hpExp920947, ht := by decide },
  { original := ⟨72726, by norm_num⟩, p := 920951, hp := Block72704.hp920951, r := 168933, t := 248608, hrt := by decide, hc1 := Block72704.hc1920951, hpExp := Block72704.hpExp920951, ht := by decide },
  { original := ⟨72727, by norm_num⟩, p := 920957, hp := Block72704.hp920957, r := 641780, t := 577639, hrt := by decide, hc1 := Block72704.hc1920957, hpExp := Block72704.hpExp920957, ht := by decide },
  { original := ⟨72728, by norm_num⟩, p := 920963, hp := Block72704.hp920963, r := 911280, t := 317420, hrt := by decide, hc1 := Block72704.hc1920963, hpExp := Block72704.hpExp920963, ht := by decide },
  { original := ⟨72729, by norm_num⟩, p := 920971, hp := Block72704.hp920971, r := 88705, t := 67310, hrt := by decide, hc1 := Block72704.hc1920971, hpExp := Block72704.hpExp920971, ht := by decide },
  { original := ⟨72730, by norm_num⟩, p := 920999, hp := Block72704.hp920999, r := 492884, t := 108092, hrt := by decide, hc1 := Block72704.hc1920999, hpExp := Block72704.hpExp920999, ht := by decide },
  { original := ⟨72731, by norm_num⟩, p := 921007, hp := Block72704.hp921007, r := 243787, t := 232929, hrt := by decide, hc1 := Block72704.hc1921007, hpExp := Block72704.hpExp921007, ht := by decide },
  { original := ⟨72732, by norm_num⟩, p := 921029, hp := Block72704.hp921029, r := 321838, t := 784824, hrt := by decide, hc1 := Block72704.hc1921029, hpExp := Block72704.hpExp921029, ht := by decide },
  { original := ⟨72733, by norm_num⟩, p := 921029, hp := Block72704.hp921029, r := 583862, t := 766378, hrt := by decide, hc1 := Block72704.hc1921029, hpExp := Block72704.hpExp921029, ht := by decide },
  { original := ⟨72734, by norm_num⟩, p := 921029, hp := Block72704.hp921029, r := 829198, t := 290856, hrt := by decide, hc1 := Block72704.hc1921029, hpExp := Block72704.hpExp921029, ht := by decide },
  { original := ⟨72735, by norm_num⟩, p := 921031, hp := Block72704.hp921031, r := 718304, t := 712998, hrt := by decide, hc1 := Block72704.hc1921031, hpExp := Block72704.hpExp921031, ht := by decide },
  { original := ⟨72736, by norm_num⟩, p := 921073, hp := Block72704.hp921073, r := 281675, t := 619086, hrt := by decide, hc1 := Block72704.hc1921073, hpExp := Block72704.hpExp921073, ht := by decide },
  { original := ⟨72737, by norm_num⟩, p := 921079, hp := Block72704.hp921079, r := 699546, t := 59962, hrt := by decide, hc1 := Block72704.hc1921079, hpExp := Block72704.hpExp921079, ht := by decide },
  { original := ⟨72738, by norm_num⟩, p := 921133, hp := Block72704.hp921133, r := 430201, t := 237997, hrt := by decide, hc1 := Block72704.hc1921133, hpExp := Block72704.hpExp921133, ht := by decide },
  { original := ⟨72739, by norm_num⟩, p := 921157, hp := Block72704.hp921157, r := 653284, t := 684149, hrt := by decide, hc1 := Block72704.hc1921157, hpExp := Block72704.hpExp921157, ht := by decide },
  { original := ⟨72740, by norm_num⟩, p := 921191, hp := Block72704.hp921191, r := 906481, t := 47629, hrt := by decide, hc1 := Block72704.hc1921191, hpExp := Block72704.hpExp921191, ht := by decide },
  { original := ⟨72741, by norm_num⟩, p := 921197, hp := Block72704.hp921197, r := 221921, t := 684987, hrt := by decide, hc1 := Block72704.hc1921197, hpExp := Block72704.hpExp921197, ht := by decide },
  { original := ⟨72742, by norm_num⟩, p := 921199, hp := Block72704.hp921199, r := 542919, t := 568517, hrt := by decide, hc1 := Block72704.hc1921199, hpExp := Block72704.hpExp921199, ht := by decide },
  { original := ⟨72743, by norm_num⟩, p := 921223, hp := Block72704.hp921223, r := 559327, t := 561246, hrt := by decide, hc1 := Block72704.hc1921223, hpExp := Block72704.hpExp921223, ht := by decide },
  { original := ⟨72744, by norm_num⟩, p := 921241, hp := Block72704.hp921241, r := 299479, t := 204336, hrt := by decide, hc1 := Block72704.hc1921241, hpExp := Block72704.hpExp921241, ht := by decide },
  { original := ⟨72745, by norm_num⟩, p := 921257, hp := Block72704.hp921257, r := 318532, t := 774416, hrt := by decide, hc1 := Block72704.hc1921257, hpExp := Block72704.hpExp921257, ht := by decide },
  { original := ⟨72746, by norm_num⟩, p := 921287, hp := Block72704.hp921287, r := 760531, t := 129952, hrt := by decide, hc1 := Block72704.hc1921287, hpExp := Block72704.hpExp921287, ht := by decide },
  { original := ⟨72747, by norm_num⟩, p := 921293, hp := Block72704.hp921293, r := 430393, t := 202153, hrt := by decide, hc1 := Block72704.hc1921293, hpExp := Block72704.hpExp921293, ht := by decide },
  { original := ⟨72748, by norm_num⟩, p := 921331, hp := Block72704.hp921331, r := 245023, t := 709718, hrt := by decide, hc1 := Block72704.hc1921331, hpExp := Block72704.hpExp921331, ht := by decide },
  { original := ⟨72749, by norm_num⟩, p := 921353, hp := Block72704.hp921353, r := 805544, t := 11706, hrt := by decide, hc1 := Block72704.hc1921353, hpExp := Block72704.hpExp921353, ht := by decide },
  { original := ⟨72750, by norm_num⟩, p := 921373, hp := Block72704.hp921373, r := 1057, t := 478644, hrt := by decide, hc1 := Block72704.hc1921373, hpExp := Block72704.hpExp921373, ht := by decide },
  { original := ⟨72751, by norm_num⟩, p := 921379, hp := Block72704.hp921379, r := 141393, t := 802908, hrt := by decide, hc1 := Block72704.hc1921379, hpExp := Block72704.hpExp921379, ht := by decide },
  { original := ⟨72752, by norm_num⟩, p := 921407, hp := Block72704.hp921407, r := 79144, t := 335349, hrt := by decide, hc1 := Block72704.hc1921407, hpExp := Block72704.hpExp921407, ht := by decide },
  { original := ⟨72753, by norm_num⟩, p := 921407, hp := Block72704.hp921407, r := 439112, t := 715084, hrt := by decide, hc1 := Block72704.hc1921407, hpExp := Block72704.hpExp921407, ht := by decide },
  { original := ⟨72754, by norm_num⟩, p := 921407, hp := Block72704.hp921407, r := 717243, t := 792381, hrt := by decide, hc1 := Block72704.hc1921407, hpExp := Block72704.hpExp921407, ht := by decide },
  { original := ⟨72755, by norm_num⟩, p := 921409, hp := Block72704.hp921409, r := 525826, t := 160354, hrt := by decide, hc1 := Block72704.hc1921409, hpExp := Block72704.hpExp921409, ht := by decide },
  { original := ⟨72756, by norm_num⟩, p := 921457, hp := Block72704.hp921457, r := 265205, t := 419555, hrt := by decide, hc1 := Block72704.hc1921457, hpExp := Block72704.hpExp921457, ht := by decide },
  { original := ⟨72757, by norm_num⟩, p := 921457, hp := Block72704.hp921457, r := 575146, t := 40765, hrt := by decide, hc1 := Block72704.hc1921457, hpExp := Block72704.hpExp921457, ht := by decide },
  { original := ⟨72758, by norm_num⟩, p := 921457, hp := Block72704.hp921457, r := 818871, t := 461137, hrt := by decide, hc1 := Block72704.hc1921457, hpExp := Block72704.hpExp921457, ht := by decide },
  { original := ⟨72759, by norm_num⟩, p := 921463, hp := Block72704.hp921463, r := 612794, t := 16183, hrt := by decide, hc1 := Block72704.hc1921463, hpExp := Block72704.hpExp921463, ht := by decide },
  { original := ⟨72760, by norm_num⟩, p := 921491, hp := Block72704.hp921491, r := 296845, t := 687393, hrt := by decide, hc1 := Block72704.hc1921491, hpExp := Block72704.hpExp921491, ht := by decide },
  { original := ⟨72761, by norm_num⟩, p := 921491, hp := Block72704.hp921491, r := 347585, t := 715422, hrt := by decide, hc1 := Block72704.hc1921491, hpExp := Block72704.hpExp921491, ht := by decide },
  { original := ⟨72762, by norm_num⟩, p := 921491, hp := Block72704.hp921491, r := 671011, t := 440167, hrt := by decide, hc1 := Block72704.hc1921491, hpExp := Block72704.hpExp921491, ht := by decide },
  { original := ⟨72763, by norm_num⟩, p := 921497, hp := Block72704.hp921497, r := 621053, t := 656978, hrt := by decide, hc1 := Block72704.hc1921497, hpExp := Block72704.hpExp921497, ht := by decide },
  { original := ⟨72764, by norm_num⟩, p := 921499, hp := Block72704.hp921499, r := 319997, t := 212866, hrt := by decide, hc1 := Block72704.hc1921499, hpExp := Block72704.hpExp921499, ht := by decide },
  { original := ⟨72765, by norm_num⟩, p := 921499, hp := Block72704.hp921499, r := 553806, t := 822095, hrt := by decide, hc1 := Block72704.hc1921499, hpExp := Block72704.hpExp921499, ht := by decide },
  { original := ⟨72766, by norm_num⟩, p := 921499, hp := Block72704.hp921499, r := 554629, t := 808037, hrt := by decide, hc1 := Block72704.hc1921499, hpExp := Block72704.hpExp921499, ht := by decide },
  { original := ⟨72767, by norm_num⟩, p := 921517, hp := Block72704.hp921517, r := 602150, t := 519761, hrt := by decide, hc1 := Block72704.hc1921517, hpExp := Block72704.hpExp921517, ht := by decide },
  { original := ⟨72768, by norm_num⟩, p := 921523, hp := Block72704.hp921523, r := 319436, t := 219232, hrt := by decide, hc1 := Block72704.hc1921523, hpExp := Block72704.hpExp921523, ht := by decide },
  { original := ⟨72769, by norm_num⟩, p := 921563, hp := Block72704.hp921563, r := 795202, t := 523637, hrt := by decide, hc1 := Block72704.hc1921563, hpExp := Block72704.hpExp921563, ht := by decide },
  { original := ⟨72770, by norm_num⟩, p := 921581, hp := Block72704.hp921581, r := 848025, t := 268990, hrt := by decide, hc1 := Block72704.hc1921581, hpExp := Block72704.hpExp921581, ht := by decide },
  { original := ⟨72771, by norm_num⟩, p := 921589, hp := Block72704.hp921589, r := 36528, t := 787313, hrt := by decide, hc1 := Block72704.hc1921589, hpExp := Block72704.hpExp921589, ht := by decide },
  { original := ⟨72772, by norm_num⟩, p := 921601, hp := Block72704.hp921601, r := 440191, t := 168778, hrt := by decide, hc1 := Block72704.hc1921601, hpExp := Block72704.hpExp921601, ht := by decide },
  { original := ⟨72773, by norm_num⟩, p := 921629, hp := Block72704.hp921629, r := 71226, t := 644366, hrt := by decide, hc1 := Block72704.hc1921629, hpExp := Block72704.hpExp921629, ht := by decide },
  { original := ⟨72774, by norm_num⟩, p := 921629, hp := Block72704.hp921629, r := 498423, t := 649955, hrt := by decide, hc1 := Block72704.hc1921629, hpExp := Block72704.hpExp921629, ht := by decide },
  { original := ⟨72775, by norm_num⟩, p := 921629, hp := Block72704.hp921629, r := 751669, t := 548937, hrt := by decide, hc1 := Block72704.hc1921629, hpExp := Block72704.hpExp921629, ht := by decide },
  { original := ⟨72776, by norm_num⟩, p := 921637, hp := Block72704.hp921637, r := 257307, t := 276553, hrt := by decide, hc1 := Block72704.hc1921637, hpExp := Block72704.hpExp921637, ht := by decide },
  { original := ⟨72777, by norm_num⟩, p := 921643, hp := Block72704.hp921643, r := 303832, t := 510813, hrt := by decide, hc1 := Block72704.hc1921643, hpExp := Block72704.hpExp921643, ht := by decide },
  { original := ⟨72778, by norm_num⟩, p := 921643, hp := Block72704.hp921643, r := 558556, t := 471412, hrt := by decide, hc1 := Block72704.hc1921643, hpExp := Block72704.hpExp921643, ht := by decide },
  { original := ⟨72779, by norm_num⟩, p := 921643, hp := Block72704.hp921643, r := 748884, t := 861061, hrt := by decide, hc1 := Block72704.hc1921643, hpExp := Block72704.hpExp921643, ht := by decide },
  { original := ⟨72780, by norm_num⟩, p := 921647, hp := Block72704.hp921647, r := 265191, t := 95661, hrt := by decide, hc1 := Block72704.hc1921647, hpExp := Block72704.hpExp921647, ht := by decide },
  { original := ⟨72781, by norm_num⟩, p := 921677, hp := Block72704.hp921677, r := 543342, t := 674335, hrt := by decide, hc1 := Block72704.hc1921677, hpExp := Block72704.hpExp921677, ht := by decide },
  { original := ⟨72782, by norm_num⟩, p := 921733, hp := Block72704.hp921733, r := 578774, t := 770095, hrt := by decide, hc1 := Block72704.hc1921733, hpExp := Block72704.hpExp921733, ht := by decide },
  { original := ⟨72783, by norm_num⟩, p := 921737, hp := Block72704.hp921737, r := 478467, t := 509526, hrt := by decide, hc1 := Block72704.hc1921737, hpExp := Block72704.hpExp921737, ht := by decide },
  { original := ⟨72784, by norm_num⟩, p := 921737, hp := Block72704.hp921737, r := 540170, t := 388667, hrt := by decide, hc1 := Block72704.hc1921737, hpExp := Block72704.hpExp921737, ht := by decide },
  { original := ⟨72785, by norm_num⟩, p := 921737, hp := Block72704.hp921737, r := 814246, t := 23544, hrt := by decide, hc1 := Block72704.hc1921737, hpExp := Block72704.hpExp921737, ht := by decide },
  { original := ⟨72786, by norm_num⟩, p := 921743, hp := Block72704.hp921743, r := 449927, t := 876563, hrt := by decide, hc1 := Block72704.hc1921743, hpExp := Block72704.hpExp921743, ht := by decide },
  { original := ⟨72787, by norm_num⟩, p := 921749, hp := Block72704.hp921749, r := 234606, t := 341332, hrt := by decide, hc1 := Block72704.hc1921749, hpExp := Block72704.hpExp921749, ht := by decide },
  { original := ⟨72788, by norm_num⟩, p := 921749, hp := Block72704.hp921749, r := 676343, t := 861913, hrt := by decide, hc1 := Block72704.hc1921749, hpExp := Block72704.hpExp921749, ht := by decide },
  { original := ⟨72789, by norm_num⟩, p := 921749, hp := Block72704.hp921749, r := 685662, t := 640253, hrt := by decide, hc1 := Block72704.hc1921749, hpExp := Block72704.hpExp921749, ht := by decide },
  { original := ⟨72790, by norm_num⟩, p := 921751, hp := Block72704.hp921751, r := 146306, t := 198687, hrt := by decide, hc1 := Block72704.hc1921751, hpExp := Block72704.hpExp921751, ht := by decide },
  { original := ⟨72791, by norm_num⟩, p := 921751, hp := Block72704.hp921751, r := 203214, t := 594049, hrt := by decide, hc1 := Block72704.hc1921751, hpExp := Block72704.hpExp921751, ht := by decide },
  { original := ⟨72792, by norm_num⟩, p := 921751, hp := Block72704.hp921751, r := 920009, t := 129015, hrt := by decide, hc1 := Block72704.hc1921751, hpExp := Block72704.hpExp921751, ht := by decide },
  { original := ⟨72793, by norm_num⟩, p := 921779, hp := Block72704.hp921779, r := 616434, t := 79400, hrt := by decide, hc1 := Block72704.hc1921779, hpExp := Block72704.hpExp921779, ht := by decide },
  { original := ⟨72794, by norm_num⟩, p := 921787, hp := Block72704.hp921787, r := 51714, t := 707604, hrt := by decide, hc1 := Block72704.hc1921787, hpExp := Block72704.hpExp921787, ht := by decide },
  { original := ⟨72795, by norm_num⟩, p := 921821, hp := Block72704.hp921821, r := 555859, t := 768957, hrt := by decide, hc1 := Block72704.hc1921821, hpExp := Block72704.hpExp921821, ht := by decide },
  { original := ⟨72796, by norm_num⟩, p := 921841, hp := Block72704.hp921841, r := 388325, t := 302902, hrt := by decide, hc1 := Block72704.hc1921841, hpExp := Block72704.hpExp921841, ht := by decide },
  { original := ⟨72797, by norm_num⟩, p := 921871, hp := Block72704.hp921871, r := 815384, t := 390223, hrt := by decide, hc1 := Block72704.hc1921871, hpExp := Block72704.hpExp921871, ht := by decide },
  { original := ⟨72798, by norm_num⟩, p := 921887, hp := Block72704.hp921887, r := 904497, t := 294722, hrt := by decide, hc1 := Block72704.hc1921887, hpExp := Block72704.hpExp921887, ht := by decide },
  { original := ⟨72799, by norm_num⟩, p := 921901, hp := Block72704.hp921901, r := 54235, t := 881348, hrt := by decide, hc1 := Block72704.hc1921901, hpExp := Block72704.hpExp921901, ht := by decide },
  { original := ⟨72800, by norm_num⟩, p := 921911, hp := Block72704.hp921911, r := 552196, t := 553656, hrt := by decide, hc1 := Block72704.hc1921911, hpExp := Block72704.hpExp921911, ht := by decide },
  { original := ⟨72801, by norm_num⟩, p := 921913, hp := Block72704.hp921913, r := 313040, t := 909787, hrt := by decide, hc1 := Block72704.hc1921913, hpExp := Block72704.hpExp921913, ht := by decide },
  { original := ⟨72802, by norm_num⟩, p := 922021, hp := Block72704.hp922021, r := 313214, t := 714114, hrt := by decide, hc1 := Block72704.hc1922021, hpExp := Block72704.hpExp922021, ht := by decide },
  { original := ⟨72803, by norm_num⟩, p := 922037, hp := Block72704.hp922037, r := 27461, t := 116215, hrt := by decide, hc1 := Block72704.hc1922037, hpExp := Block72704.hpExp922037, ht := by decide },
  { original := ⟨72804, by norm_num⟩, p := 922037, hp := Block72704.hp922037, r := 311640, t := 878633, hrt := by decide, hc1 := Block72704.hc1922037, hpExp := Block72704.hpExp922037, ht := by decide },
  { original := ⟨72805, by norm_num⟩, p := 922037, hp := Block72704.hp922037, r := 553845, t := 849226, hrt := by decide, hc1 := Block72704.hc1922037, hpExp := Block72704.hpExp922037, ht := by decide },
  { original := ⟨72806, by norm_num⟩, p := 922039, hp := Block72704.hp922039, r := 610048, t := 166512, hrt := by decide, hc1 := Block72704.hc1922039, hpExp := Block72704.hpExp922039, ht := by decide },
  { original := ⟨72807, by norm_num⟩, p := 922067, hp := Block72704.hp922067, r := 861849, t := 500446, hrt := by decide, hc1 := Block72704.hc1922067, hpExp := Block72704.hpExp922067, ht := by decide },
  { original := ⟨72808, by norm_num⟩, p := 922069, hp := Block72704.hp922069, r := 588837, t := 900044, hrt := by decide, hc1 := Block72704.hc1922069, hpExp := Block72704.hpExp922069, ht := by decide },
  { original := ⟨72809, by norm_num⟩, p := 922073, hp := Block72704.hp922073, r := 347722, t := 819889, hrt := by decide, hc1 := Block72704.hc1922073, hpExp := Block72704.hpExp922073, ht := by decide },
  { original := ⟨72810, by norm_num⟩, p := 922081, hp := Block72704.hp922081, r := 824547, t := 31872, hrt := by decide, hc1 := Block72704.hc1922081, hpExp := Block72704.hpExp922081, ht := by decide },
  { original := ⟨72811, by norm_num⟩, p := 922087, hp := Block72704.hp922087, r := 443688, t := 255347, hrt := by decide, hc1 := Block72704.hc1922087, hpExp := Block72704.hpExp922087, ht := by decide },
  { original := ⟨72812, by norm_num⟩, p := 922099, hp := Block72704.hp922099, r := 102149, t := 687536, hrt := by decide, hc1 := Block72704.hc1922099, hpExp := Block72704.hpExp922099, ht := by decide },
  { original := ⟨72813, by norm_num⟩, p := 922123, hp := Block72704.hp922123, r := 163456, t := 669740, hrt := by decide, hc1 := Block72704.hc1922123, hpExp := Block72704.hpExp922123, ht := by decide },
  { original := ⟨72814, by norm_num⟩, p := 922169, hp := Block72704.hp922169, r := 607782, t := 345848, hrt := by decide, hc1 := Block72704.hc1922169, hpExp := Block72704.hpExp922169, ht := by decide },
  { original := ⟨72815, by norm_num⟩, p := 922211, hp := Block72704.hp922211, r := 193156, t := 82443, hrt := by decide, hc1 := Block72704.hc1922211, hpExp := Block72704.hpExp922211, ht := by decide },
  { original := ⟨72816, by norm_num⟩, p := 922211, hp := Block72704.hp922211, r := 596937, t := 803157, hrt := by decide, hc1 := Block72704.hc1922211, hpExp := Block72704.hpExp922211, ht := by decide },
  { original := ⟨72817, by norm_num⟩, p := 922211, hp := Block72704.hp922211, r := 824338, t := 36611, hrt := by decide, hc1 := Block72704.hc1922211, hpExp := Block72704.hpExp922211, ht := by decide },
  { original := ⟨72818, by norm_num⟩, p := 922217, hp := Block72704.hp922217, r := 234217, t := 258631, hrt := by decide, hc1 := Block72704.hc1922217, hpExp := Block72704.hpExp922217, ht := by decide },
  { original := ⟨72819, by norm_num⟩, p := 922223, hp := Block72704.hp922223, r := 565041, t := 732179, hrt := by decide, hc1 := Block72704.hc1922223, hpExp := Block72704.hpExp922223, ht := by decide },
  { original := ⟨72820, by norm_num⟩, p := 922237, hp := Block72704.hp922237, r := 205180, t := 72009, hrt := by decide, hc1 := Block72704.hc1922237, hpExp := Block72704.hpExp922237, ht := by decide },
  { original := ⟨72821, by norm_num⟩, p := 922237, hp := Block72704.hp922237, r := 590953, t := 107118, hrt := by decide, hc1 := Block72704.hc1922237, hpExp := Block72704.hpExp922237, ht := by decide },
  { original := ⟨72822, by norm_num⟩, p := 922237, hp := Block72704.hp922237, r := 871318, t := 743110, hrt := by decide, hc1 := Block72704.hc1922237, hpExp := Block72704.hpExp922237, ht := by decide },
  { original := ⟨72823, by norm_num⟩, p := 922283, hp := Block72704.hp922283, r := 460201, t := 871521, hrt := by decide, hc1 := Block72704.hc1922283, hpExp := Block72704.hpExp922283, ht := by decide },
  { original := ⟨72824, by norm_num⟩, p := 922289, hp := Block72704.hp922289, r := 274219, t := 402965, hrt := by decide, hc1 := Block72704.hc1922289, hpExp := Block72704.hpExp922289, ht := by decide },
  { original := ⟨72825, by norm_num⟩, p := 922289, hp := Block72704.hp922289, r := 302207, t := 880332, hrt := by decide, hc1 := Block72704.hc1922289, hpExp := Block72704.hpExp922289, ht := by decide },
  { original := ⟨72826, by norm_num⟩, p := 922289, hp := Block72704.hp922289, r := 477597, t := 561281, hrt := by decide, hc1 := Block72704.hc1922289, hpExp := Block72704.hpExp922289, ht := by decide },
  { original := ⟨72827, by norm_num⟩, p := 922291, hp := Block72704.hp922291, r := 445274, t := 799396, hrt := by decide, hc1 := Block72704.hc1922291, hpExp := Block72704.hpExp922291, ht := by decide },
  { original := ⟨72828, by norm_num⟩, p := 922303, hp := Block72704.hp922303, r := 136458, t := 736869, hrt := by decide, hc1 := Block72704.hc1922303, hpExp := Block72704.hpExp922303, ht := by decide },
  { original := ⟨72829, by norm_num⟩, p := 922303, hp := Block72704.hp922303, r := 795168, t := 903693, hrt := by decide, hc1 := Block72704.hc1922303, hpExp := Block72704.hpExp922303, ht := by decide },
  { original := ⟨72830, by norm_num⟩, p := 922303, hp := Block72704.hp922303, r := 808745, t := 204044, hrt := by decide, hc1 := Block72704.hc1922303, hpExp := Block72704.hpExp922303, ht := by decide },
  { original := ⟨72831, by norm_num⟩, p := 922309, hp := Block72704.hp922309, r := 525655, t := 842741, hrt := by decide, hc1 := Block72704.hc1922309, hpExp := Block72704.hpExp922309, ht := by decide },
  { original := ⟨72832, by norm_num⟩, p := 922321, hp := Block72704.hp922321, r := 186946, t := 736301, hrt := by decide, hc1 := Block72704.hc1922321, hpExp := Block72704.hpExp922321, ht := by decide },
  { original := ⟨72833, by norm_num⟩, p := 922321, hp := Block72704.hp922321, r := 308645, t := 143656, hrt := by decide, hc1 := Block72704.hc1922321, hpExp := Block72704.hpExp922321, ht := by decide },
  { original := ⟨72834, by norm_num⟩, p := 922321, hp := Block72704.hp922321, r := 518544, t := 42364, hrt := by decide, hc1 := Block72704.hc1922321, hpExp := Block72704.hpExp922321, ht := by decide },
  { original := ⟨72835, by norm_num⟩, p := 922331, hp := Block72704.hp922331, r := 461814, t := 611330, hrt := by decide, hc1 := Block72704.hc1922331, hpExp := Block72704.hpExp922331, ht := by decide },
  { original := ⟨72836, by norm_num⟩, p := 922333, hp := Block72704.hp922333, r := 240029, t := 586959, hrt := by decide, hc1 := Block72704.hc1922333, hpExp := Block72704.hpExp922333, ht := by decide },
  { original := ⟨72837, by norm_num⟩, p := 922351, hp := Block72704.hp922351, r := 3941, t := 854825, hrt := by decide, hc1 := Block72704.hc1922351, hpExp := Block72704.hpExp922351, ht := by decide },
  { original := ⟨72838, by norm_num⟩, p := 922357, hp := Block72704.hp922357, r := 167385, t := 420915, hrt := by decide, hc1 := Block72704.hc1922357, hpExp := Block72704.hpExp922357, ht := by decide },
  { original := ⟨72839, by norm_num⟩, p := 922367, hp := Block72704.hp922367, r := 779603, t := 879354, hrt := by decide, hc1 := Block72704.hc1922367, hpExp := Block72704.hpExp922367, ht := by decide },
  { original := ⟨72840, by norm_num⟩, p := 922391, hp := Block72704.hp922391, r := 69726, t := 124186, hrt := by decide, hc1 := Block72704.hc1922391, hpExp := Block72704.hpExp922391, ht := by decide },
  { original := ⟨72841, by norm_num⟩, p := 922423, hp := Block72704.hp922423, r := 108504, t := 94631, hrt := by decide, hc1 := Block72704.hc1922423, hpExp := Block72704.hpExp922423, ht := by decide },
  { original := ⟨72842, by norm_num⟩, p := 922451, hp := Block72704.hp922451, r := 121724, t := 479252, hrt := by decide, hc1 := Block72704.hc1922451, hpExp := Block72704.hpExp922451, ht := by decide },
  { original := ⟨72843, by norm_num⟩, p := 922463, hp := Block72704.hp922463, r := 294707, t := 483384, hrt := by decide, hc1 := Block72704.hc1922463, hpExp := Block72704.hpExp922463, ht := by decide },
  { original := ⟨72844, by norm_num⟩, p := 922463, hp := Block72704.hp922463, r := 569110, t := 663596, hrt := by decide, hc1 := Block72704.hc1922463, hpExp := Block72704.hpExp922463, ht := by decide },
  { original := ⟨72845, by norm_num⟩, p := 922463, hp := Block72704.hp922463, r := 588889, t := 697946, hrt := by decide, hc1 := Block72704.hc1922463, hpExp := Block72704.hpExp922463, ht := by decide },
  { original := ⟨72846, by norm_num⟩, p := 922487, hp := Block72704.hp922487, r := 368993, t := 546535, hrt := by decide, hc1 := Block72704.hc1922487, hpExp := Block72704.hpExp922487, ht := by decide },
  { original := ⟨72847, by norm_num⟩, p := 922489, hp := Block72704.hp922489, r := 462510, t := 5598, hrt := by decide, hc1 := Block72704.hc1922489, hpExp := Block72704.hpExp922489, ht := by decide },
  { original := ⟨72848, by norm_num⟩, p := 922499, hp := Block72704.hp922499, r := 114768, t := 520730, hrt := by decide, hc1 := Block72704.hc1922499, hpExp := Block72704.hpExp922499, ht := by decide },
  { original := ⟨72849, by norm_num⟩, p := 922499, hp := Block72704.hp922499, r := 378900, t := 787043, hrt := by decide, hc1 := Block72704.hc1922499, hpExp := Block72704.hpExp922499, ht := by decide },
  { original := ⟨72850, by norm_num⟩, p := 922499, hp := Block72704.hp922499, r := 899380, t := 537225, hrt := by decide, hc1 := Block72704.hc1922499, hpExp := Block72704.hpExp922499, ht := by decide },
  { original := ⟨72851, by norm_num⟩, p := 922513, hp := Block72704.hp922513, r := 530282, t := 829770, hrt := by decide, hc1 := Block72704.hc1922513, hpExp := Block72704.hpExp922513, ht := by decide },
  { original := ⟨72852, by norm_num⟩, p := 922513, hp := Block72704.hp922513, r := 721056, t := 321985, hrt := by decide, hc1 := Block72704.hc1922513, hpExp := Block72704.hpExp922513, ht := by decide },
  { original := ⟨72853, by norm_num⟩, p := 922513, hp := Block72704.hp922513, r := 792239, t := 693271, hrt := by decide, hc1 := Block72704.hc1922513, hpExp := Block72704.hpExp922513, ht := by decide },
  { original := ⟨72854, by norm_num⟩, p := 922531, hp := Block72704.hp922531, r := 51453, t := 317996, hrt := by decide, hc1 := Block72704.hc1922531, hpExp := Block72704.hpExp922531, ht := by decide },
  { original := ⟨72855, by norm_num⟩, p := 922549, hp := Block72704.hp922549, r := 702944, t := 671839, hrt := by decide, hc1 := Block72704.hc1922549, hpExp := Block72704.hpExp922549, ht := by decide },
  { original := ⟨72856, by norm_num⟩, p := 922561, hp := Block72704.hp922561, r := 250984, t := 78422, hrt := by decide, hc1 := Block72704.hc1922561, hpExp := Block72704.hpExp922561, ht := by decide },
  { original := ⟨72857, by norm_num⟩, p := 922561, hp := Block72704.hp922561, r := 303487, t := 289768, hrt := by decide, hc1 := Block72704.hc1922561, hpExp := Block72704.hpExp922561, ht := by decide },
  { original := ⟨72858, by norm_num⟩, p := 922561, hp := Block72704.hp922561, r := 678296, t := 554371, hrt := by decide, hc1 := Block72704.hc1922561, hpExp := Block72704.hpExp922561, ht := by decide },
  { original := ⟨72859, by norm_num⟩, p := 922601, hp := Block72704.hp922601, r := 475436, t := 191798, hrt := by decide, hc1 := Block72704.hc1922601, hpExp := Block72704.hpExp922601, ht := by decide },
  { original := ⟨72860, by norm_num⟩, p := 922613, hp := Block72704.hp922613, r := 798231, t := 311418, hrt := by decide, hc1 := Block72704.hc1922613, hpExp := Block72704.hpExp922613, ht := by decide },
  { original := ⟨72861, by norm_num⟩, p := 922619, hp := Block72704.hp922619, r := 324605, t := 614915, hrt := by decide, hc1 := Block72704.hc1922619, hpExp := Block72704.hpExp922619, ht := by decide },
  { original := ⟨72862, by norm_num⟩, p := 922619, hp := Block72704.hp922619, r := 581727, t := 418651, hrt := by decide, hc1 := Block72704.hc1922619, hpExp := Block72704.hpExp922619, ht := by decide },
  { original := ⟨72863, by norm_num⟩, p := 922619, hp := Block72704.hp922619, r := 718524, t := 811672, hrt := by decide, hc1 := Block72704.hc1922619, hpExp := Block72704.hpExp922619, ht := by decide },
  { original := ⟨72864, by norm_num⟩, p := 922627, hp := Block72704.hp922627, r := 28244, t := 196945, hrt := by decide, hc1 := Block72704.hc1922627, hpExp := Block72704.hpExp922627, ht := by decide },
  { original := ⟨72865, by norm_num⟩, p := 922631, hp := Block72704.hp922631, r := 172642, t := 299233, hrt := by decide, hc1 := Block72704.hc1922631, hpExp := Block72704.hpExp922631, ht := by decide },
  { original := ⟨72866, by norm_num⟩, p := 922637, hp := Block72704.hp922637, r := 270921, t := 659847, hrt := by decide, hc1 := Block72704.hc1922637, hpExp := Block72704.hpExp922637, ht := by decide },
  { original := ⟨72867, by norm_num⟩, p := 922639, hp := Block72704.hp922639, r := 513156, t := 330032, hrt := by decide, hc1 := Block72704.hc1922639, hpExp := Block72704.hpExp922639, ht := by decide },
  { original := ⟨72868, by norm_num⟩, p := 922643, hp := Block72704.hp922643, r := 179350, t := 294750, hrt := by decide, hc1 := Block72704.hc1922643, hpExp := Block72704.hpExp922643, ht := by decide },
  { original := ⟨72869, by norm_num⟩, p := 922667, hp := Block72704.hp922667, r := 451009, t := 308482, hrt := by decide, hc1 := Block72704.hc1922667, hpExp := Block72704.hpExp922667, ht := by decide },
  { original := ⟨72870, by norm_num⟩, p := 922679, hp := Block72704.hp922679, r := 59268, t := 918348, hrt := by decide, hc1 := Block72704.hc1922679, hpExp := Block72704.hpExp922679, ht := by decide },
  { original := ⟨72871, by norm_num⟩, p := 922681, hp := Block72704.hp922681, r := 88657, t := 46712, hrt := by decide, hc1 := Block72704.hc1922681, hpExp := Block72704.hpExp922681, ht := by decide },
  { original := ⟨72872, by norm_num⟩, p := 922681, hp := Block72704.hp922681, r := 105506, t := 307103, hrt := by decide, hc1 := Block72704.hc1922681, hpExp := Block72704.hpExp922681, ht := by decide },
  { original := ⟨72873, by norm_num⟩, p := 922681, hp := Block72704.hp922681, r := 244317, t := 568866, hrt := by decide, hc1 := Block72704.hc1922681, hpExp := Block72704.hpExp922681, ht := by decide },
  { original := ⟨72874, by norm_num⟩, p := 922699, hp := Block72704.hp922699, r := 169255, t := 359671, hrt := by decide, hc1 := Block72704.hc1922699, hpExp := Block72704.hpExp922699, ht := by decide },
  { original := ⟨72875, by norm_num⟩, p := 922717, hp := Block72704.hp922717, r := 729196, t := 351224, hrt := by decide, hc1 := Block72704.hc1922717, hpExp := Block72704.hpExp922717, ht := by decide },
  { original := ⟨72876, by norm_num⟩, p := 922729, hp := Block72704.hp922729, r := 491052, t := 333340, hrt := by decide, hc1 := Block72704.hc1922729, hpExp := Block72704.hpExp922729, ht := by decide },
  { original := ⟨72877, by norm_num⟩, p := 922741, hp := Block72704.hp922741, r := 271436, t := 245837, hrt := by decide, hc1 := Block72704.hc1922741, hpExp := Block72704.hpExp922741, ht := by decide },
  { original := ⟨72878, by norm_num⟩, p := 922741, hp := Block72704.hp922741, r := 739848, t := 468151, hrt := by decide, hc1 := Block72704.hc1922741, hpExp := Block72704.hpExp922741, ht := by decide },
  { original := ⟨72879, by norm_num⟩, p := 922741, hp := Block72704.hp922741, r := 867710, t := 208753, hrt := by decide, hc1 := Block72704.hc1922741, hpExp := Block72704.hpExp922741, ht := by decide },
  { original := ⟨72880, by norm_num⟩, p := 922781, hp := Block72704.hp922781, r := 298300, t := 724479, hrt := by decide, hc1 := Block72704.hc1922781, hpExp := Block72704.hpExp922781, ht := by decide },
  { original := ⟨72881, by norm_num⟩, p := 922781, hp := Block72704.hp922781, r := 456179, t := 611123, hrt := by decide, hc1 := Block72704.hc1922781, hpExp := Block72704.hpExp922781, ht := by decide },
  { original := ⟨72882, by norm_num⟩, p := 922781, hp := Block72704.hp922781, r := 677757, t := 509960, hrt := by decide, hc1 := Block72704.hc1922781, hpExp := Block72704.hpExp922781, ht := by decide },
  { original := ⟨72883, by norm_num⟩, p := 922807, hp := Block72704.hp922807, r := 39313, t := 108718, hrt := by decide, hc1 := Block72704.hc1922807, hpExp := Block72704.hpExp922807, ht := by decide },
  { original := ⟨72884, by norm_num⟩, p := 922813, hp := Block72704.hp922813, r := 888243, t := 797073, hrt := by decide, hc1 := Block72704.hc1922813, hpExp := Block72704.hpExp922813, ht := by decide },
  { original := ⟨72885, by norm_num⟩, p := 922993, hp := Block72704.hp922993, r := 295481, t := 842002, hrt := by decide, hc1 := Block72704.hc1922993, hpExp := Block72704.hpExp922993, ht := by decide },
  { original := ⟨72886, by norm_num⟩, p := 923023, hp := Block72704.hp923023, r := 895863, t := 685305, hrt := by decide, hc1 := Block72704.hc1923023, hpExp := Block72704.hpExp923023, ht := by decide },
  { original := ⟨72887, by norm_num⟩, p := 923053, hp := Block72704.hp923053, r := 454565, t := 337330, hrt := by decide, hc1 := Block72704.hc1923053, hpExp := Block72704.hpExp923053, ht := by decide },
  { original := ⟨72888, by norm_num⟩, p := 923107, hp := Block72704.hp923107, r := 856796, t := 310661, hrt := by decide, hc1 := Block72704.hc1923107, hpExp := Block72704.hpExp923107, ht := by decide },
  { original := ⟨72889, by norm_num⟩, p := 923123, hp := Block72704.hp923123, r := 714290, t := 309159, hrt := by decide, hc1 := Block72704.hc1923123, hpExp := Block72704.hpExp923123, ht := by decide },
  { original := ⟨72890, by norm_num⟩, p := 923129, hp := Block72704.hp923129, r := 384166, t := 230476, hrt := by decide, hc1 := Block72704.hc1923129, hpExp := Block72704.hpExp923129, ht := by decide },
  { original := ⟨72891, by norm_num⟩, p := 923141, hp := Block72704.hp923141, r := 502395, t := 852019, hrt := by decide, hc1 := Block72704.hc1923141, hpExp := Block72704.hpExp923141, ht := by decide },
  { original := ⟨72892, by norm_num⟩, p := 923147, hp := Block72704.hp923147, r := 191398, t := 487174, hrt := by decide, hc1 := Block72704.hc1923147, hpExp := Block72704.hpExp923147, ht := by decide },
  { original := ⟨72893, by norm_num⟩, p := 923177, hp := Block72704.hp923177, r := 781256, t := 482621, hrt := by decide, hc1 := Block72704.hc1923177, hpExp := Block72704.hpExp923177, ht := by decide },
  { original := ⟨72894, by norm_num⟩, p := 923179, hp := Block72704.hp923179, r := 322403, t := 688165, hrt := by decide, hc1 := Block72704.hc1923179, hpExp := Block72704.hpExp923179, ht := by decide },
  { original := ⟨72895, by norm_num⟩, p := 923201, hp := Block72704.hp923201, r := 888214, t := 614192, hrt := by decide, hc1 := Block72704.hc1923201, hpExp := Block72704.hpExp923201, ht := by decide },
  { original := ⟨72896, by norm_num⟩, p := 923203, hp := Block72704.hp923203, r := 201181, t := 206021, hrt := by decide, hc1 := Block72704.hc1923203, hpExp := Block72704.hpExp923203, ht := by decide },
  { original := ⟨72897, by norm_num⟩, p := 923233, hp := Block72704.hp923233, r := 498661, t := 412334, hrt := by decide, hc1 := Block72704.hc1923233, hpExp := Block72704.hpExp923233, ht := by decide },
  { original := ⟨72898, by norm_num⟩, p := 923239, hp := Block72704.hp923239, r := 79686, t := 683769, hrt := by decide, hc1 := Block72704.hc1923239, hpExp := Block72704.hpExp923239, ht := by decide },
  { original := ⟨72899, by norm_num⟩, p := 923249, hp := Block72704.hp923249, r := 439994, t := 628841, hrt := by decide, hc1 := Block72704.hc1923249, hpExp := Block72704.hpExp923249, ht := by decide },
  { original := ⟨72900, by norm_num⟩, p := 923249, hp := Block72704.hp923249, r := 580564, t := 330840, hrt := by decide, hc1 := Block72704.hc1923249, hpExp := Block72704.hpExp923249, ht := by decide },
  { original := ⟨72901, by norm_num⟩, p := 923249, hp := Block72704.hp923249, r := 881794, t := 886817, hrt := by decide, hc1 := Block72704.hc1923249, hpExp := Block72704.hpExp923249, ht := by decide },
  { original := ⟨72902, by norm_num⟩, p := 923311, hp := Block72704.hp923311, r := 378105, t := 745172, hrt := by decide, hc1 := Block72704.hc1923311, hpExp := Block72704.hpExp923311, ht := by decide },
  { original := ⟨72903, by norm_num⟩, p := 923311, hp := Block72704.hp923311, r := 562867, t := 291900, hrt := by decide, hc1 := Block72704.hc1923311, hpExp := Block72704.hpExp923311, ht := by decide },
  { original := ⟨72904, by norm_num⟩, p := 923311, hp := Block72704.hp923311, r := 785278, t := 809550, hrt := by decide, hc1 := Block72704.hc1923311, hpExp := Block72704.hpExp923311, ht := by decide },
  { original := ⟨72905, by norm_num⟩, p := 923347, hp := Block72704.hp923347, r := 218676, t := 479533, hrt := by decide, hc1 := Block72704.hc1923347, hpExp := Block72704.hpExp923347, ht := by decide },
  { original := ⟨72906, by norm_num⟩, p := 923369, hp := Block72704.hp923369, r := 497177, t := 27849, hrt := by decide, hc1 := Block72704.hc1923369, hpExp := Block72704.hpExp923369, ht := by decide },
  { original := ⟨72907, by norm_num⟩, p := 923387, hp := Block72704.hp923387, r := 904872, t := 431665, hrt := by decide, hc1 := Block72704.hc1923387, hpExp := Block72704.hpExp923387, ht := by decide },
  { original := ⟨72908, by norm_num⟩, p := 923411, hp := Block72704.hp923411, r := 474058, t := 195358, hrt := by decide, hc1 := Block72704.hc1923411, hpExp := Block72704.hpExp923411, ht := by decide },
  { original := ⟨72909, by norm_num⟩, p := 923437, hp := Block72704.hp923437, r := 483384, t := 231062, hrt := by decide, hc1 := Block72704.hc1923437, hpExp := Block72704.hpExp923437, ht := by decide },
  { original := ⟨72910, by norm_num⟩, p := 923441, hp := Block72704.hp923441, r := 211962, t := 449685, hrt := by decide, hc1 := Block72704.hc1923441, hpExp := Block72704.hpExp923441, ht := by decide },
  { original := ⟨72911, by norm_num⟩, p := 923441, hp := Block72704.hp923441, r := 392410, t := 811023, hrt := by decide, hc1 := Block72704.hc1923441, hpExp := Block72704.hpExp923441, ht := by decide },
  { original := ⟨72912, by norm_num⟩, p := 923441, hp := Block72704.hp923441, r := 667539, t := 586174, hrt := by decide, hc1 := Block72704.hc1923441, hpExp := Block72704.hpExp923441, ht := by decide },
  { original := ⟨72913, by norm_num⟩, p := 923453, hp := Block72704.hp923453, r := 645207, t := 786082, hrt := by decide, hc1 := Block72704.hc1923453, hpExp := Block72704.hpExp923453, ht := by decide },
  { original := ⟨72914, by norm_num⟩, p := 923471, hp := Block72704.hp923471, r := 17597, t := 325272, hrt := by decide, hc1 := Block72704.hc1923471, hpExp := Block72704.hpExp923471, ht := by decide },
  { original := ⟨72915, by norm_num⟩, p := 923471, hp := Block72704.hp923471, r := 652742, t := 549614, hrt := by decide, hc1 := Block72704.hc1923471, hpExp := Block72704.hpExp923471, ht := by decide },
  { original := ⟨72916, by norm_num⟩, p := 923471, hp := Block72704.hp923471, r := 744624, t := 48585, hrt := by decide, hc1 := Block72704.hc1923471, hpExp := Block72704.hpExp923471, ht := by decide },
  { original := ⟨72917, by norm_num⟩, p := 923501, hp := Block72704.hp923501, r := 829277, t := 195115, hrt := by decide, hc1 := Block72704.hc1923501, hpExp := Block72704.hpExp923501, ht := by decide },
  { original := ⟨72918, by norm_num⟩, p := 923509, hp := Block72704.hp923509, r := 208113, t := 17189, hrt := by decide, hc1 := Block72704.hc1923509, hpExp := Block72704.hpExp923509, ht := by decide },
  { original := ⟨72919, by norm_num⟩, p := 923513, hp := Block72704.hp923513, r := 759772, t := 560017, hrt := by decide, hc1 := Block72704.hc1923513, hpExp := Block72704.hpExp923513, ht := by decide },
  { original := ⟨72920, by norm_num⟩, p := 923551, hp := Block72704.hp923551, r := 62119, t := 150230, hrt := by decide, hc1 := Block72704.hc1923551, hpExp := Block72704.hpExp923551, ht := by decide },
  { original := ⟨72921, by norm_num⟩, p := 923561, hp := Block72704.hp923561, r := 706881, t := 809834, hrt := by decide, hc1 := Block72704.hc1923561, hpExp := Block72704.hpExp923561, ht := by decide },
  { original := ⟨72922, by norm_num⟩, p := 923567, hp := Block72704.hp923567, r := 607807, t := 858197, hrt := by decide, hc1 := Block72704.hc1923567, hpExp := Block72704.hpExp923567, ht := by decide },
  { original := ⟨72923, by norm_num⟩, p := 923579, hp := Block72704.hp923579, r := 295891, t := 166021, hrt := by decide, hc1 := Block72704.hc1923579, hpExp := Block72704.hpExp923579, ht := by decide },
  { original := ⟨72924, by norm_num⟩, p := 923591, hp := Block72704.hp923591, r := 637411, t := 325821, hrt := by decide, hc1 := Block72704.hc1923591, hpExp := Block72704.hpExp923591, ht := by decide },
  { original := ⟨72925, by norm_num⟩, p := 923599, hp := Block72704.hp923599, r := 323587, t := 191563, hrt := by decide, hc1 := Block72704.hc1923599, hpExp := Block72704.hpExp923599, ht := by decide },
  { original := ⟨72926, by norm_num⟩, p := 923617, hp := Block72704.hp923617, r := 886458, t := 337407, hrt := by decide, hc1 := Block72704.hc1923617, hpExp := Block72704.hpExp923617, ht := by decide },
  { original := ⟨72927, by norm_num⟩, p := 923641, hp := Block72704.hp923641, r := 34502, t := 154586, hrt := by decide, hc1 := Block72704.hc1923641, hpExp := Block72704.hpExp923641, ht := by decide },
  { original := ⟨72928, by norm_num⟩, p := 923641, hp := Block72704.hp923641, r := 406296, t := 223748, hrt := by decide, hc1 := Block72704.hc1923641, hpExp := Block72704.hpExp923641, ht := by decide },
  { original := ⟨72929, by norm_num⟩, p := 923641, hp := Block72704.hp923641, r := 675146, t := 545307, hrt := by decide, hc1 := Block72704.hc1923641, hpExp := Block72704.hpExp923641, ht := by decide },
  { original := ⟨72930, by norm_num⟩, p := 923653, hp := Block72704.hp923653, r := 805850, t := 435162, hrt := by decide, hc1 := Block72704.hc1923653, hpExp := Block72704.hpExp923653, ht := by decide },
  { original := ⟨72931, by norm_num⟩, p := 923701, hp := Block72704.hp923701, r := 910725, t := 798213, hrt := by decide, hc1 := Block72704.hc1923701, hpExp := Block72704.hpExp923701, ht := by decide },
  { original := ⟨72932, by norm_num⟩, p := 923711, hp := Block72704.hp923711, r := 392711, t := 259483, hrt := by decide, hc1 := Block72704.hc1923711, hpExp := Block72704.hpExp923711, ht := by decide },
  { original := ⟨72933, by norm_num⟩, p := 923719, hp := Block72704.hp923719, r := 372767, t := 275548, hrt := by decide, hc1 := Block72704.hc1923719, hpExp := Block72704.hpExp923719, ht := by decide },
  { original := ⟨72934, by norm_num⟩, p := 923743, hp := Block72704.hp923743, r := 391869, t := 80110, hrt := by decide, hc1 := Block72704.hc1923743, hpExp := Block72704.hpExp923743, ht := by decide },
  { original := ⟨72935, by norm_num⟩, p := 923773, hp := Block72704.hp923773, r := 647483, t := 760481, hrt := by decide, hc1 := Block72704.hc1923773, hpExp := Block72704.hpExp923773, ht := by decide },
  { original := ⟨72936, by norm_num⟩, p := 923809, hp := Block72704.hp923809, r := 902188, t := 701691, hrt := by decide, hc1 := Block72704.hc1923809, hpExp := Block72704.hpExp923809, ht := by decide },
  { original := ⟨72937, by norm_num⟩, p := 923833, hp := Block72704.hp923833, r := 272603, t := 511946, hrt := by decide, hc1 := Block72704.hc1923833, hpExp := Block72704.hpExp923833, ht := by decide },
  { original := ⟨72938, by norm_num⟩, p := 923849, hp := Block72704.hp923849, r := 9644, t := 726855, hrt := by decide, hc1 := Block72704.hc1923849, hpExp := Block72704.hpExp923849, ht := by decide },
  { original := ⟨72939, by norm_num⟩, p := 923851, hp := Block72704.hp923851, r := 529916, t := 754660, hrt := by decide, hc1 := Block72704.hc1923851, hpExp := Block72704.hpExp923851, ht := by decide },
  { original := ⟨72940, by norm_num⟩, p := 923869, hp := Block72704.hp923869, r := 541753, t := 854639, hrt := by decide, hc1 := Block72704.hc1923869, hpExp := Block72704.hpExp923869, ht := by decide },
  { original := ⟨72941, by norm_num⟩, p := 923903, hp := Block72704.hp923903, r := 899430, t := 426860, hrt := by decide, hc1 := Block72704.hc1923903, hpExp := Block72704.hpExp923903, ht := by decide },
  { original := ⟨72942, by norm_num⟩, p := 923929, hp := Block72704.hp923929, r := 419017, t := 624357, hrt := by decide, hc1 := Block72704.hc1923929, hpExp := Block72704.hpExp923929, ht := by decide },
  { original := ⟨72943, by norm_num⟩, p := 923939, hp := Block72704.hp923939, r := 35370, t := 892062, hrt := by decide, hc1 := Block72704.hc1923939, hpExp := Block72704.hpExp923939, ht := by decide },
  { original := ⟨72944, by norm_num⟩, p := 923939, hp := Block72704.hp923939, r := 434743, t := 429453, hrt := by decide, hc1 := Block72704.hc1923939, hpExp := Block72704.hpExp923939, ht := by decide },
  { original := ⟨72945, by norm_num⟩, p := 923939, hp := Block72704.hp923939, r := 546156, t := 526363, hrt := by decide, hc1 := Block72704.hc1923939, hpExp := Block72704.hpExp923939, ht := by decide },
  { original := ⟨72946, by norm_num⟩, p := 923947, hp := Block72704.hp923947, r := 255984, t := 357629, hrt := by decide, hc1 := Block72704.hc1923947, hpExp := Block72704.hpExp923947, ht := by decide },
  { original := ⟨72947, by norm_num⟩, p := 923953, hp := Block72704.hp923953, r := 846737, t := 43619, hrt := by decide, hc1 := Block72704.hc1923953, hpExp := Block72704.hpExp923953, ht := by decide },
  { original := ⟨72948, by norm_num⟩, p := 923959, hp := Block72704.hp923959, r := 118020, t := 653528, hrt := by decide, hc1 := Block72704.hc1923959, hpExp := Block72704.hpExp923959, ht := by decide },
  { original := ⟨72949, by norm_num⟩, p := 923959, hp := Block72704.hp923959, r := 139269, t := 208145, hrt := by decide, hc1 := Block72704.hc1923959, hpExp := Block72704.hpExp923959, ht := by decide },
  { original := ⟨72950, by norm_num⟩, p := 923959, hp := Block72704.hp923959, r := 878401, t := 62286, hrt := by decide, hc1 := Block72704.hc1923959, hpExp := Block72704.hpExp923959, ht := by decide },
  { original := ⟨72951, by norm_num⟩, p := 923971, hp := Block72704.hp923971, r := 358024, t := 552494, hrt := by decide, hc1 := Block72704.hc1923971, hpExp := Block72704.hpExp923971, ht := by decide },
  { original := ⟨72952, by norm_num⟩, p := 923983, hp := Block72704.hp923983, r := 448327, t := 474776, hrt := by decide, hc1 := Block72704.hc1923983, hpExp := Block72704.hpExp923983, ht := by decide },
  { original := ⟨72953, by norm_num⟩, p := 924023, hp := Block72704.hp924023, r := 806398, t := 336673, hrt := by decide, hc1 := Block72704.hc1924023, hpExp := Block72704.hpExp924023, ht := by decide },
  { original := ⟨72954, by norm_num⟩, p := 924059, hp := Block72704.hp924059, r := 135812, t := 801035, hrt := by decide, hc1 := Block72704.hc1924059, hpExp := Block72704.hpExp924059, ht := by decide },
  { original := ⟨72955, by norm_num⟩, p := 924059, hp := Block72704.hp924059, r := 254269, t := 387585, hrt := by decide, hc1 := Block72704.hc1924059, hpExp := Block72704.hpExp924059, ht := by decide },
  { original := ⟨72956, by norm_num⟩, p := 924059, hp := Block72704.hp924059, r := 619561, t := 659498, hrt := by decide, hc1 := Block72704.hc1924059, hpExp := Block72704.hpExp924059, ht := by decide },
  { original := ⟨72957, by norm_num⟩, p := 924073, hp := Block72704.hp924073, r := 210806, t := 84423, hrt := by decide, hc1 := Block72704.hc1924073, hpExp := Block72704.hpExp924073, ht := by decide },
  { original := ⟨72958, by norm_num⟩, p := 924083, hp := Block72704.hp924083, r := 258558, t := 444635, hrt := by decide, hc1 := Block72704.hc1924083, hpExp := Block72704.hpExp924083, ht := by decide },
  { original := ⟨72959, by norm_num⟩, p := 924083, hp := Block72704.hp924083, r := 547881, t := 630746, hrt := by decide, hc1 := Block72704.hc1924083, hpExp := Block72704.hpExp924083, ht := by decide },
  { original := ⟨72960, by norm_num⟩, p := 924083, hp := Block72704.hp924083, r := 676010, t := 772785, hrt := by decide, hc1 := Block72704.hc1924083, hpExp := Block72704.hpExp924083, ht := by decide },
  { original := ⟨72961, by norm_num⟩, p := 924097, hp := Block72704.hp924097, r := 903283, t := 261375, hrt := by decide, hc1 := Block72704.hc1924097, hpExp := Block72704.hpExp924097, ht := by decide },
  { original := ⟨72962, by norm_num⟩, p := 924101, hp := Block72704.hp924101, r := 689098, t := 406534, hrt := by decide, hc1 := Block72704.hc1924101, hpExp := Block72704.hpExp924101, ht := by decide },
  { original := ⟨72963, by norm_num⟩, p := 924191, hp := Block72704.hp924191, r := 91992, t := 390877, hrt := by decide, hc1 := Block72704.hc1924191, hpExp := Block72704.hpExp924191, ht := by decide },
  { original := ⟨72964, by norm_num⟩, p := 924191, hp := Block72704.hp924191, r := 653526, t := 264038, hrt := by decide, hc1 := Block72704.hc1924191, hpExp := Block72704.hpExp924191, ht := by decide },
  { original := ⟨72965, by norm_num⟩, p := 924191, hp := Block72704.hp924191, r := 713838, t := 269276, hrt := by decide, hc1 := Block72704.hc1924191, hpExp := Block72704.hpExp924191, ht := by decide },
  { original := ⟨72966, by norm_num⟩, p := 924197, hp := Block72704.hp924197, r := 521370, t := 837754, hrt := by decide, hc1 := Block72704.hc1924197, hpExp := Block72704.hpExp924197, ht := by decide },
  { original := ⟨72967, by norm_num⟩, p := 924241, hp := Block72704.hp924241, r := 669911, t := 271088, hrt := by decide, hc1 := Block72704.hc1924241, hpExp := Block72704.hpExp924241, ht := by decide },
  { original := ⟨72968, by norm_num⟩, p := 924241, hp := Block72704.hp924241, r := 787858, t := 659314, hrt := by decide, hc1 := Block72704.hc1924241, hpExp := Block72704.hpExp924241, ht := by decide },
  { original := ⟨72969, by norm_num⟩, p := 924241, hp := Block72704.hp924241, r := 912497, t := 918080, hrt := by decide, hc1 := Block72704.hc1924241, hpExp := Block72704.hpExp924241, ht := by decide },
  { original := ⟨72970, by norm_num⟩, p := 924269, hp := Block72704.hp924269, r := 716685, t := 89067, hrt := by decide, hc1 := Block72704.hc1924269, hpExp := Block72704.hpExp924269, ht := by decide },
  { original := ⟨72971, by norm_num⟩, p := 924281, hp := Block72704.hp924281, r := 39213, t := 103595, hrt := by decide, hc1 := Block72704.hc1924281, hpExp := Block72704.hpExp924281, ht := by decide },
  { original := ⟨72972, by norm_num⟩, p := 924281, hp := Block72704.hp924281, r := 321429, t := 875336, hrt := by decide, hc1 := Block72704.hc1924281, hpExp := Block72704.hpExp924281, ht := by decide },
  { original := ⟨72973, by norm_num⟩, p := 924281, hp := Block72704.hp924281, r := 634705, t := 869631, hrt := by decide, hc1 := Block72704.hc1924281, hpExp := Block72704.hpExp924281, ht := by decide },
  { original := ⟨72974, by norm_num⟩, p := 924283, hp := Block72704.hp924283, r := 241859, t := 853036, hrt := by decide, hc1 := Block72704.hc1924283, hpExp := Block72704.hpExp924283, ht := by decide },
  { original := ⟨72975, by norm_num⟩, p := 924283, hp := Block72704.hp924283, r := 249290, t := 507332, hrt := by decide, hc1 := Block72704.hc1924283, hpExp := Block72704.hpExp924283, ht := by decide },
  { original := ⟨72976, by norm_num⟩, p := 924283, hp := Block72704.hp924283, r := 348588, t := 488198, hrt := by decide, hc1 := Block72704.hc1924283, hpExp := Block72704.hpExp924283, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime72704 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert72704 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert72704_original : CertSeq 72704 cert72704 := by intro i; fin_cases i <;> rfl

theorem cert72704_rawRoot (i : Fin 256) : rawEval (cert72704 i).p (cert72704 i).r = 0 := by
  exact cert_rawRoot (cert72704 i)

@[simp] theorem prime72704_absNorm (i : Fin 256) :
    (prime72704 i).asIdeal.absNorm = (cert72704 i).p := by
  simp [prime72704]

@[simp] theorem prime72704_inertiaDeg (i : Fin 256) :
    (prime72704 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime72704]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert72704_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert72704_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime72704_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime72704_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
