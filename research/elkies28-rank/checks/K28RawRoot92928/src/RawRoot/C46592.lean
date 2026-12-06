import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block46592
theorem hp568549 : Nat.Prime 568549 := by norm_num
theorem hc1568549 : (K28Cubic.c1 : ZMod 568549) ≠ 0 := by decide
theorem hpExp568549 : ¬ 568549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 568549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp568577 : Nat.Prime 568577 := by norm_num
theorem hc1568577 : (K28Cubic.c1 : ZMod 568577) ≠ 0 := by decide
theorem hpExp568577 : ¬ 568577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 568577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp568619 : Nat.Prime 568619 := by norm_num
theorem hc1568619 : (K28Cubic.c1 : ZMod 568619) ≠ 0 := by decide
theorem hpExp568619 : ¬ 568619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 568619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp568627 : Nat.Prime 568627 := by norm_num
theorem hc1568627 : (K28Cubic.c1 : ZMod 568627) ≠ 0 := by decide
theorem hpExp568627 : ¬ 568627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 568627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp568643 : Nat.Prime 568643 := by norm_num
theorem hc1568643 : (K28Cubic.c1 : ZMod 568643) ≠ 0 := by decide
theorem hpExp568643 : ¬ 568643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 568643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp568657 : Nat.Prime 568657 := by norm_num
theorem hc1568657 : (K28Cubic.c1 : ZMod 568657) ≠ 0 := by decide
theorem hpExp568657 : ¬ 568657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 568657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp568669 : Nat.Prime 568669 := by norm_num
theorem hc1568669 : (K28Cubic.c1 : ZMod 568669) ≠ 0 := by decide
theorem hpExp568669 : ¬ 568669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 568669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp568691 : Nat.Prime 568691 := by norm_num
theorem hc1568691 : (K28Cubic.c1 : ZMod 568691) ≠ 0 := by decide
theorem hpExp568691 : ¬ 568691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 568691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp568699 : Nat.Prime 568699 := by norm_num
theorem hc1568699 : (K28Cubic.c1 : ZMod 568699) ≠ 0 := by decide
theorem hpExp568699 : ¬ 568699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 568699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp568709 : Nat.Prime 568709 := by norm_num
theorem hc1568709 : (K28Cubic.c1 : ZMod 568709) ≠ 0 := by decide
theorem hpExp568709 : ¬ 568709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 568709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp568723 : Nat.Prime 568723 := by norm_num
theorem hc1568723 : (K28Cubic.c1 : ZMod 568723) ≠ 0 := by decide
theorem hpExp568723 : ¬ 568723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 568723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp568751 : Nat.Prime 568751 := by norm_num
theorem hc1568751 : (K28Cubic.c1 : ZMod 568751) ≠ 0 := by decide
theorem hpExp568751 : ¬ 568751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 568751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp568823 : Nat.Prime 568823 := by norm_num
theorem hc1568823 : (K28Cubic.c1 : ZMod 568823) ≠ 0 := by decide
theorem hpExp568823 : ¬ 568823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 568823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp568831 : Nat.Prime 568831 := by norm_num
theorem hc1568831 : (K28Cubic.c1 : ZMod 568831) ≠ 0 := by decide
theorem hpExp568831 : ¬ 568831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 568831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp568853 : Nat.Prime 568853 := by norm_num
theorem hc1568853 : (K28Cubic.c1 : ZMod 568853) ≠ 0 := by decide
theorem hpExp568853 : ¬ 568853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 568853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp568907 : Nat.Prime 568907 := by norm_num
theorem hc1568907 : (K28Cubic.c1 : ZMod 568907) ≠ 0 := by decide
theorem hpExp568907 : ¬ 568907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 568907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp568913 : Nat.Prime 568913 := by norm_num
theorem hc1568913 : (K28Cubic.c1 : ZMod 568913) ≠ 0 := by decide
theorem hpExp568913 : ¬ 568913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 568913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp568921 : Nat.Prime 568921 := by norm_num
theorem hc1568921 : (K28Cubic.c1 : ZMod 568921) ≠ 0 := by decide
theorem hpExp568921 : ¬ 568921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 568921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp568979 : Nat.Prime 568979 := by norm_num
theorem hc1568979 : (K28Cubic.c1 : ZMod 568979) ≠ 0 := by decide
theorem hpExp568979 : ¬ 568979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 568979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp568987 : Nat.Prime 568987 := by norm_num
theorem hc1568987 : (K28Cubic.c1 : ZMod 568987) ≠ 0 := by decide
theorem hpExp568987 : ¬ 568987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 568987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp568991 : Nat.Prime 568991 := by norm_num
theorem hc1568991 : (K28Cubic.c1 : ZMod 568991) ≠ 0 := by decide
theorem hpExp568991 : ¬ 568991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 568991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp569003 : Nat.Prime 569003 := by norm_num
theorem hc1569003 : (K28Cubic.c1 : ZMod 569003) ≠ 0 := by decide
theorem hpExp569003 : ¬ 569003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 569003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp569011 : Nat.Prime 569011 := by norm_num
theorem hc1569011 : (K28Cubic.c1 : ZMod 569011) ≠ 0 := by decide
theorem hpExp569011 : ¬ 569011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 569011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp569047 : Nat.Prime 569047 := by norm_num
theorem hc1569047 : (K28Cubic.c1 : ZMod 569047) ≠ 0 := by decide
theorem hpExp569047 : ¬ 569047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 569047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp569053 : Nat.Prime 569053 := by norm_num
theorem hc1569053 : (K28Cubic.c1 : ZMod 569053) ≠ 0 := by decide
theorem hpExp569053 : ¬ 569053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 569053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp569057 : Nat.Prime 569057 := by norm_num
theorem hc1569057 : (K28Cubic.c1 : ZMod 569057) ≠ 0 := by decide
theorem hpExp569057 : ¬ 569057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 569057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp569071 : Nat.Prime 569071 := by norm_num
theorem hc1569071 : (K28Cubic.c1 : ZMod 569071) ≠ 0 := by decide
theorem hpExp569071 : ¬ 569071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 569071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp569081 : Nat.Prime 569081 := by norm_num
theorem hc1569081 : (K28Cubic.c1 : ZMod 569081) ≠ 0 := by decide
theorem hpExp569081 : ¬ 569081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 569081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp569111 : Nat.Prime 569111 := by norm_num
theorem hc1569111 : (K28Cubic.c1 : ZMod 569111) ≠ 0 := by decide
theorem hpExp569111 : ¬ 569111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 569111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp569117 : Nat.Prime 569117 := by norm_num
theorem hc1569117 : (K28Cubic.c1 : ZMod 569117) ≠ 0 := by decide
theorem hpExp569117 : ¬ 569117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 569117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp569137 : Nat.Prime 569137 := by norm_num
theorem hc1569137 : (K28Cubic.c1 : ZMod 569137) ≠ 0 := by decide
theorem hpExp569137 : ¬ 569137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 569137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp569141 : Nat.Prime 569141 := by norm_num
theorem hc1569141 : (K28Cubic.c1 : ZMod 569141) ≠ 0 := by decide
theorem hpExp569141 : ¬ 569141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 569141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp569161 : Nat.Prime 569161 := by norm_num
theorem hc1569161 : (K28Cubic.c1 : ZMod 569161) ≠ 0 := by decide
theorem hpExp569161 : ¬ 569161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 569161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp569201 : Nat.Prime 569201 := by norm_num
theorem hc1569201 : (K28Cubic.c1 : ZMod 569201) ≠ 0 := by decide
theorem hpExp569201 : ¬ 569201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 569201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp569209 : Nat.Prime 569209 := by norm_num
theorem hc1569209 : (K28Cubic.c1 : ZMod 569209) ≠ 0 := by decide
theorem hpExp569209 : ¬ 569209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 569209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp569213 : Nat.Prime 569213 := by norm_num
theorem hc1569213 : (K28Cubic.c1 : ZMod 569213) ≠ 0 := by decide
theorem hpExp569213 : ¬ 569213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 569213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp569243 : Nat.Prime 569243 := by norm_num
theorem hc1569243 : (K28Cubic.c1 : ZMod 569243) ≠ 0 := by decide
theorem hpExp569243 : ¬ 569243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 569243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp569249 : Nat.Prime 569249 := by norm_num
theorem hc1569249 : (K28Cubic.c1 : ZMod 569249) ≠ 0 := by decide
theorem hpExp569249 : ¬ 569249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 569249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp569251 : Nat.Prime 569251 := by norm_num
theorem hc1569251 : (K28Cubic.c1 : ZMod 569251) ≠ 0 := by decide
theorem hpExp569251 : ¬ 569251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 569251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp569267 : Nat.Prime 569267 := by norm_num
theorem hc1569267 : (K28Cubic.c1 : ZMod 569267) ≠ 0 := by decide
theorem hpExp569267 : ¬ 569267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 569267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp569269 : Nat.Prime 569269 := by norm_num
theorem hc1569269 : (K28Cubic.c1 : ZMod 569269) ≠ 0 := by decide
theorem hpExp569269 : ¬ 569269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 569269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp569417 : Nat.Prime 569417 := by norm_num
theorem hc1569417 : (K28Cubic.c1 : ZMod 569417) ≠ 0 := by decide
theorem hpExp569417 : ¬ 569417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 569417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp569419 : Nat.Prime 569419 := by norm_num
theorem hc1569419 : (K28Cubic.c1 : ZMod 569419) ≠ 0 := by decide
theorem hpExp569419 : ¬ 569419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 569419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp569431 : Nat.Prime 569431 := by norm_num
theorem hc1569431 : (K28Cubic.c1 : ZMod 569431) ≠ 0 := by decide
theorem hpExp569431 : ¬ 569431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 569431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp569447 : Nat.Prime 569447 := by norm_num
theorem hc1569447 : (K28Cubic.c1 : ZMod 569447) ≠ 0 := by decide
theorem hpExp569447 : ¬ 569447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 569447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp569461 : Nat.Prime 569461 := by norm_num
theorem hc1569461 : (K28Cubic.c1 : ZMod 569461) ≠ 0 := by decide
theorem hpExp569461 : ¬ 569461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 569461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp569479 : Nat.Prime 569479 := by norm_num
theorem hc1569479 : (K28Cubic.c1 : ZMod 569479) ≠ 0 := by decide
theorem hpExp569479 : ¬ 569479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 569479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp569533 : Nat.Prime 569533 := by norm_num
theorem hc1569533 : (K28Cubic.c1 : ZMod 569533) ≠ 0 := by decide
theorem hpExp569533 : ¬ 569533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 569533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp569573 : Nat.Prime 569573 := by norm_num
theorem hc1569573 : (K28Cubic.c1 : ZMod 569573) ≠ 0 := by decide
theorem hpExp569573 : ¬ 569573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 569573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp569579 : Nat.Prime 569579 := by norm_num
theorem hc1569579 : (K28Cubic.c1 : ZMod 569579) ≠ 0 := by decide
theorem hpExp569579 : ¬ 569579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 569579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp569599 : Nat.Prime 569599 := by norm_num
theorem hc1569599 : (K28Cubic.c1 : ZMod 569599) ≠ 0 := by decide
theorem hpExp569599 : ¬ 569599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 569599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp569603 : Nat.Prime 569603 := by norm_num
theorem hc1569603 : (K28Cubic.c1 : ZMod 569603) ≠ 0 := by decide
theorem hpExp569603 : ¬ 569603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 569603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp569609 : Nat.Prime 569609 := by norm_num
theorem hc1569609 : (K28Cubic.c1 : ZMod 569609) ≠ 0 := by decide
theorem hpExp569609 : ¬ 569609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 569609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp569617 : Nat.Prime 569617 := by norm_num
theorem hc1569617 : (K28Cubic.c1 : ZMod 569617) ≠ 0 := by decide
theorem hpExp569617 : ¬ 569617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 569617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp569659 : Nat.Prime 569659 := by norm_num
theorem hc1569659 : (K28Cubic.c1 : ZMod 569659) ≠ 0 := by decide
theorem hpExp569659 : ¬ 569659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 569659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp569671 : Nat.Prime 569671 := by norm_num
theorem hc1569671 : (K28Cubic.c1 : ZMod 569671) ≠ 0 := by decide
theorem hpExp569671 : ¬ 569671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 569671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp569683 : Nat.Prime 569683 := by norm_num
theorem hc1569683 : (K28Cubic.c1 : ZMod 569683) ≠ 0 := by decide
theorem hpExp569683 : ¬ 569683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 569683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp569711 : Nat.Prime 569711 := by norm_num
theorem hc1569711 : (K28Cubic.c1 : ZMod 569711) ≠ 0 := by decide
theorem hpExp569711 : ¬ 569711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 569711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp569717 : Nat.Prime 569717 := by norm_num
theorem hc1569717 : (K28Cubic.c1 : ZMod 569717) ≠ 0 := by decide
theorem hpExp569717 : ¬ 569717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 569717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp569729 : Nat.Prime 569729 := by norm_num
theorem hc1569729 : (K28Cubic.c1 : ZMod 569729) ≠ 0 := by decide
theorem hpExp569729 : ¬ 569729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 569729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp569731 : Nat.Prime 569731 := by norm_num
theorem hc1569731 : (K28Cubic.c1 : ZMod 569731) ≠ 0 := by decide
theorem hpExp569731 : ¬ 569731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 569731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp569771 : Nat.Prime 569771 := by norm_num
theorem hc1569771 : (K28Cubic.c1 : ZMod 569771) ≠ 0 := by decide
theorem hpExp569771 : ¬ 569771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 569771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp569797 : Nat.Prime 569797 := by norm_num
theorem hc1569797 : (K28Cubic.c1 : ZMod 569797) ≠ 0 := by decide
theorem hpExp569797 : ¬ 569797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 569797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp569809 : Nat.Prime 569809 := by norm_num
theorem hc1569809 : (K28Cubic.c1 : ZMod 569809) ≠ 0 := by decide
theorem hpExp569809 : ¬ 569809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 569809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp569813 : Nat.Prime 569813 := by norm_num
theorem hc1569813 : (K28Cubic.c1 : ZMod 569813) ≠ 0 := by decide
theorem hpExp569813 : ¬ 569813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 569813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp569819 : Nat.Prime 569819 := by norm_num
theorem hc1569819 : (K28Cubic.c1 : ZMod 569819) ≠ 0 := by decide
theorem hpExp569819 : ¬ 569819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 569819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp569831 : Nat.Prime 569831 := by norm_num
theorem hc1569831 : (K28Cubic.c1 : ZMod 569831) ≠ 0 := by decide
theorem hpExp569831 : ¬ 569831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 569831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp569839 : Nat.Prime 569839 := by norm_num
theorem hc1569839 : (K28Cubic.c1 : ZMod 569839) ≠ 0 := by decide
theorem hpExp569839 : ¬ 569839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 569839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp569843 : Nat.Prime 569843 := by norm_num
theorem hc1569843 : (K28Cubic.c1 : ZMod 569843) ≠ 0 := by decide
theorem hpExp569843 : ¬ 569843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 569843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp569851 : Nat.Prime 569851 := by norm_num
theorem hc1569851 : (K28Cubic.c1 : ZMod 569851) ≠ 0 := by decide
theorem hpExp569851 : ¬ 569851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 569851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp569869 : Nat.Prime 569869 := by norm_num
theorem hc1569869 : (K28Cubic.c1 : ZMod 569869) ≠ 0 := by decide
theorem hpExp569869 : ¬ 569869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 569869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp569893 : Nat.Prime 569893 := by norm_num
theorem hc1569893 : (K28Cubic.c1 : ZMod 569893) ≠ 0 := by decide
theorem hpExp569893 : ¬ 569893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 569893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp569903 : Nat.Prime 569903 := by norm_num
theorem hc1569903 : (K28Cubic.c1 : ZMod 569903) ≠ 0 := by decide
theorem hpExp569903 : ¬ 569903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 569903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp569927 : Nat.Prime 569927 := by norm_num
theorem hc1569927 : (K28Cubic.c1 : ZMod 569927) ≠ 0 := by decide
theorem hpExp569927 : ¬ 569927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 569927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp570001 : Nat.Prime 570001 := by norm_num
theorem hc1570001 : (K28Cubic.c1 : ZMod 570001) ≠ 0 := by decide
theorem hpExp570001 : ¬ 570001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 570001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp570013 : Nat.Prime 570013 := by norm_num
theorem hc1570013 : (K28Cubic.c1 : ZMod 570013) ≠ 0 := by decide
theorem hpExp570013 : ¬ 570013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 570013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp570041 : Nat.Prime 570041 := by norm_num
theorem hc1570041 : (K28Cubic.c1 : ZMod 570041) ≠ 0 := by decide
theorem hpExp570041 : ¬ 570041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 570041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp570047 : Nat.Prime 570047 := by norm_num
theorem hc1570047 : (K28Cubic.c1 : ZMod 570047) ≠ 0 := by decide
theorem hpExp570047 : ¬ 570047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 570047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp570071 : Nat.Prime 570071 := by norm_num
theorem hc1570071 : (K28Cubic.c1 : ZMod 570071) ≠ 0 := by decide
theorem hpExp570071 : ¬ 570071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 570071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp570077 : Nat.Prime 570077 := by norm_num
theorem hc1570077 : (K28Cubic.c1 : ZMod 570077) ≠ 0 := by decide
theorem hpExp570077 : ¬ 570077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 570077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp570083 : Nat.Prime 570083 := by norm_num
theorem hc1570083 : (K28Cubic.c1 : ZMod 570083) ≠ 0 := by decide
theorem hpExp570083 : ¬ 570083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 570083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp570091 : Nat.Prime 570091 := by norm_num
theorem hc1570091 : (K28Cubic.c1 : ZMod 570091) ≠ 0 := by decide
theorem hpExp570091 : ¬ 570091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 570091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp570107 : Nat.Prime 570107 := by norm_num
theorem hc1570107 : (K28Cubic.c1 : ZMod 570107) ≠ 0 := by decide
theorem hpExp570107 : ¬ 570107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 570107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp570109 : Nat.Prime 570109 := by norm_num
theorem hc1570109 : (K28Cubic.c1 : ZMod 570109) ≠ 0 := by decide
theorem hpExp570109 : ¬ 570109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 570109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp570113 : Nat.Prime 570113 := by norm_num
theorem hc1570113 : (K28Cubic.c1 : ZMod 570113) ≠ 0 := by decide
theorem hpExp570113 : ¬ 570113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 570113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp570139 : Nat.Prime 570139 := by norm_num
theorem hc1570139 : (K28Cubic.c1 : ZMod 570139) ≠ 0 := by decide
theorem hpExp570139 : ¬ 570139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 570139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp570161 : Nat.Prime 570161 := by norm_num
theorem hc1570161 : (K28Cubic.c1 : ZMod 570161) ≠ 0 := by decide
theorem hpExp570161 : ¬ 570161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 570161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp570173 : Nat.Prime 570173 := by norm_num
theorem hc1570173 : (K28Cubic.c1 : ZMod 570173) ≠ 0 := by decide
theorem hpExp570173 : ¬ 570173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 570173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp570191 : Nat.Prime 570191 := by norm_num
theorem hc1570191 : (K28Cubic.c1 : ZMod 570191) ≠ 0 := by decide
theorem hpExp570191 : ¬ 570191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 570191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp570217 : Nat.Prime 570217 := by norm_num
theorem hc1570217 : (K28Cubic.c1 : ZMod 570217) ≠ 0 := by decide
theorem hpExp570217 : ¬ 570217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 570217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp570221 : Nat.Prime 570221 := by norm_num
theorem hc1570221 : (K28Cubic.c1 : ZMod 570221) ≠ 0 := by decide
theorem hpExp570221 : ¬ 570221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 570221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp570233 : Nat.Prime 570233 := by norm_num
theorem hc1570233 : (K28Cubic.c1 : ZMod 570233) ≠ 0 := by decide
theorem hpExp570233 : ¬ 570233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 570233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp570253 : Nat.Prime 570253 := by norm_num
theorem hc1570253 : (K28Cubic.c1 : ZMod 570253) ≠ 0 := by decide
theorem hpExp570253 : ¬ 570253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 570253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp570329 : Nat.Prime 570329 := by norm_num
theorem hc1570329 : (K28Cubic.c1 : ZMod 570329) ≠ 0 := by decide
theorem hpExp570329 : ¬ 570329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 570329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp570373 : Nat.Prime 570373 := by norm_num
theorem hc1570373 : (K28Cubic.c1 : ZMod 570373) ≠ 0 := by decide
theorem hpExp570373 : ¬ 570373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 570373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp570379 : Nat.Prime 570379 := by norm_num
theorem hc1570379 : (K28Cubic.c1 : ZMod 570379) ≠ 0 := by decide
theorem hpExp570379 : ¬ 570379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 570379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp570403 : Nat.Prime 570403 := by norm_num
theorem hc1570403 : (K28Cubic.c1 : ZMod 570403) ≠ 0 := by decide
theorem hpExp570403 : ¬ 570403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 570403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp570407 : Nat.Prime 570407 := by norm_num
theorem hc1570407 : (K28Cubic.c1 : ZMod 570407) ≠ 0 := by decide
theorem hpExp570407 : ¬ 570407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 570407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp570419 : Nat.Prime 570419 := by norm_num
theorem hc1570419 : (K28Cubic.c1 : ZMod 570419) ≠ 0 := by decide
theorem hpExp570419 : ¬ 570419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 570419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp570461 : Nat.Prime 570461 := by norm_num
theorem hc1570461 : (K28Cubic.c1 : ZMod 570461) ≠ 0 := by decide
theorem hpExp570461 : ¬ 570461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 570461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp570463 : Nat.Prime 570463 := by norm_num
theorem hc1570463 : (K28Cubic.c1 : ZMod 570463) ≠ 0 := by decide
theorem hpExp570463 : ¬ 570463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 570463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp570467 : Nat.Prime 570467 := by norm_num
theorem hc1570467 : (K28Cubic.c1 : ZMod 570467) ≠ 0 := by decide
theorem hpExp570467 : ¬ 570467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 570467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp570487 : Nat.Prime 570487 := by norm_num
theorem hc1570487 : (K28Cubic.c1 : ZMod 570487) ≠ 0 := by decide
theorem hpExp570487 : ¬ 570487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 570487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp570491 : Nat.Prime 570491 := by norm_num
theorem hc1570491 : (K28Cubic.c1 : ZMod 570491) ≠ 0 := by decide
theorem hpExp570491 : ¬ 570491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 570491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp570497 : Nat.Prime 570497 := by norm_num
theorem hc1570497 : (K28Cubic.c1 : ZMod 570497) ≠ 0 := by decide
theorem hpExp570497 : ¬ 570497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 570497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp570499 : Nat.Prime 570499 := by norm_num
theorem hc1570499 : (K28Cubic.c1 : ZMod 570499) ≠ 0 := by decide
theorem hpExp570499 : ¬ 570499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 570499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp570509 : Nat.Prime 570509 := by norm_num
theorem hc1570509 : (K28Cubic.c1 : ZMod 570509) ≠ 0 := by decide
theorem hpExp570509 : ¬ 570509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 570509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp570511 : Nat.Prime 570511 := by norm_num
theorem hc1570511 : (K28Cubic.c1 : ZMod 570511) ≠ 0 := by decide
theorem hpExp570511 : ¬ 570511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 570511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp570527 : Nat.Prime 570527 := by norm_num
theorem hc1570527 : (K28Cubic.c1 : ZMod 570527) ≠ 0 := by decide
theorem hpExp570527 : ¬ 570527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 570527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp570529 : Nat.Prime 570529 := by norm_num
theorem hc1570529 : (K28Cubic.c1 : ZMod 570529) ≠ 0 := by decide
theorem hpExp570529 : ¬ 570529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 570529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp570539 : Nat.Prime 570539 := by norm_num
theorem hc1570539 : (K28Cubic.c1 : ZMod 570539) ≠ 0 := by decide
theorem hpExp570539 : ¬ 570539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 570539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp570547 : Nat.Prime 570547 := by norm_num
theorem hc1570547 : (K28Cubic.c1 : ZMod 570547) ≠ 0 := by decide
theorem hpExp570547 : ¬ 570547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 570547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp570553 : Nat.Prime 570553 := by norm_num
theorem hc1570553 : (K28Cubic.c1 : ZMod 570553) ≠ 0 := by decide
theorem hpExp570553 : ¬ 570553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 570553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp570569 : Nat.Prime 570569 := by norm_num
theorem hc1570569 : (K28Cubic.c1 : ZMod 570569) ≠ 0 := by decide
theorem hpExp570569 : ¬ 570569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 570569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp570601 : Nat.Prime 570601 := by norm_num
theorem hc1570601 : (K28Cubic.c1 : ZMod 570601) ≠ 0 := by decide
theorem hpExp570601 : ¬ 570601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 570601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp570613 : Nat.Prime 570613 := by norm_num
theorem hc1570613 : (K28Cubic.c1 : ZMod 570613) ≠ 0 := by decide
theorem hpExp570613 : ¬ 570613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 570613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp570643 : Nat.Prime 570643 := by norm_num
theorem hc1570643 : (K28Cubic.c1 : ZMod 570643) ≠ 0 := by decide
theorem hpExp570643 : ¬ 570643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 570643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp570649 : Nat.Prime 570649 := by norm_num
theorem hc1570649 : (K28Cubic.c1 : ZMod 570649) ≠ 0 := by decide
theorem hpExp570649 : ¬ 570649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 570649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp570671 : Nat.Prime 570671 := by norm_num
theorem hc1570671 : (K28Cubic.c1 : ZMod 570671) ≠ 0 := by decide
theorem hpExp570671 : ¬ 570671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 570671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp570677 : Nat.Prime 570677 := by norm_num
theorem hc1570677 : (K28Cubic.c1 : ZMod 570677) ≠ 0 := by decide
theorem hpExp570677 : ¬ 570677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 570677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp570697 : Nat.Prime 570697 := by norm_num
theorem hc1570697 : (K28Cubic.c1 : ZMod 570697) ≠ 0 := by decide
theorem hpExp570697 : ¬ 570697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 570697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp570719 : Nat.Prime 570719 := by norm_num
theorem hc1570719 : (K28Cubic.c1 : ZMod 570719) ≠ 0 := by decide
theorem hpExp570719 : ¬ 570719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 570719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp570737 : Nat.Prime 570737 := by norm_num
theorem hc1570737 : (K28Cubic.c1 : ZMod 570737) ≠ 0 := by decide
theorem hpExp570737 : ¬ 570737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 570737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp570781 : Nat.Prime 570781 := by norm_num
theorem hc1570781 : (K28Cubic.c1 : ZMod 570781) ≠ 0 := by decide
theorem hpExp570781 : ¬ 570781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 570781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp570821 : Nat.Prime 570821 := by norm_num
theorem hc1570821 : (K28Cubic.c1 : ZMod 570821) ≠ 0 := by decide
theorem hpExp570821 : ¬ 570821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 570821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp570839 : Nat.Prime 570839 := by norm_num
theorem hc1570839 : (K28Cubic.c1 : ZMod 570839) ≠ 0 := by decide
theorem hpExp570839 : ¬ 570839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 570839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp570841 : Nat.Prime 570841 := by norm_num
theorem hc1570841 : (K28Cubic.c1 : ZMod 570841) ≠ 0 := by decide
theorem hpExp570841 : ¬ 570841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 570841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp570851 : Nat.Prime 570851 := by norm_num
theorem hc1570851 : (K28Cubic.c1 : ZMod 570851) ≠ 0 := by decide
theorem hpExp570851 : ¬ 570851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 570851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp570859 : Nat.Prime 570859 := by norm_num
theorem hc1570859 : (K28Cubic.c1 : ZMod 570859) ≠ 0 := by decide
theorem hpExp570859 : ¬ 570859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 570859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp570887 : Nat.Prime 570887 := by norm_num
theorem hc1570887 : (K28Cubic.c1 : ZMod 570887) ≠ 0 := by decide
theorem hpExp570887 : ¬ 570887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 570887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp570949 : Nat.Prime 570949 := by norm_num
theorem hc1570949 : (K28Cubic.c1 : ZMod 570949) ≠ 0 := by decide
theorem hpExp570949 : ¬ 570949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 570949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp570959 : Nat.Prime 570959 := by norm_num
theorem hc1570959 : (K28Cubic.c1 : ZMod 570959) ≠ 0 := by decide
theorem hpExp570959 : ¬ 570959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 570959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp570961 : Nat.Prime 570961 := by norm_num
theorem hc1570961 : (K28Cubic.c1 : ZMod 570961) ≠ 0 := by decide
theorem hpExp570961 : ¬ 570961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 570961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp570991 : Nat.Prime 570991 := by norm_num
theorem hc1570991 : (K28Cubic.c1 : ZMod 570991) ≠ 0 := by decide
theorem hpExp570991 : ¬ 570991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 570991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp571031 : Nat.Prime 571031 := by norm_num
theorem hc1571031 : (K28Cubic.c1 : ZMod 571031) ≠ 0 := by decide
theorem hpExp571031 : ¬ 571031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 571031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp571037 : Nat.Prime 571037 := by norm_num
theorem hc1571037 : (K28Cubic.c1 : ZMod 571037) ≠ 0 := by decide
theorem hpExp571037 : ¬ 571037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 571037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp571049 : Nat.Prime 571049 := by norm_num
theorem hc1571049 : (K28Cubic.c1 : ZMod 571049) ≠ 0 := by decide
theorem hpExp571049 : ¬ 571049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 571049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp571093 : Nat.Prime 571093 := by norm_num
theorem hc1571093 : (K28Cubic.c1 : ZMod 571093) ≠ 0 := by decide
theorem hpExp571093 : ¬ 571093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 571093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp571111 : Nat.Prime 571111 := by norm_num
theorem hc1571111 : (K28Cubic.c1 : ZMod 571111) ≠ 0 := by decide
theorem hpExp571111 : ¬ 571111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 571111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp571133 : Nat.Prime 571133 := by norm_num
theorem hc1571133 : (K28Cubic.c1 : ZMod 571133) ≠ 0 := by decide
theorem hpExp571133 : ¬ 571133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 571133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp571147 : Nat.Prime 571147 := by norm_num
theorem hc1571147 : (K28Cubic.c1 : ZMod 571147) ≠ 0 := by decide
theorem hpExp571147 : ¬ 571147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 571147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp571163 : Nat.Prime 571163 := by norm_num
theorem hc1571163 : (K28Cubic.c1 : ZMod 571163) ≠ 0 := by decide
theorem hpExp571163 : ¬ 571163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 571163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp571199 : Nat.Prime 571199 := by norm_num
theorem hc1571199 : (K28Cubic.c1 : ZMod 571199) ≠ 0 := by decide
theorem hpExp571199 : ¬ 571199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 571199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp571201 : Nat.Prime 571201 := by norm_num
theorem hc1571201 : (K28Cubic.c1 : ZMod 571201) ≠ 0 := by decide
theorem hpExp571201 : ¬ 571201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 571201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp571211 : Nat.Prime 571211 := by norm_num
theorem hc1571211 : (K28Cubic.c1 : ZMod 571211) ≠ 0 := by decide
theorem hpExp571211 : ¬ 571211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 571211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp571223 : Nat.Prime 571223 := by norm_num
theorem hc1571223 : (K28Cubic.c1 : ZMod 571223) ≠ 0 := by decide
theorem hpExp571223 : ¬ 571223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 571223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp571229 : Nat.Prime 571229 := by norm_num
theorem hc1571229 : (K28Cubic.c1 : ZMod 571229) ≠ 0 := by decide
theorem hpExp571229 : ¬ 571229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 571229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp571231 : Nat.Prime 571231 := by norm_num
theorem hc1571231 : (K28Cubic.c1 : ZMod 571231) ≠ 0 := by decide
theorem hpExp571231 : ¬ 571231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 571231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp571261 : Nat.Prime 571261 := by norm_num
theorem hc1571261 : (K28Cubic.c1 : ZMod 571261) ≠ 0 := by decide
theorem hpExp571261 : ¬ 571261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 571261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp571279 : Nat.Prime 571279 := by norm_num
theorem hc1571279 : (K28Cubic.c1 : ZMod 571279) ≠ 0 := by decide
theorem hpExp571279 : ¬ 571279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 571279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp571303 : Nat.Prime 571303 := by norm_num
theorem hc1571303 : (K28Cubic.c1 : ZMod 571303) ≠ 0 := by decide
theorem hpExp571303 : ¬ 571303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 571303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp571321 : Nat.Prime 571321 := by norm_num
theorem hc1571321 : (K28Cubic.c1 : ZMod 571321) ≠ 0 := by decide
theorem hpExp571321 : ¬ 571321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 571321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block46592

/-- Raw-root certificates 46592 through 46847; original columns are stored explicitly. -/
def cert46592 : Fin 256 → RootCert := ![
  { original := ⟨46609, by norm_num⟩, p := 568549, hp := Block46592.hp568549, r := 500589, t := 490443, hrt := by decide, hc1 := Block46592.hc1568549, hpExp := Block46592.hpExp568549, ht := by decide },
  { original := ⟨46610, by norm_num⟩, p := 568577, hp := Block46592.hp568577, r := 95081, t := 438154, hrt := by decide, hc1 := Block46592.hc1568577, hpExp := Block46592.hpExp568577, ht := by decide },
  { original := ⟨46611, by norm_num⟩, p := 568577, hp := Block46592.hp568577, r := 187397, t := 25401, hrt := by decide, hc1 := Block46592.hc1568577, hpExp := Block46592.hpExp568577, ht := by decide },
  { original := ⟨46612, by norm_num⟩, p := 568577, hp := Block46592.hp568577, r := 380886, t := 105022, hrt := by decide, hc1 := Block46592.hc1568577, hpExp := Block46592.hpExp568577, ht := by decide },
  { original := ⟨46613, by norm_num⟩, p := 568619, hp := Block46592.hp568619, r := 497937, t := 295717, hrt := by decide, hc1 := Block46592.hc1568619, hpExp := Block46592.hpExp568619, ht := by decide },
  { original := ⟨46614, by norm_num⟩, p := 568627, hp := Block46592.hp568627, r := 121002, t := 75894, hrt := by decide, hc1 := Block46592.hc1568627, hpExp := Block46592.hpExp568627, ht := by decide },
  { original := ⟨46615, by norm_num⟩, p := 568643, hp := Block46592.hp568643, r := 518190, t := 275427, hrt := by decide, hc1 := Block46592.hc1568643, hpExp := Block46592.hpExp568643, ht := by decide },
  { original := ⟨46616, by norm_num⟩, p := 568657, hp := Block46592.hp568657, r := 257033, t := 43509, hrt := by decide, hc1 := Block46592.hc1568657, hpExp := Block46592.hpExp568657, ht := by decide },
  { original := ⟨46617, by norm_num⟩, p := 568669, hp := Block46592.hp568669, r := 99297, t := 403543, hrt := by decide, hc1 := Block46592.hc1568669, hpExp := Block46592.hpExp568669, ht := by decide },
  { original := ⟨46618, by norm_num⟩, p := 568669, hp := Block46592.hp568669, r := 118934, t := 427299, hrt := by decide, hc1 := Block46592.hc1568669, hpExp := Block46592.hpExp568669, ht := by decide },
  { original := ⟨46619, by norm_num⟩, p := 568669, hp := Block46592.hp568669, r := 481246, t := 306496, hrt := by decide, hc1 := Block46592.hc1568669, hpExp := Block46592.hpExp568669, ht := by decide },
  { original := ⟨46620, by norm_num⟩, p := 568691, hp := Block46592.hp568691, r := 171396, t := 94724, hrt := by decide, hc1 := Block46592.hc1568691, hpExp := Block46592.hpExp568691, ht := by decide },
  { original := ⟨46621, by norm_num⟩, p := 568699, hp := Block46592.hp568699, r := 415866, t := 525043, hrt := by decide, hc1 := Block46592.hc1568699, hpExp := Block46592.hpExp568699, ht := by decide },
  { original := ⟨46622, by norm_num⟩, p := 568709, hp := Block46592.hp568709, r := 138139, t := 141865, hrt := by decide, hc1 := Block46592.hc1568709, hpExp := Block46592.hpExp568709, ht := by decide },
  { original := ⟨46623, by norm_num⟩, p := 568709, hp := Block46592.hp568709, r := 221719, t := 327104, hrt := by decide, hc1 := Block46592.hc1568709, hpExp := Block46592.hpExp568709, ht := by decide },
  { original := ⟨46624, by norm_num⟩, p := 568709, hp := Block46592.hp568709, r := 398358, t := 99740, hrt := by decide, hc1 := Block46592.hc1568709, hpExp := Block46592.hpExp568709, ht := by decide },
  { original := ⟨46625, by norm_num⟩, p := 568723, hp := Block46592.hp568723, r := 318860, t := 434563, hrt := by decide, hc1 := Block46592.hc1568723, hpExp := Block46592.hpExp568723, ht := by decide },
  { original := ⟨46626, by norm_num⟩, p := 568723, hp := Block46592.hp568723, r := 415291, t := 78651, hrt := by decide, hc1 := Block46592.hc1568723, hpExp := Block46592.hpExp568723, ht := by decide },
  { original := ⟨46627, by norm_num⟩, p := 568723, hp := Block46592.hp568723, r := 521761, t := 55509, hrt := by decide, hc1 := Block46592.hc1568723, hpExp := Block46592.hpExp568723, ht := by decide },
  { original := ⟨46628, by norm_num⟩, p := 568751, hp := Block46592.hp568751, r := 266068, t := 339183, hrt := by decide, hc1 := Block46592.hc1568751, hpExp := Block46592.hpExp568751, ht := by decide },
  { original := ⟨46629, by norm_num⟩, p := 568823, hp := Block46592.hp568823, r := 179729, t := 495426, hrt := by decide, hc1 := Block46592.hc1568823, hpExp := Block46592.hpExp568823, ht := by decide },
  { original := ⟨46630, by norm_num⟩, p := 568831, hp := Block46592.hp568831, r := 242206, t := 230580, hrt := by decide, hc1 := Block46592.hc1568831, hpExp := Block46592.hpExp568831, ht := by decide },
  { original := ⟨46631, by norm_num⟩, p := 568831, hp := Block46592.hp568831, r := 464888, t := 219494, hrt := by decide, hc1 := Block46592.hc1568831, hpExp := Block46592.hpExp568831, ht := by decide },
  { original := ⟨46632, by norm_num⟩, p := 568831, hp := Block46592.hp568831, r := 471857, t := 118757, hrt := by decide, hc1 := Block46592.hc1568831, hpExp := Block46592.hpExp568831, ht := by decide },
  { original := ⟨46633, by norm_num⟩, p := 568853, hp := Block46592.hp568853, r := 107364, t := 47814, hrt := by decide, hc1 := Block46592.hc1568853, hpExp := Block46592.hpExp568853, ht := by decide },
  { original := ⟨46634, by norm_num⟩, p := 568907, hp := Block46592.hp568907, r := 38158, t := 257139, hrt := by decide, hc1 := Block46592.hc1568907, hpExp := Block46592.hpExp568907, ht := by decide },
  { original := ⟨46635, by norm_num⟩, p := 568907, hp := Block46592.hp568907, r := 155751, t := 326314, hrt := by decide, hc1 := Block46592.hc1568907, hpExp := Block46592.hpExp568907, ht := by decide },
  { original := ⟨46636, by norm_num⟩, p := 568907, hp := Block46592.hp568907, r := 331619, t := 554361, hrt := by decide, hc1 := Block46592.hc1568907, hpExp := Block46592.hpExp568907, ht := by decide },
  { original := ⟨46637, by norm_num⟩, p := 568913, hp := Block46592.hp568913, r := 353270, t := 534012, hrt := by decide, hc1 := Block46592.hc1568913, hpExp := Block46592.hpExp568913, ht := by decide },
  { original := ⟨46638, by norm_num⟩, p := 568921, hp := Block46592.hp568921, r := 161361, t := 156944, hrt := by decide, hc1 := Block46592.hc1568921, hpExp := Block46592.hpExp568921, ht := by decide },
  { original := ⟨46639, by norm_num⟩, p := 568979, hp := Block46592.hp568979, r := 42635, t := 335375, hrt := by decide, hc1 := Block46592.hc1568979, hpExp := Block46592.hpExp568979, ht := by decide },
  { original := ⟨46640, by norm_num⟩, p := 568979, hp := Block46592.hp568979, r := 78565, t := 378015, hrt := by decide, hc1 := Block46592.hc1568979, hpExp := Block46592.hpExp568979, ht := by decide },
  { original := ⟨46641, by norm_num⟩, p := 568979, hp := Block46592.hp568979, r := 147282, t := 424568, hrt := by decide, hc1 := Block46592.hc1568979, hpExp := Block46592.hpExp568979, ht := by decide },
  { original := ⟨46642, by norm_num⟩, p := 568987, hp := Block46592.hp568987, r := 252029, t := 240655, hrt := by decide, hc1 := Block46592.hc1568987, hpExp := Block46592.hpExp568987, ht := by decide },
  { original := ⟨46643, by norm_num⟩, p := 568991, hp := Block46592.hp568991, r := 126908, t := 425791, hrt := by decide, hc1 := Block46592.hc1568991, hpExp := Block46592.hpExp568991, ht := by decide },
  { original := ⟨46644, by norm_num⟩, p := 568991, hp := Block46592.hp568991, r := 349938, t := 484528, hrt := by decide, hc1 := Block46592.hc1568991, hpExp := Block46592.hpExp568991, ht := by decide },
  { original := ⟨46645, by norm_num⟩, p := 568991, hp := Block46592.hp568991, r := 381842, t := 227663, hrt := by decide, hc1 := Block46592.hc1568991, hpExp := Block46592.hpExp568991, ht := by decide },
  { original := ⟨46646, by norm_num⟩, p := 569003, hp := Block46592.hp569003, r := 178645, t := 19145, hrt := by decide, hc1 := Block46592.hc1569003, hpExp := Block46592.hpExp569003, ht := by decide },
  { original := ⟨46647, by norm_num⟩, p := 569003, hp := Block46592.hp569003, r := 419805, t := 412736, hrt := by decide, hc1 := Block46592.hc1569003, hpExp := Block46592.hpExp569003, ht := by decide },
  { original := ⟨46648, by norm_num⟩, p := 569003, hp := Block46592.hp569003, r := 536625, t := 137122, hrt := by decide, hc1 := Block46592.hc1569003, hpExp := Block46592.hpExp569003, ht := by decide },
  { original := ⟨46649, by norm_num⟩, p := 569011, hp := Block46592.hp569011, r := 209124, t := 561829, hrt := by decide, hc1 := Block46592.hc1569011, hpExp := Block46592.hpExp569011, ht := by decide },
  { original := ⟨46650, by norm_num⟩, p := 569047, hp := Block46592.hp569047, r := 401973, t := 117442, hrt := by decide, hc1 := Block46592.hc1569047, hpExp := Block46592.hpExp569047, ht := by decide },
  { original := ⟨46651, by norm_num⟩, p := 569053, hp := Block46592.hp569053, r := 5349, t := 241074, hrt := by decide, hc1 := Block46592.hc1569053, hpExp := Block46592.hpExp569053, ht := by decide },
  { original := ⟨46652, by norm_num⟩, p := 569057, hp := Block46592.hp569057, r := 268689, t := 203962, hrt := by decide, hc1 := Block46592.hc1569057, hpExp := Block46592.hpExp569057, ht := by decide },
  { original := ⟨46653, by norm_num⟩, p := 569057, hp := Block46592.hp569057, r := 316663, t := 405449, hrt := by decide, hc1 := Block46592.hc1569057, hpExp := Block46592.hpExp569057, ht := by decide },
  { original := ⟨46654, by norm_num⟩, p := 569057, hp := Block46592.hp569057, r := 448794, t := 528703, hrt := by decide, hc1 := Block46592.hc1569057, hpExp := Block46592.hpExp569057, ht := by decide },
  { original := ⟨46655, by norm_num⟩, p := 569071, hp := Block46592.hp569071, r := 351046, t := 365689, hrt := by decide, hc1 := Block46592.hc1569071, hpExp := Block46592.hpExp569071, ht := by decide },
  { original := ⟨46656, by norm_num⟩, p := 569081, hp := Block46592.hp569081, r := 57069, t := 197049, hrt := by decide, hc1 := Block46592.hc1569081, hpExp := Block46592.hpExp569081, ht := by decide },
  { original := ⟨46657, by norm_num⟩, p := 569111, hp := Block46592.hp569111, r := 122313, t := 198119, hrt := by decide, hc1 := Block46592.hc1569111, hpExp := Block46592.hpExp569111, ht := by decide },
  { original := ⟨46658, by norm_num⟩, p := 569117, hp := Block46592.hp569117, r := 241584, t := 61305, hrt := by decide, hc1 := Block46592.hc1569117, hpExp := Block46592.hpExp569117, ht := by decide },
  { original := ⟨46659, by norm_num⟩, p := 569117, hp := Block46592.hp569117, r := 342716, t := 319658, hrt := by decide, hc1 := Block46592.hc1569117, hpExp := Block46592.hpExp569117, ht := by decide },
  { original := ⟨46660, by norm_num⟩, p := 569117, hp := Block46592.hp569117, r := 469182, t := 188154, hrt := by decide, hc1 := Block46592.hc1569117, hpExp := Block46592.hpExp569117, ht := by decide },
  { original := ⟨46661, by norm_num⟩, p := 569137, hp := Block46592.hp569137, r := 472435, t := 200304, hrt := by decide, hc1 := Block46592.hc1569137, hpExp := Block46592.hpExp569137, ht := by decide },
  { original := ⟨46662, by norm_num⟩, p := 569141, hp := Block46592.hp569141, r := 563633, t := 452128, hrt := by decide, hc1 := Block46592.hc1569141, hpExp := Block46592.hpExp569141, ht := by decide },
  { original := ⟨46663, by norm_num⟩, p := 569161, hp := Block46592.hp569161, r := 497883, t := 51775, hrt := by decide, hc1 := Block46592.hc1569161, hpExp := Block46592.hpExp569161, ht := by decide },
  { original := ⟨46664, by norm_num⟩, p := 569201, hp := Block46592.hp569201, r := 27220, t := 32737, hrt := by decide, hc1 := Block46592.hc1569201, hpExp := Block46592.hpExp569201, ht := by decide },
  { original := ⟨46665, by norm_num⟩, p := 569201, hp := Block46592.hp569201, r := 106304, t := 1679, hrt := by decide, hc1 := Block46592.hc1569201, hpExp := Block46592.hpExp569201, ht := by decide },
  { original := ⟨46666, by norm_num⟩, p := 569201, hp := Block46592.hp569201, r := 429611, t := 534785, hrt := by decide, hc1 := Block46592.hc1569201, hpExp := Block46592.hpExp569201, ht := by decide },
  { original := ⟨46667, by norm_num⟩, p := 569209, hp := Block46592.hp569209, r := 230666, t := 364043, hrt := by decide, hc1 := Block46592.hc1569209, hpExp := Block46592.hpExp569209, ht := by decide },
  { original := ⟨46668, by norm_num⟩, p := 569213, hp := Block46592.hp569213, r := 187044, t := 106752, hrt := by decide, hc1 := Block46592.hc1569213, hpExp := Block46592.hpExp569213, ht := by decide },
  { original := ⟨46669, by norm_num⟩, p := 569243, hp := Block46592.hp569243, r := 351387, t := 366496, hrt := by decide, hc1 := Block46592.hc1569243, hpExp := Block46592.hpExp569243, ht := by decide },
  { original := ⟨46670, by norm_num⟩, p := 569249, hp := Block46592.hp569249, r := 11697, t := 391178, hrt := by decide, hc1 := Block46592.hc1569249, hpExp := Block46592.hpExp569249, ht := by decide },
  { original := ⟨46671, by norm_num⟩, p := 569251, hp := Block46592.hp569251, r := 532384, t := 82546, hrt := by decide, hc1 := Block46592.hc1569251, hpExp := Block46592.hpExp569251, ht := by decide },
  { original := ⟨46672, by norm_num⟩, p := 569267, hp := Block46592.hp569267, r := 44570, t := 238004, hrt := by decide, hc1 := Block46592.hc1569267, hpExp := Block46592.hpExp569267, ht := by decide },
  { original := ⟨46673, by norm_num⟩, p := 569269, hp := Block46592.hp569269, r := 15713, t := 238643, hrt := by decide, hc1 := Block46592.hc1569269, hpExp := Block46592.hpExp569269, ht := by decide },
  { original := ⟨46674, by norm_num⟩, p := 569417, hp := Block46592.hp569417, r := 479447, t := 27012, hrt := by decide, hc1 := Block46592.hc1569417, hpExp := Block46592.hpExp569417, ht := by decide },
  { original := ⟨46675, by norm_num⟩, p := 569419, hp := Block46592.hp569419, r := 384169, t := 467357, hrt := by decide, hc1 := Block46592.hc1569419, hpExp := Block46592.hpExp569419, ht := by decide },
  { original := ⟨46676, by norm_num⟩, p := 569431, hp := Block46592.hp569431, r := 277986, t := 308218, hrt := by decide, hc1 := Block46592.hc1569431, hpExp := Block46592.hpExp569431, ht := by decide },
  { original := ⟨46677, by norm_num⟩, p := 569447, hp := Block46592.hp569447, r := 495260, t := 337759, hrt := by decide, hc1 := Block46592.hc1569447, hpExp := Block46592.hpExp569447, ht := by decide },
  { original := ⟨46678, by norm_num⟩, p := 569461, hp := Block46592.hp569461, r := 185442, t := 383627, hrt := by decide, hc1 := Block46592.hc1569461, hpExp := Block46592.hpExp569461, ht := by decide },
  { original := ⟨46679, by norm_num⟩, p := 569479, hp := Block46592.hp569479, r := 458221, t := 246053, hrt := by decide, hc1 := Block46592.hc1569479, hpExp := Block46592.hpExp569479, ht := by decide },
  { original := ⟨46680, by norm_num⟩, p := 569533, hp := Block46592.hp569533, r := 435655, t := 500916, hrt := by decide, hc1 := Block46592.hc1569533, hpExp := Block46592.hpExp569533, ht := by decide },
  { original := ⟨46681, by norm_num⟩, p := 569533, hp := Block46592.hp569533, r := 445407, t := 432667, hrt := by decide, hc1 := Block46592.hc1569533, hpExp := Block46592.hpExp569533, ht := by decide },
  { original := ⟨46682, by norm_num⟩, p := 569533, hp := Block46592.hp569533, r := 452926, t := 205483, hrt := by decide, hc1 := Block46592.hc1569533, hpExp := Block46592.hpExp569533, ht := by decide },
  { original := ⟨46683, by norm_num⟩, p := 569573, hp := Block46592.hp569573, r := 142272, t := 432128, hrt := by decide, hc1 := Block46592.hc1569573, hpExp := Block46592.hpExp569573, ht := by decide },
  { original := ⟨46684, by norm_num⟩, p := 569573, hp := Block46592.hp569573, r := 146838, t := 213543, hrt := by decide, hc1 := Block46592.hc1569573, hpExp := Block46592.hpExp569573, ht := by decide },
  { original := ⟨46685, by norm_num⟩, p := 569573, hp := Block46592.hp569573, r := 166954, t := 493475, hrt := by decide, hc1 := Block46592.hc1569573, hpExp := Block46592.hpExp569573, ht := by decide },
  { original := ⟨46686, by norm_num⟩, p := 569579, hp := Block46592.hp569579, r := 36158, t := 376777, hrt := by decide, hc1 := Block46592.hc1569579, hpExp := Block46592.hpExp569579, ht := by decide },
  { original := ⟨46687, by norm_num⟩, p := 569579, hp := Block46592.hp569579, r := 357602, t := 6250, hrt := by decide, hc1 := Block46592.hc1569579, hpExp := Block46592.hpExp569579, ht := by decide },
  { original := ⟨46688, by norm_num⟩, p := 569579, hp := Block46592.hp569579, r := 493161, t := 186552, hrt := by decide, hc1 := Block46592.hc1569579, hpExp := Block46592.hpExp569579, ht := by decide },
  { original := ⟨46689, by norm_num⟩, p := 569599, hp := Block46592.hp569599, r := 132482, t := 36664, hrt := by decide, hc1 := Block46592.hc1569599, hpExp := Block46592.hpExp569599, ht := by decide },
  { original := ⟨46690, by norm_num⟩, p := 569599, hp := Block46592.hp569599, r := 369057, t := 454478, hrt := by decide, hc1 := Block46592.hc1569599, hpExp := Block46592.hpExp569599, ht := by decide },
  { original := ⟨46691, by norm_num⟩, p := 569599, hp := Block46592.hp569599, r := 495147, t := 78457, hrt := by decide, hc1 := Block46592.hc1569599, hpExp := Block46592.hpExp569599, ht := by decide },
  { original := ⟨46692, by norm_num⟩, p := 569603, hp := Block46592.hp569603, r := 447413, t := 82183, hrt := by decide, hc1 := Block46592.hc1569603, hpExp := Block46592.hpExp569603, ht := by decide },
  { original := ⟨46693, by norm_num⟩, p := 569609, hp := Block46592.hp569609, r := 135242, t := 493663, hrt := by decide, hc1 := Block46592.hc1569609, hpExp := Block46592.hpExp569609, ht := by decide },
  { original := ⟨46694, by norm_num⟩, p := 569617, hp := Block46592.hp569617, r := 487550, t := 468494, hrt := by decide, hc1 := Block46592.hc1569617, hpExp := Block46592.hpExp569617, ht := by decide },
  { original := ⟨46695, by norm_num⟩, p := 569617, hp := Block46592.hp569617, r := 511199, t := 67992, hrt := by decide, hc1 := Block46592.hc1569617, hpExp := Block46592.hpExp569617, ht := by decide },
  { original := ⟨46696, by norm_num⟩, p := 569617, hp := Block46592.hp569617, r := 522313, t := 33131, hrt := by decide, hc1 := Block46592.hc1569617, hpExp := Block46592.hpExp569617, ht := by decide },
  { original := ⟨46697, by norm_num⟩, p := 569659, hp := Block46592.hp569659, r := 20603, t := 388875, hrt := by decide, hc1 := Block46592.hc1569659, hpExp := Block46592.hpExp569659, ht := by decide },
  { original := ⟨46698, by norm_num⟩, p := 569671, hp := Block46592.hp569671, r := 280910, t := 286341, hrt := by decide, hc1 := Block46592.hc1569671, hpExp := Block46592.hpExp569671, ht := by decide },
  { original := ⟨46699, by norm_num⟩, p := 569683, hp := Block46592.hp569683, r := 59538, t := 77607, hrt := by decide, hc1 := Block46592.hc1569683, hpExp := Block46592.hpExp569683, ht := by decide },
  { original := ⟨46700, by norm_num⟩, p := 569711, hp := Block46592.hp569711, r := 102942, t := 528452, hrt := by decide, hc1 := Block46592.hc1569711, hpExp := Block46592.hpExp569711, ht := by decide },
  { original := ⟨46701, by norm_num⟩, p := 569717, hp := Block46592.hp569717, r := 290655, t := 474400, hrt := by decide, hc1 := Block46592.hc1569717, hpExp := Block46592.hpExp569717, ht := by decide },
  { original := ⟨46702, by norm_num⟩, p := 569717, hp := Block46592.hp569717, r := 321752, t := 257261, hrt := by decide, hc1 := Block46592.hc1569717, hpExp := Block46592.hpExp569717, ht := by decide },
  { original := ⟨46703, by norm_num⟩, p := 569717, hp := Block46592.hp569717, r := 513027, t := 407773, hrt := by decide, hc1 := Block46592.hc1569717, hpExp := Block46592.hpExp569717, ht := by decide },
  { original := ⟨46704, by norm_num⟩, p := 569729, hp := Block46592.hp569729, r := 114307, t := 128956, hrt := by decide, hc1 := Block46592.hc1569729, hpExp := Block46592.hpExp569729, ht := by decide },
  { original := ⟨46705, by norm_num⟩, p := 569729, hp := Block46592.hp569729, r := 349409, t := 126603, hrt := by decide, hc1 := Block46592.hc1569729, hpExp := Block46592.hpExp569729, ht := by decide },
  { original := ⟨46706, by norm_num⟩, p := 569729, hp := Block46592.hp569729, r := 482188, t := 314170, hrt := by decide, hc1 := Block46592.hc1569729, hpExp := Block46592.hpExp569729, ht := by decide },
  { original := ⟨46707, by norm_num⟩, p := 569731, hp := Block46592.hp569731, r := 446572, t := 48842, hrt := by decide, hc1 := Block46592.hc1569731, hpExp := Block46592.hpExp569731, ht := by decide },
  { original := ⟨46708, by norm_num⟩, p := 569771, hp := Block46592.hp569771, r := 146179, t := 132122, hrt := by decide, hc1 := Block46592.hc1569771, hpExp := Block46592.hpExp569771, ht := by decide },
  { original := ⟨46709, by norm_num⟩, p := 569771, hp := Block46592.hp569771, r := 416112, t := 404438, hrt := by decide, hc1 := Block46592.hc1569771, hpExp := Block46592.hpExp569771, ht := by decide },
  { original := ⟨46710, by norm_num⟩, p := 569771, hp := Block46592.hp569771, r := 449107, t := 33211, hrt := by decide, hc1 := Block46592.hc1569771, hpExp := Block46592.hpExp569771, ht := by decide },
  { original := ⟨46711, by norm_num⟩, p := 569797, hp := Block46592.hp569797, r := 300413, t := 335939, hrt := by decide, hc1 := Block46592.hc1569797, hpExp := Block46592.hpExp569797, ht := by decide },
  { original := ⟨46712, by norm_num⟩, p := 569809, hp := Block46592.hp569809, r := 227457, t := 419984, hrt := by decide, hc1 := Block46592.hc1569809, hpExp := Block46592.hpExp569809, ht := by decide },
  { original := ⟨46713, by norm_num⟩, p := 569813, hp := Block46592.hp569813, r := 183148, t := 162403, hrt := by decide, hc1 := Block46592.hc1569813, hpExp := Block46592.hpExp569813, ht := by decide },
  { original := ⟨46714, by norm_num⟩, p := 569819, hp := Block46592.hp569819, r := 104062, t := 54363, hrt := by decide, hc1 := Block46592.hc1569819, hpExp := Block46592.hpExp569819, ht := by decide },
  { original := ⟨46715, by norm_num⟩, p := 569831, hp := Block46592.hp569831, r := 506959, t := 71356, hrt := by decide, hc1 := Block46592.hc1569831, hpExp := Block46592.hpExp569831, ht := by decide },
  { original := ⟨46716, by norm_num⟩, p := 569839, hp := Block46592.hp569839, r := 542821, t := 281263, hrt := by decide, hc1 := Block46592.hc1569839, hpExp := Block46592.hpExp569839, ht := by decide },
  { original := ⟨46717, by norm_num⟩, p := 569843, hp := Block46592.hp569843, r := 458695, t := 549689, hrt := by decide, hc1 := Block46592.hc1569843, hpExp := Block46592.hpExp569843, ht := by decide },
  { original := ⟨46718, by norm_num⟩, p := 569851, hp := Block46592.hp569851, r := 274346, t := 303681, hrt := by decide, hc1 := Block46592.hc1569851, hpExp := Block46592.hpExp569851, ht := by decide },
  { original := ⟨46719, by norm_num⟩, p := 569869, hp := Block46592.hp569869, r := 382689, t := 226317, hrt := by decide, hc1 := Block46592.hc1569869, hpExp := Block46592.hpExp569869, ht := by decide },
  { original := ⟨46720, by norm_num⟩, p := 569893, hp := Block46592.hp569893, r := 82918, t := 289753, hrt := by decide, hc1 := Block46592.hc1569893, hpExp := Block46592.hpExp569893, ht := by decide },
  { original := ⟨46721, by norm_num⟩, p := 569893, hp := Block46592.hp569893, r := 133551, t := 228564, hrt := by decide, hc1 := Block46592.hc1569893, hpExp := Block46592.hpExp569893, ht := by decide },
  { original := ⟨46722, by norm_num⟩, p := 569893, hp := Block46592.hp569893, r := 279205, t := 51576, hrt := by decide, hc1 := Block46592.hc1569893, hpExp := Block46592.hpExp569893, ht := by decide },
  { original := ⟨46723, by norm_num⟩, p := 569903, hp := Block46592.hp569903, r := 152625, t := 273050, hrt := by decide, hc1 := Block46592.hc1569903, hpExp := Block46592.hpExp569903, ht := by decide },
  { original := ⟨46724, by norm_num⟩, p := 569903, hp := Block46592.hp569903, r := 251148, t := 140408, hrt := by decide, hc1 := Block46592.hc1569903, hpExp := Block46592.hpExp569903, ht := by decide },
  { original := ⟨46725, by norm_num⟩, p := 569903, hp := Block46592.hp569903, r := 456981, t := 156445, hrt := by decide, hc1 := Block46592.hc1569903, hpExp := Block46592.hpExp569903, ht := by decide },
  { original := ⟨46726, by norm_num⟩, p := 569927, hp := Block46592.hp569927, r := 105472, t := 474227, hrt := by decide, hc1 := Block46592.hc1569927, hpExp := Block46592.hpExp569927, ht := by decide },
  { original := ⟨46727, by norm_num⟩, p := 570001, hp := Block46592.hp570001, r := 55148, t := 160703, hrt := by decide, hc1 := Block46592.hc1570001, hpExp := Block46592.hpExp570001, ht := by decide },
  { original := ⟨46728, by norm_num⟩, p := 570013, hp := Block46592.hp570013, r := 546421, t := 309516, hrt := by decide, hc1 := Block46592.hc1570013, hpExp := Block46592.hpExp570013, ht := by decide },
  { original := ⟨46729, by norm_num⟩, p := 570041, hp := Block46592.hp570041, r := 13681, t := 553463, hrt := by decide, hc1 := Block46592.hc1570041, hpExp := Block46592.hpExp570041, ht := by decide },
  { original := ⟨46730, by norm_num⟩, p := 570047, hp := Block46592.hp570047, r := 233817, t := 238863, hrt := by decide, hc1 := Block46592.hc1570047, hpExp := Block46592.hpExp570047, ht := by decide },
  { original := ⟨46731, by norm_num⟩, p := 570071, hp := Block46592.hp570071, r := 12364, t := 90872, hrt := by decide, hc1 := Block46592.hc1570071, hpExp := Block46592.hpExp570071, ht := by decide },
  { original := ⟨46732, by norm_num⟩, p := 570071, hp := Block46592.hp570071, r := 229798, t := 167048, hrt := by decide, hc1 := Block46592.hc1570071, hpExp := Block46592.hpExp570071, ht := by decide },
  { original := ⟨46733, by norm_num⟩, p := 570071, hp := Block46592.hp570071, r := 460821, t := 312151, hrt := by decide, hc1 := Block46592.hc1570071, hpExp := Block46592.hpExp570071, ht := by decide },
  { original := ⟨46734, by norm_num⟩, p := 570077, hp := Block46592.hp570077, r := 88399, t := 439798, hrt := by decide, hc1 := Block46592.hc1570077, hpExp := Block46592.hpExp570077, ht := by decide },
  { original := ⟨46735, by norm_num⟩, p := 570077, hp := Block46592.hp570077, r := 464006, t := 101309, hrt := by decide, hc1 := Block46592.hc1570077, hpExp := Block46592.hpExp570077, ht := by decide },
  { original := ⟨46736, by norm_num⟩, p := 570077, hp := Block46592.hp570077, r := 533007, t := 28970, hrt := by decide, hc1 := Block46592.hc1570077, hpExp := Block46592.hpExp570077, ht := by decide },
  { original := ⟨46737, by norm_num⟩, p := 570083, hp := Block46592.hp570083, r := 32637, t := 22285, hrt := by decide, hc1 := Block46592.hc1570083, hpExp := Block46592.hpExp570083, ht := by decide },
  { original := ⟨46738, by norm_num⟩, p := 570083, hp := Block46592.hp570083, r := 90498, t := 448529, hrt := by decide, hc1 := Block46592.hc1570083, hpExp := Block46592.hpExp570083, ht := by decide },
  { original := ⟨46739, by norm_num⟩, p := 570083, hp := Block46592.hp570083, r := 559886, t := 99269, hrt := by decide, hc1 := Block46592.hc1570083, hpExp := Block46592.hpExp570083, ht := by decide },
  { original := ⟨46740, by norm_num⟩, p := 570091, hp := Block46592.hp570091, r := 481595, t := 316368, hrt := by decide, hc1 := Block46592.hc1570091, hpExp := Block46592.hpExp570091, ht := by decide },
  { original := ⟨46741, by norm_num⟩, p := 570107, hp := Block46592.hp570107, r := 172619, t := 404163, hrt := by decide, hc1 := Block46592.hc1570107, hpExp := Block46592.hpExp570107, ht := by decide },
  { original := ⟨46742, by norm_num⟩, p := 570109, hp := Block46592.hp570109, r := 205018, t := 379031, hrt := by decide, hc1 := Block46592.hc1570109, hpExp := Block46592.hpExp570109, ht := by decide },
  { original := ⟨46743, by norm_num⟩, p := 570113, hp := Block46592.hp570113, r := 565875, t := 512634, hrt := by decide, hc1 := Block46592.hc1570113, hpExp := Block46592.hpExp570113, ht := by decide },
  { original := ⟨46744, by norm_num⟩, p := 570139, hp := Block46592.hp570139, r := 117004, t := 300903, hrt := by decide, hc1 := Block46592.hc1570139, hpExp := Block46592.hpExp570139, ht := by decide },
  { original := ⟨46745, by norm_num⟩, p := 570161, hp := Block46592.hp570161, r := 292075, t := 424261, hrt := by decide, hc1 := Block46592.hc1570161, hpExp := Block46592.hpExp570161, ht := by decide },
  { original := ⟨46746, by norm_num⟩, p := 570161, hp := Block46592.hp570161, r := 318102, t := 129856, hrt := by decide, hc1 := Block46592.hc1570161, hpExp := Block46592.hpExp570161, ht := by decide },
  { original := ⟨46747, by norm_num⟩, p := 570161, hp := Block46592.hp570161, r := 379545, t := 16044, hrt := by decide, hc1 := Block46592.hc1570161, hpExp := Block46592.hpExp570161, ht := by decide },
  { original := ⟨46748, by norm_num⟩, p := 570173, hp := Block46592.hp570173, r := 41325, t := 364922, hrt := by decide, hc1 := Block46592.hc1570173, hpExp := Block46592.hpExp570173, ht := by decide },
  { original := ⟨46749, by norm_num⟩, p := 570191, hp := Block46592.hp570191, r := 542129, t := 452101, hrt := by decide, hc1 := Block46592.hc1570191, hpExp := Block46592.hpExp570191, ht := by decide },
  { original := ⟨46750, by norm_num⟩, p := 570217, hp := Block46592.hp570217, r := 53204, t := 241012, hrt := by decide, hc1 := Block46592.hc1570217, hpExp := Block46592.hpExp570217, ht := by decide },
  { original := ⟨46751, by norm_num⟩, p := 570217, hp := Block46592.hp570217, r := 124687, t := 171042, hrt := by decide, hc1 := Block46592.hc1570217, hpExp := Block46592.hpExp570217, ht := by decide },
  { original := ⟨46752, by norm_num⟩, p := 570217, hp := Block46592.hp570217, r := 476120, t := 158163, hrt := by decide, hc1 := Block46592.hc1570217, hpExp := Block46592.hpExp570217, ht := by decide },
  { original := ⟨46753, by norm_num⟩, p := 570221, hp := Block46592.hp570221, r := 203000, t := 531037, hrt := by decide, hc1 := Block46592.hc1570221, hpExp := Block46592.hpExp570221, ht := by decide },
  { original := ⟨46754, by norm_num⟩, p := 570233, hp := Block46592.hp570233, r := 100589, t := 403711, hrt := by decide, hc1 := Block46592.hc1570233, hpExp := Block46592.hpExp570233, ht := by decide },
  { original := ⟨46755, by norm_num⟩, p := 570233, hp := Block46592.hp570233, r := 445960, t := 486595, hrt := by decide, hc1 := Block46592.hc1570233, hpExp := Block46592.hpExp570233, ht := by decide },
  { original := ⟨46756, by norm_num⟩, p := 570233, hp := Block46592.hp570233, r := 569387, t := 250160, hrt := by decide, hc1 := Block46592.hc1570233, hpExp := Block46592.hpExp570233, ht := by decide },
  { original := ⟨46757, by norm_num⟩, p := 570253, hp := Block46592.hp570253, r := 218972, t := 334734, hrt := by decide, hc1 := Block46592.hc1570253, hpExp := Block46592.hpExp570253, ht := by decide },
  { original := ⟨46758, by norm_num⟩, p := 570329, hp := Block46592.hp570329, r := 177087, t := 87054, hrt := by decide, hc1 := Block46592.hc1570329, hpExp := Block46592.hpExp570329, ht := by decide },
  { original := ⟨46759, by norm_num⟩, p := 570373, hp := Block46592.hp570373, r := 139336, t := 38846, hrt := by decide, hc1 := Block46592.hc1570373, hpExp := Block46592.hpExp570373, ht := by decide },
  { original := ⟨46760, by norm_num⟩, p := 570379, hp := Block46592.hp570379, r := 527955, t := 314340, hrt := by decide, hc1 := Block46592.hc1570379, hpExp := Block46592.hpExp570379, ht := by decide },
  { original := ⟨46761, by norm_num⟩, p := 570403, hp := Block46592.hp570403, r := 390722, t := 554687, hrt := by decide, hc1 := Block46592.hc1570403, hpExp := Block46592.hpExp570403, ht := by decide },
  { original := ⟨46762, by norm_num⟩, p := 570407, hp := Block46592.hp570407, r := 68580, t := 257473, hrt := by decide, hc1 := Block46592.hc1570407, hpExp := Block46592.hpExp570407, ht := by decide },
  { original := ⟨46763, by norm_num⟩, p := 570407, hp := Block46592.hp570407, r := 354803, t := 374931, hrt := by decide, hc1 := Block46592.hc1570407, hpExp := Block46592.hpExp570407, ht := by decide },
  { original := ⟨46764, by norm_num⟩, p := 570407, hp := Block46592.hp570407, r := 531819, t := 508410, hrt := by decide, hc1 := Block46592.hc1570407, hpExp := Block46592.hpExp570407, ht := by decide },
  { original := ⟨46765, by norm_num⟩, p := 570419, hp := Block46592.hp570419, r := 25253, t := 240866, hrt := by decide, hc1 := Block46592.hc1570419, hpExp := Block46592.hpExp570419, ht := by decide },
  { original := ⟨46766, by norm_num⟩, p := 570419, hp := Block46592.hp570419, r := 320811, t := 34209, hrt := by decide, hc1 := Block46592.hc1570419, hpExp := Block46592.hpExp570419, ht := by decide },
  { original := ⟨46767, by norm_num⟩, p := 570419, hp := Block46592.hp570419, r := 475883, t := 295344, hrt := by decide, hc1 := Block46592.hc1570419, hpExp := Block46592.hpExp570419, ht := by decide },
  { original := ⟨46768, by norm_num⟩, p := 570461, hp := Block46592.hp570461, r := 487309, t := 234333, hrt := by decide, hc1 := Block46592.hc1570461, hpExp := Block46592.hpExp570461, ht := by decide },
  { original := ⟨46769, by norm_num⟩, p := 570463, hp := Block46592.hp570463, r := 337553, t := 361160, hrt := by decide, hc1 := Block46592.hc1570463, hpExp := Block46592.hpExp570463, ht := by decide },
  { original := ⟨46770, by norm_num⟩, p := 570467, hp := Block46592.hp570467, r := 110860, t := 568965, hrt := by decide, hc1 := Block46592.hc1570467, hpExp := Block46592.hpExp570467, ht := by decide },
  { original := ⟨46771, by norm_num⟩, p := 570487, hp := Block46592.hp570487, r := 260112, t := 108650, hrt := by decide, hc1 := Block46592.hc1570487, hpExp := Block46592.hpExp570487, ht := by decide },
  { original := ⟨46772, by norm_num⟩, p := 570491, hp := Block46592.hp570491, r := 178023, t := 86738, hrt := by decide, hc1 := Block46592.hc1570491, hpExp := Block46592.hpExp570491, ht := by decide },
  { original := ⟨46773, by norm_num⟩, p := 570491, hp := Block46592.hp570491, r := 352498, t := 85672, hrt := by decide, hc1 := Block46592.hc1570491, hpExp := Block46592.hpExp570491, ht := by decide },
  { original := ⟨46774, by norm_num⟩, p := 570491, hp := Block46592.hp570491, r := 550513, t := 398081, hrt := by decide, hc1 := Block46592.hc1570491, hpExp := Block46592.hpExp570491, ht := by decide },
  { original := ⟨46775, by norm_num⟩, p := 570497, hp := Block46592.hp570497, r := 27830, t := 224145, hrt := by decide, hc1 := Block46592.hc1570497, hpExp := Block46592.hpExp570497, ht := by decide },
  { original := ⟨46776, by norm_num⟩, p := 570499, hp := Block46592.hp570499, r := 283329, t := 171292, hrt := by decide, hc1 := Block46592.hc1570499, hpExp := Block46592.hpExp570499, ht := by decide },
  { original := ⟨46777, by norm_num⟩, p := 570509, hp := Block46592.hp570509, r := 142471, t := 417652, hrt := by decide, hc1 := Block46592.hc1570509, hpExp := Block46592.hpExp570509, ht := by decide },
  { original := ⟨46778, by norm_num⟩, p := 570509, hp := Block46592.hp570509, r := 190818, t := 204951, hrt := by decide, hc1 := Block46592.hc1570509, hpExp := Block46592.hpExp570509, ht := by decide },
  { original := ⟨46779, by norm_num⟩, p := 570509, hp := Block46592.hp570509, r := 435414, t := 518415, hrt := by decide, hc1 := Block46592.hc1570509, hpExp := Block46592.hpExp570509, ht := by decide },
  { original := ⟨46780, by norm_num⟩, p := 570511, hp := Block46592.hp570511, r := 190122, t := 538576, hrt := by decide, hc1 := Block46592.hc1570511, hpExp := Block46592.hpExp570511, ht := by decide },
  { original := ⟨46781, by norm_num⟩, p := 570511, hp := Block46592.hp570511, r := 282536, t := 380700, hrt := by decide, hc1 := Block46592.hc1570511, hpExp := Block46592.hpExp570511, ht := by decide },
  { original := ⟨46782, by norm_num⟩, p := 570511, hp := Block46592.hp570511, r := 327924, t := 221746, hrt := by decide, hc1 := Block46592.hc1570511, hpExp := Block46592.hpExp570511, ht := by decide },
  { original := ⟨46783, by norm_num⟩, p := 570527, hp := Block46592.hp570527, r := 457342, t := 337966, hrt := by decide, hc1 := Block46592.hc1570527, hpExp := Block46592.hpExp570527, ht := by decide },
  { original := ⟨46784, by norm_num⟩, p := 570529, hp := Block46592.hp570529, r := 265536, t := 154869, hrt := by decide, hc1 := Block46592.hc1570529, hpExp := Block46592.hpExp570529, ht := by decide },
  { original := ⟨46785, by norm_num⟩, p := 570539, hp := Block46592.hp570539, r := 384362, t := 303450, hrt := by decide, hc1 := Block46592.hc1570539, hpExp := Block46592.hpExp570539, ht := by decide },
  { original := ⟨46786, by norm_num⟩, p := 570547, hp := Block46592.hp570547, r := 301930, t := 415088, hrt := by decide, hc1 := Block46592.hc1570547, hpExp := Block46592.hpExp570547, ht := by decide },
  { original := ⟨46787, by norm_num⟩, p := 570553, hp := Block46592.hp570553, r := 98659, t := 397388, hrt := by decide, hc1 := Block46592.hc1570553, hpExp := Block46592.hpExp570553, ht := by decide },
  { original := ⟨46788, by norm_num⟩, p := 570569, hp := Block46592.hp570569, r := 145891, t := 425538, hrt := by decide, hc1 := Block46592.hc1570569, hpExp := Block46592.hpExp570569, ht := by decide },
  { original := ⟨46789, by norm_num⟩, p := 570569, hp := Block46592.hp570569, r := 202617, t := 57454, hrt := by decide, hc1 := Block46592.hc1570569, hpExp := Block46592.hpExp570569, ht := by decide },
  { original := ⟨46790, by norm_num⟩, p := 570569, hp := Block46592.hp570569, r := 333302, t := 87577, hrt := by decide, hc1 := Block46592.hc1570569, hpExp := Block46592.hpExp570569, ht := by decide },
  { original := ⟨46791, by norm_num⟩, p := 570601, hp := Block46592.hp570601, r := 34404, t := 449130, hrt := by decide, hc1 := Block46592.hc1570601, hpExp := Block46592.hpExp570601, ht := by decide },
  { original := ⟨46792, by norm_num⟩, p := 570601, hp := Block46592.hp570601, r := 466117, t := 75678, hrt := by decide, hc1 := Block46592.hc1570601, hpExp := Block46592.hpExp570601, ht := by decide },
  { original := ⟨46793, by norm_num⟩, p := 570601, hp := Block46592.hp570601, r := 505057, t := 45793, hrt := by decide, hc1 := Block46592.hc1570601, hpExp := Block46592.hpExp570601, ht := by decide },
  { original := ⟨46794, by norm_num⟩, p := 570613, hp := Block46592.hp570613, r := 321996, t := 152516, hrt := by decide, hc1 := Block46592.hc1570613, hpExp := Block46592.hpExp570613, ht := by decide },
  { original := ⟨46795, by norm_num⟩, p := 570643, hp := Block46592.hp570643, r := 10267, t := 385383, hrt := by decide, hc1 := Block46592.hc1570643, hpExp := Block46592.hpExp570643, ht := by decide },
  { original := ⟨46796, by norm_num⟩, p := 570643, hp := Block46592.hp570643, r := 208037, t := 250978, hrt := by decide, hc1 := Block46592.hc1570643, hpExp := Block46592.hpExp570643, ht := by decide },
  { original := ⟨46797, by norm_num⟩, p := 570643, hp := Block46592.hp570643, r := 454239, t := 504925, hrt := by decide, hc1 := Block46592.hc1570643, hpExp := Block46592.hpExp570643, ht := by decide },
  { original := ⟨46798, by norm_num⟩, p := 570649, hp := Block46592.hp570649, r := 560079, t := 186682, hrt := by decide, hc1 := Block46592.hc1570649, hpExp := Block46592.hpExp570649, ht := by decide },
  { original := ⟨46799, by norm_num⟩, p := 570671, hp := Block46592.hp570671, r := 294551, t := 521521, hrt := by decide, hc1 := Block46592.hc1570671, hpExp := Block46592.hpExp570671, ht := by decide },
  { original := ⟨46800, by norm_num⟩, p := 570671, hp := Block46592.hp570671, r := 515837, t := 437571, hrt := by decide, hc1 := Block46592.hc1570671, hpExp := Block46592.hpExp570671, ht := by decide },
  { original := ⟨46801, by norm_num⟩, p := 570671, hp := Block46592.hp570671, r := 520041, t := 182250, hrt := by decide, hc1 := Block46592.hc1570671, hpExp := Block46592.hpExp570671, ht := by decide },
  { original := ⟨46802, by norm_num⟩, p := 570677, hp := Block46592.hp570677, r := 408239, t := 531992, hrt := by decide, hc1 := Block46592.hc1570677, hpExp := Block46592.hpExp570677, ht := by decide },
  { original := ⟨46803, by norm_num⟩, p := 570697, hp := Block46592.hp570697, r := 290592, t := 444503, hrt := by decide, hc1 := Block46592.hc1570697, hpExp := Block46592.hpExp570697, ht := by decide },
  { original := ⟨46804, by norm_num⟩, p := 570719, hp := Block46592.hp570719, r := 307720, t := 364661, hrt := by decide, hc1 := Block46592.hc1570719, hpExp := Block46592.hpExp570719, ht := by decide },
  { original := ⟨46805, by norm_num⟩, p := 570737, hp := Block46592.hp570737, r := 41921, t := 489764, hrt := by decide, hc1 := Block46592.hc1570737, hpExp := Block46592.hpExp570737, ht := by decide },
  { original := ⟨46806, by norm_num⟩, p := 570737, hp := Block46592.hp570737, r := 79910, t := 130449, hrt := by decide, hc1 := Block46592.hc1570737, hpExp := Block46592.hpExp570737, ht := by decide },
  { original := ⟨46807, by norm_num⟩, p := 570737, hp := Block46592.hp570737, r := 299421, t := 521261, hrt := by decide, hc1 := Block46592.hc1570737, hpExp := Block46592.hpExp570737, ht := by decide },
  { original := ⟨46808, by norm_num⟩, p := 570781, hp := Block46592.hp570781, r := 300925, t := 198744, hrt := by decide, hc1 := Block46592.hc1570781, hpExp := Block46592.hpExp570781, ht := by decide },
  { original := ⟨46809, by norm_num⟩, p := 570821, hp := Block46592.hp570821, r := 231707, t := 462016, hrt := by decide, hc1 := Block46592.hc1570821, hpExp := Block46592.hpExp570821, ht := by decide },
  { original := ⟨46810, by norm_num⟩, p := 570839, hp := Block46592.hp570839, r := 210733, t := 177827, hrt := by decide, hc1 := Block46592.hc1570839, hpExp := Block46592.hpExp570839, ht := by decide },
  { original := ⟨46811, by norm_num⟩, p := 570839, hp := Block46592.hp570839, r := 422665, t := 421750, hrt := by decide, hc1 := Block46592.hc1570839, hpExp := Block46592.hpExp570839, ht := by decide },
  { original := ⟨46812, by norm_num⟩, p := 570839, hp := Block46592.hp570839, r := 433278, t := 542101, hrt := by decide, hc1 := Block46592.hc1570839, hpExp := Block46592.hpExp570839, ht := by decide },
  { original := ⟨46813, by norm_num⟩, p := 570841, hp := Block46592.hp570841, r := 107540, t := 449181, hrt := by decide, hc1 := Block46592.hc1570841, hpExp := Block46592.hpExp570841, ht := by decide },
  { original := ⟨46814, by norm_num⟩, p := 570841, hp := Block46592.hp570841, r := 327452, t := 52147, hrt := by decide, hc1 := Block46592.hc1570841, hpExp := Block46592.hpExp570841, ht := by decide },
  { original := ⟨46815, by norm_num⟩, p := 570841, hp := Block46592.hp570841, r := 494080, t := 69513, hrt := by decide, hc1 := Block46592.hc1570841, hpExp := Block46592.hpExp570841, ht := by decide },
  { original := ⟨46816, by norm_num⟩, p := 570851, hp := Block46592.hp570851, r := 398910, t := 67137, hrt := by decide, hc1 := Block46592.hc1570851, hpExp := Block46592.hpExp570851, ht := by decide },
  { original := ⟨46817, by norm_num⟩, p := 570859, hp := Block46592.hp570859, r := 253786, t := 198500, hrt := by decide, hc1 := Block46592.hc1570859, hpExp := Block46592.hpExp570859, ht := by decide },
  { original := ⟨46818, by norm_num⟩, p := 570887, hp := Block46592.hp570887, r := 153972, t := 236562, hrt := by decide, hc1 := Block46592.hc1570887, hpExp := Block46592.hpExp570887, ht := by decide },
  { original := ⟨46819, by norm_num⟩, p := 570887, hp := Block46592.hp570887, r := 536997, t := 164204, hrt := by decide, hc1 := Block46592.hc1570887, hpExp := Block46592.hpExp570887, ht := by decide },
  { original := ⟨46820, by norm_num⟩, p := 570887, hp := Block46592.hp570887, r := 559460, t := 170121, hrt := by decide, hc1 := Block46592.hc1570887, hpExp := Block46592.hpExp570887, ht := by decide },
  { original := ⟨46821, by norm_num⟩, p := 570949, hp := Block46592.hp570949, r := 44068, t := 426286, hrt := by decide, hc1 := Block46592.hc1570949, hpExp := Block46592.hpExp570949, ht := by decide },
  { original := ⟨46822, by norm_num⟩, p := 570949, hp := Block46592.hp570949, r := 424518, t := 112489, hrt := by decide, hc1 := Block46592.hc1570949, hpExp := Block46592.hpExp570949, ht := by decide },
  { original := ⟨46823, by norm_num⟩, p := 570949, hp := Block46592.hp570949, r := 543206, t := 32174, hrt := by decide, hc1 := Block46592.hc1570949, hpExp := Block46592.hpExp570949, ht := by decide },
  { original := ⟨46824, by norm_num⟩, p := 570959, hp := Block46592.hp570959, r := 193460, t := 148318, hrt := by decide, hc1 := Block46592.hc1570959, hpExp := Block46592.hpExp570959, ht := by decide },
  { original := ⟨46825, by norm_num⟩, p := 570961, hp := Block46592.hp570961, r := 487191, t := 422900, hrt := by decide, hc1 := Block46592.hc1570961, hpExp := Block46592.hpExp570961, ht := by decide },
  { original := ⟨46826, by norm_num⟩, p := 570991, hp := Block46592.hp570991, r := 201248, t := 562106, hrt := by decide, hc1 := Block46592.hc1570991, hpExp := Block46592.hpExp570991, ht := by decide },
  { original := ⟨46827, by norm_num⟩, p := 570991, hp := Block46592.hp570991, r := 516443, t := 216875, hrt := by decide, hc1 := Block46592.hc1570991, hpExp := Block46592.hpExp570991, ht := by decide },
  { original := ⟨46828, by norm_num⟩, p := 570991, hp := Block46592.hp570991, r := 550318, t := 363001, hrt := by decide, hc1 := Block46592.hc1570991, hpExp := Block46592.hpExp570991, ht := by decide },
  { original := ⟨46829, by norm_num⟩, p := 571031, hp := Block46592.hp571031, r := 312496, t := 368841, hrt := by decide, hc1 := Block46592.hc1571031, hpExp := Block46592.hpExp571031, ht := by decide },
  { original := ⟨46830, by norm_num⟩, p := 571037, hp := Block46592.hp571037, r := 59643, t := 562490, hrt := by decide, hc1 := Block46592.hc1571037, hpExp := Block46592.hpExp571037, ht := by decide },
  { original := ⟨46831, by norm_num⟩, p := 571037, hp := Block46592.hp571037, r := 215114, t := 285452, hrt := by decide, hc1 := Block46592.hc1571037, hpExp := Block46592.hpExp571037, ht := by decide },
  { original := ⟨46832, by norm_num⟩, p := 571037, hp := Block46592.hp571037, r := 315324, t := 294132, hrt := by decide, hc1 := Block46592.hc1571037, hpExp := Block46592.hpExp571037, ht := by decide },
  { original := ⟨46833, by norm_num⟩, p := 571049, hp := Block46592.hp571049, r := 551192, t := 436126, hrt := by decide, hc1 := Block46592.hc1571049, hpExp := Block46592.hpExp571049, ht := by decide },
  { original := ⟨46834, by norm_num⟩, p := 571093, hp := Block46592.hp571093, r := 327715, t := 42579, hrt := by decide, hc1 := Block46592.hc1571093, hpExp := Block46592.hpExp571093, ht := by decide },
  { original := ⟨46835, by norm_num⟩, p := 571093, hp := Block46592.hp571093, r := 514610, t := 154447, hrt := by decide, hc1 := Block46592.hc1571093, hpExp := Block46592.hpExp571093, ht := by decide },
  { original := ⟨46836, by norm_num⟩, p := 571093, hp := Block46592.hp571093, r := 541506, t := 374067, hrt := by decide, hc1 := Block46592.hc1571093, hpExp := Block46592.hpExp571093, ht := by decide },
  { original := ⟨46837, by norm_num⟩, p := 571111, hp := Block46592.hp571111, r := 517477, t := 289498, hrt := by decide, hc1 := Block46592.hc1571111, hpExp := Block46592.hpExp571111, ht := by decide },
  { original := ⟨46838, by norm_num⟩, p := 571133, hp := Block46592.hp571133, r := 526402, t := 366456, hrt := by decide, hc1 := Block46592.hc1571133, hpExp := Block46592.hpExp571133, ht := by decide },
  { original := ⟨46839, by norm_num⟩, p := 571133, hp := Block46592.hp571133, r := 550290, t := 49233, hrt := by decide, hc1 := Block46592.hc1571133, hpExp := Block46592.hpExp571133, ht := by decide },
  { original := ⟨46840, by norm_num⟩, p := 571133, hp := Block46592.hp571133, r := 559909, t := 155444, hrt := by decide, hc1 := Block46592.hc1571133, hpExp := Block46592.hpExp571133, ht := by decide },
  { original := ⟨46841, by norm_num⟩, p := 571147, hp := Block46592.hp571147, r := 3861, t := 376848, hrt := by decide, hc1 := Block46592.hc1571147, hpExp := Block46592.hpExp571147, ht := by decide },
  { original := ⟨46842, by norm_num⟩, p := 571147, hp := Block46592.hp571147, r := 269498, t := 502768, hrt := by decide, hc1 := Block46592.hc1571147, hpExp := Block46592.hpExp571147, ht := by decide },
  { original := ⟨46843, by norm_num⟩, p := 571147, hp := Block46592.hp571147, r := 395437, t := 262678, hrt := by decide, hc1 := Block46592.hc1571147, hpExp := Block46592.hpExp571147, ht := by decide },
  { original := ⟨46844, by norm_num⟩, p := 571163, hp := Block46592.hp571163, r := 429095, t := 154226, hrt := by decide, hc1 := Block46592.hc1571163, hpExp := Block46592.hpExp571163, ht := by decide },
  { original := ⟨46845, by norm_num⟩, p := 571199, hp := Block46592.hp571199, r := 93571, t := 113429, hrt := by decide, hc1 := Block46592.hc1571199, hpExp := Block46592.hpExp571199, ht := by decide },
  { original := ⟨46846, by norm_num⟩, p := 571199, hp := Block46592.hp571199, r := 175121, t := 136359, hrt := by decide, hc1 := Block46592.hc1571199, hpExp := Block46592.hpExp571199, ht := by decide },
  { original := ⟨46847, by norm_num⟩, p := 571199, hp := Block46592.hp571199, r := 273763, t := 321411, hrt := by decide, hc1 := Block46592.hc1571199, hpExp := Block46592.hpExp571199, ht := by decide },
  { original := ⟨46848, by norm_num⟩, p := 571201, hp := Block46592.hp571201, r := 92200, t := 263672, hrt := by decide, hc1 := Block46592.hc1571201, hpExp := Block46592.hpExp571201, ht := by decide },
  { original := ⟨46849, by norm_num⟩, p := 571201, hp := Block46592.hp571201, r := 125968, t := 263384, hrt := by decide, hc1 := Block46592.hc1571201, hpExp := Block46592.hpExp571201, ht := by decide },
  { original := ⟨46850, by norm_num⟩, p := 571201, hp := Block46592.hp571201, r := 270496, t := 44145, hrt := by decide, hc1 := Block46592.hc1571201, hpExp := Block46592.hpExp571201, ht := by decide },
  { original := ⟨46851, by norm_num⟩, p := 571211, hp := Block46592.hp571211, r := 192958, t := 51215, hrt := by decide, hc1 := Block46592.hc1571211, hpExp := Block46592.hpExp571211, ht := by decide },
  { original := ⟨46852, by norm_num⟩, p := 571223, hp := Block46592.hp571223, r := 189636, t := 499179, hrt := by decide, hc1 := Block46592.hc1571223, hpExp := Block46592.hpExp571223, ht := by decide },
  { original := ⟨46853, by norm_num⟩, p := 571229, hp := Block46592.hp571229, r := 302390, t := 474335, hrt := by decide, hc1 := Block46592.hc1571229, hpExp := Block46592.hpExp571229, ht := by decide },
  { original := ⟨46854, by norm_num⟩, p := 571231, hp := Block46592.hp571231, r := 31660, t := 349963, hrt := by decide, hc1 := Block46592.hc1571231, hpExp := Block46592.hpExp571231, ht := by decide },
  { original := ⟨46855, by norm_num⟩, p := 571261, hp := Block46592.hp571261, r := 377385, t := 128058, hrt := by decide, hc1 := Block46592.hc1571261, hpExp := Block46592.hpExp571261, ht := by decide },
  { original := ⟨46856, by norm_num⟩, p := 571261, hp := Block46592.hp571261, r := 388587, t := 474559, hrt := by decide, hc1 := Block46592.hc1571261, hpExp := Block46592.hpExp571261, ht := by decide },
  { original := ⟨46857, by norm_num⟩, p := 571261, hp := Block46592.hp571261, r := 480520, t := 539905, hrt := by decide, hc1 := Block46592.hc1571261, hpExp := Block46592.hpExp571261, ht := by decide },
  { original := ⟨46858, by norm_num⟩, p := 571279, hp := Block46592.hp571279, r := 240259, t := 138397, hrt := by decide, hc1 := Block46592.hc1571279, hpExp := Block46592.hpExp571279, ht := by decide },
  { original := ⟨46859, by norm_num⟩, p := 571279, hp := Block46592.hp571279, r := 350852, t := 368802, hrt := by decide, hc1 := Block46592.hc1571279, hpExp := Block46592.hpExp571279, ht := by decide },
  { original := ⟨46860, by norm_num⟩, p := 571279, hp := Block46592.hp571279, r := 441534, t := 64080, hrt := by decide, hc1 := Block46592.hc1571279, hpExp := Block46592.hpExp571279, ht := by decide },
  { original := ⟨46861, by norm_num⟩, p := 571303, hp := Block46592.hp571303, r := 409473, t := 113161, hrt := by decide, hc1 := Block46592.hc1571303, hpExp := Block46592.hpExp571303, ht := by decide },
  { original := ⟨46862, by norm_num⟩, p := 571321, hp := Block46592.hp571321, r := 148556, t := 559361, hrt := by decide, hc1 := Block46592.hc1571321, hpExp := Block46592.hpExp571321, ht := by decide },
  { original := ⟨46863, by norm_num⟩, p := 571321, hp := Block46592.hp571321, r := 364685, t := 110957, hrt := by decide, hc1 := Block46592.hc1571321, hpExp := Block46592.hpExp571321, ht := by decide },
  { original := ⟨46864, by norm_num⟩, p := 571321, hp := Block46592.hp571321, r := 470186, t := 472324, hrt := by decide, hc1 := Block46592.hc1571321, hpExp := Block46592.hpExp571321, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime46592 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert46592 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert46592_original : CertSeq 46592 cert46592 := by intro i; fin_cases i <;> rfl

theorem cert46592_rawRoot (i : Fin 256) : rawEval (cert46592 i).p (cert46592 i).r = 0 := by
  exact cert_rawRoot (cert46592 i)

@[simp] theorem prime46592_absNorm (i : Fin 256) :
    (prime46592 i).asIdeal.absNorm = (cert46592 i).p := by
  simp [prime46592]

@[simp] theorem prime46592_inertiaDeg (i : Fin 256) :
    (prime46592 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime46592]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert46592_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert46592_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime46592_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime46592_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
