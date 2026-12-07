import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block58112
theorem hp723959 : Nat.Prime 723959 := by norm_num
theorem hc1723959 : (K28Cubic.c1 : ZMod 723959) ≠ 0 := by decide
theorem hpExp723959 : ¬ 723959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 723959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp723997 : Nat.Prime 723997 := by norm_num
theorem hc1723997 : (K28Cubic.c1 : ZMod 723997) ≠ 0 := by decide
theorem hpExp723997 : ¬ 723997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 723997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp724021 : Nat.Prime 724021 := by norm_num
theorem hc1724021 : (K28Cubic.c1 : ZMod 724021) ≠ 0 := by decide
theorem hpExp724021 : ¬ 724021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 724021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp724079 : Nat.Prime 724079 := by norm_num
theorem hc1724079 : (K28Cubic.c1 : ZMod 724079) ≠ 0 := by decide
theorem hpExp724079 : ¬ 724079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 724079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp724117 : Nat.Prime 724117 := by norm_num
theorem hc1724117 : (K28Cubic.c1 : ZMod 724117) ≠ 0 := by decide
theorem hpExp724117 : ¬ 724117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 724117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp724123 : Nat.Prime 724123 := by norm_num
theorem hc1724123 : (K28Cubic.c1 : ZMod 724123) ≠ 0 := by decide
theorem hpExp724123 : ¬ 724123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 724123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp724153 : Nat.Prime 724153 := by norm_num
theorem hc1724153 : (K28Cubic.c1 : ZMod 724153) ≠ 0 := by decide
theorem hpExp724153 : ¬ 724153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 724153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp724187 : Nat.Prime 724187 := by norm_num
theorem hc1724187 : (K28Cubic.c1 : ZMod 724187) ≠ 0 := by decide
theorem hpExp724187 : ¬ 724187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 724187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp724211 : Nat.Prime 724211 := by norm_num
theorem hc1724211 : (K28Cubic.c1 : ZMod 724211) ≠ 0 := by decide
theorem hpExp724211 : ¬ 724211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 724211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp724219 : Nat.Prime 724219 := by norm_num
theorem hc1724219 : (K28Cubic.c1 : ZMod 724219) ≠ 0 := by decide
theorem hpExp724219 : ¬ 724219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 724219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp724259 : Nat.Prime 724259 := by norm_num
theorem hc1724259 : (K28Cubic.c1 : ZMod 724259) ≠ 0 := by decide
theorem hpExp724259 : ¬ 724259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 724259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp724291 : Nat.Prime 724291 := by norm_num
theorem hc1724291 : (K28Cubic.c1 : ZMod 724291) ≠ 0 := by decide
theorem hpExp724291 : ¬ 724291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 724291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp724393 : Nat.Prime 724393 := by norm_num
theorem hc1724393 : (K28Cubic.c1 : ZMod 724393) ≠ 0 := by decide
theorem hpExp724393 : ¬ 724393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 724393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp724403 : Nat.Prime 724403 := by norm_num
theorem hc1724403 : (K28Cubic.c1 : ZMod 724403) ≠ 0 := by decide
theorem hpExp724403 : ¬ 724403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 724403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp724433 : Nat.Prime 724433 := by norm_num
theorem hc1724433 : (K28Cubic.c1 : ZMod 724433) ≠ 0 := by decide
theorem hpExp724433 : ¬ 724433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 724433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp724441 : Nat.Prime 724441 := by norm_num
theorem hc1724441 : (K28Cubic.c1 : ZMod 724441) ≠ 0 := by decide
theorem hpExp724441 : ¬ 724441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 724441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp724459 : Nat.Prime 724459 := by norm_num
theorem hc1724459 : (K28Cubic.c1 : ZMod 724459) ≠ 0 := by decide
theorem hpExp724459 : ¬ 724459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 724459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp724469 : Nat.Prime 724469 := by norm_num
theorem hc1724469 : (K28Cubic.c1 : ZMod 724469) ≠ 0 := by decide
theorem hpExp724469 : ¬ 724469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 724469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp724499 : Nat.Prime 724499 := by norm_num
theorem hc1724499 : (K28Cubic.c1 : ZMod 724499) ≠ 0 := by decide
theorem hpExp724499 : ¬ 724499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 724499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp724513 : Nat.Prime 724513 := by norm_num
theorem hc1724513 : (K28Cubic.c1 : ZMod 724513) ≠ 0 := by decide
theorem hpExp724513 : ¬ 724513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 724513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp724517 : Nat.Prime 724517 := by norm_num
theorem hc1724517 : (K28Cubic.c1 : ZMod 724517) ≠ 0 := by decide
theorem hpExp724517 : ¬ 724517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 724517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp724519 : Nat.Prime 724519 := by norm_num
theorem hc1724519 : (K28Cubic.c1 : ZMod 724519) ≠ 0 := by decide
theorem hpExp724519 : ¬ 724519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 724519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp724531 : Nat.Prime 724531 := by norm_num
theorem hc1724531 : (K28Cubic.c1 : ZMod 724531) ≠ 0 := by decide
theorem hpExp724531 : ¬ 724531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 724531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp724547 : Nat.Prime 724547 := by norm_num
theorem hc1724547 : (K28Cubic.c1 : ZMod 724547) ≠ 0 := by decide
theorem hpExp724547 : ¬ 724547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 724547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp724573 : Nat.Prime 724573 := by norm_num
theorem hc1724573 : (K28Cubic.c1 : ZMod 724573) ≠ 0 := by decide
theorem hpExp724573 : ¬ 724573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 724573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp724583 : Nat.Prime 724583 := by norm_num
theorem hc1724583 : (K28Cubic.c1 : ZMod 724583) ≠ 0 := by decide
theorem hpExp724583 : ¬ 724583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 724583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp724597 : Nat.Prime 724597 := by norm_num
theorem hc1724597 : (K28Cubic.c1 : ZMod 724597) ≠ 0 := by decide
theorem hpExp724597 : ¬ 724597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 724597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp724621 : Nat.Prime 724621 := by norm_num
theorem hc1724621 : (K28Cubic.c1 : ZMod 724621) ≠ 0 := by decide
theorem hpExp724621 : ¬ 724621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 724621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp724627 : Nat.Prime 724627 := by norm_num
theorem hc1724627 : (K28Cubic.c1 : ZMod 724627) ≠ 0 := by decide
theorem hpExp724627 : ¬ 724627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 724627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp724631 : Nat.Prime 724631 := by norm_num
theorem hc1724631 : (K28Cubic.c1 : ZMod 724631) ≠ 0 := by decide
theorem hpExp724631 : ¬ 724631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 724631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp724639 : Nat.Prime 724639 := by norm_num
theorem hc1724639 : (K28Cubic.c1 : ZMod 724639) ≠ 0 := by decide
theorem hpExp724639 : ¬ 724639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 724639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp724643 : Nat.Prime 724643 := by norm_num
theorem hc1724643 : (K28Cubic.c1 : ZMod 724643) ≠ 0 := by decide
theorem hpExp724643 : ¬ 724643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 724643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp724651 : Nat.Prime 724651 := by norm_num
theorem hc1724651 : (K28Cubic.c1 : ZMod 724651) ≠ 0 := by decide
theorem hpExp724651 : ¬ 724651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 724651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp724721 : Nat.Prime 724721 := by norm_num
theorem hc1724721 : (K28Cubic.c1 : ZMod 724721) ≠ 0 := by decide
theorem hpExp724721 : ¬ 724721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 724721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp724729 : Nat.Prime 724729 := by norm_num
theorem hc1724729 : (K28Cubic.c1 : ZMod 724729) ≠ 0 := by decide
theorem hpExp724729 : ¬ 724729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 724729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp724733 : Nat.Prime 724733 := by norm_num
theorem hc1724733 : (K28Cubic.c1 : ZMod 724733) ≠ 0 := by decide
theorem hpExp724733 : ¬ 724733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 724733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp724747 : Nat.Prime 724747 := by norm_num
theorem hc1724747 : (K28Cubic.c1 : ZMod 724747) ≠ 0 := by decide
theorem hpExp724747 : ¬ 724747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 724747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp724751 : Nat.Prime 724751 := by norm_num
theorem hc1724751 : (K28Cubic.c1 : ZMod 724751) ≠ 0 := by decide
theorem hpExp724751 : ¬ 724751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 724751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp724769 : Nat.Prime 724769 := by norm_num
theorem hc1724769 : (K28Cubic.c1 : ZMod 724769) ≠ 0 := by decide
theorem hpExp724769 : ¬ 724769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 724769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp724777 : Nat.Prime 724777 := by norm_num
theorem hc1724777 : (K28Cubic.c1 : ZMod 724777) ≠ 0 := by decide
theorem hpExp724777 : ¬ 724777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 724777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp724781 : Nat.Prime 724781 := by norm_num
theorem hc1724781 : (K28Cubic.c1 : ZMod 724781) ≠ 0 := by decide
theorem hpExp724781 : ¬ 724781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 724781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp724813 : Nat.Prime 724813 := by norm_num
theorem hc1724813 : (K28Cubic.c1 : ZMod 724813) ≠ 0 := by decide
theorem hpExp724813 : ¬ 724813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 724813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp724837 : Nat.Prime 724837 := by norm_num
theorem hc1724837 : (K28Cubic.c1 : ZMod 724837) ≠ 0 := by decide
theorem hpExp724837 : ¬ 724837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 724837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp724847 : Nat.Prime 724847 := by norm_num
theorem hc1724847 : (K28Cubic.c1 : ZMod 724847) ≠ 0 := by decide
theorem hpExp724847 : ¬ 724847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 724847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp724853 : Nat.Prime 724853 := by norm_num
theorem hc1724853 : (K28Cubic.c1 : ZMod 724853) ≠ 0 := by decide
theorem hpExp724853 : ¬ 724853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 724853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp724879 : Nat.Prime 724879 := by norm_num
theorem hc1724879 : (K28Cubic.c1 : ZMod 724879) ≠ 0 := by decide
theorem hpExp724879 : ¬ 724879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 724879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp724901 : Nat.Prime 724901 := by norm_num
theorem hc1724901 : (K28Cubic.c1 : ZMod 724901) ≠ 0 := by decide
theorem hpExp724901 : ¬ 724901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 724901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp724903 : Nat.Prime 724903 := by norm_num
theorem hc1724903 : (K28Cubic.c1 : ZMod 724903) ≠ 0 := by decide
theorem hpExp724903 : ¬ 724903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 724903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp724961 : Nat.Prime 724961 := by norm_num
theorem hc1724961 : (K28Cubic.c1 : ZMod 724961) ≠ 0 := by decide
theorem hpExp724961 : ¬ 724961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 724961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp724967 : Nat.Prime 724967 := by norm_num
theorem hc1724967 : (K28Cubic.c1 : ZMod 724967) ≠ 0 := by decide
theorem hpExp724967 : ¬ 724967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 724967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp724993 : Nat.Prime 724993 := by norm_num
theorem hc1724993 : (K28Cubic.c1 : ZMod 724993) ≠ 0 := by decide
theorem hpExp724993 : ¬ 724993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 724993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp725009 : Nat.Prime 725009 := by norm_num
theorem hc1725009 : (K28Cubic.c1 : ZMod 725009) ≠ 0 := by decide
theorem hpExp725009 : ¬ 725009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 725009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp725041 : Nat.Prime 725041 := by norm_num
theorem hc1725041 : (K28Cubic.c1 : ZMod 725041) ≠ 0 := by decide
theorem hpExp725041 : ¬ 725041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 725041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp725077 : Nat.Prime 725077 := by norm_num
theorem hc1725077 : (K28Cubic.c1 : ZMod 725077) ≠ 0 := by decide
theorem hpExp725077 : ¬ 725077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 725077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp725099 : Nat.Prime 725099 := by norm_num
theorem hc1725099 : (K28Cubic.c1 : ZMod 725099) ≠ 0 := by decide
theorem hpExp725099 : ¬ 725099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 725099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp725113 : Nat.Prime 725113 := by norm_num
theorem hc1725113 : (K28Cubic.c1 : ZMod 725113) ≠ 0 := by decide
theorem hpExp725113 : ¬ 725113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 725113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp725147 : Nat.Prime 725147 := by norm_num
theorem hc1725147 : (K28Cubic.c1 : ZMod 725147) ≠ 0 := by decide
theorem hpExp725147 : ¬ 725147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 725147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp725149 : Nat.Prime 725149 := by norm_num
theorem hc1725149 : (K28Cubic.c1 : ZMod 725149) ≠ 0 := by decide
theorem hpExp725149 : ¬ 725149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 725149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp725159 : Nat.Prime 725159 := by norm_num
theorem hc1725159 : (K28Cubic.c1 : ZMod 725159) ≠ 0 := by decide
theorem hpExp725159 : ¬ 725159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 725159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp725189 : Nat.Prime 725189 := by norm_num
theorem hc1725189 : (K28Cubic.c1 : ZMod 725189) ≠ 0 := by decide
theorem hpExp725189 : ¬ 725189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 725189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp725201 : Nat.Prime 725201 := by norm_num
theorem hc1725201 : (K28Cubic.c1 : ZMod 725201) ≠ 0 := by decide
theorem hpExp725201 : ¬ 725201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 725201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp725209 : Nat.Prime 725209 := by norm_num
theorem hc1725209 : (K28Cubic.c1 : ZMod 725209) ≠ 0 := by decide
theorem hpExp725209 : ¬ 725209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 725209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp725273 : Nat.Prime 725273 := by norm_num
theorem hc1725273 : (K28Cubic.c1 : ZMod 725273) ≠ 0 := by decide
theorem hpExp725273 : ¬ 725273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 725273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp725293 : Nat.Prime 725293 := by norm_num
theorem hc1725293 : (K28Cubic.c1 : ZMod 725293) ≠ 0 := by decide
theorem hpExp725293 : ¬ 725293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 725293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp725303 : Nat.Prime 725303 := by norm_num
theorem hc1725303 : (K28Cubic.c1 : ZMod 725303) ≠ 0 := by decide
theorem hpExp725303 : ¬ 725303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 725303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp725321 : Nat.Prime 725321 := by norm_num
theorem hc1725321 : (K28Cubic.c1 : ZMod 725321) ≠ 0 := by decide
theorem hpExp725321 : ¬ 725321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 725321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp725323 : Nat.Prime 725323 := by norm_num
theorem hc1725323 : (K28Cubic.c1 : ZMod 725323) ≠ 0 := by decide
theorem hpExp725323 : ¬ 725323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 725323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp725327 : Nat.Prime 725327 := by norm_num
theorem hc1725327 : (K28Cubic.c1 : ZMod 725327) ≠ 0 := by decide
theorem hpExp725327 : ¬ 725327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 725327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp725341 : Nat.Prime 725341 := by norm_num
theorem hc1725341 : (K28Cubic.c1 : ZMod 725341) ≠ 0 := by decide
theorem hpExp725341 : ¬ 725341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 725341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp725359 : Nat.Prime 725359 := by norm_num
theorem hc1725359 : (K28Cubic.c1 : ZMod 725359) ≠ 0 := by decide
theorem hpExp725359 : ¬ 725359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 725359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp725371 : Nat.Prime 725371 := by norm_num
theorem hc1725371 : (K28Cubic.c1 : ZMod 725371) ≠ 0 := by decide
theorem hpExp725371 : ¬ 725371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 725371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp725381 : Nat.Prime 725381 := by norm_num
theorem hc1725381 : (K28Cubic.c1 : ZMod 725381) ≠ 0 := by decide
theorem hpExp725381 : ¬ 725381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 725381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp725393 : Nat.Prime 725393 := by norm_num
theorem hc1725393 : (K28Cubic.c1 : ZMod 725393) ≠ 0 := by decide
theorem hpExp725393 : ¬ 725393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 725393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp725399 : Nat.Prime 725399 := by norm_num
theorem hc1725399 : (K28Cubic.c1 : ZMod 725399) ≠ 0 := by decide
theorem hpExp725399 : ¬ 725399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 725399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp725447 : Nat.Prime 725447 := by norm_num
theorem hc1725447 : (K28Cubic.c1 : ZMod 725447) ≠ 0 := by decide
theorem hpExp725447 : ¬ 725447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 725447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp725507 : Nat.Prime 725507 := by norm_num
theorem hc1725507 : (K28Cubic.c1 : ZMod 725507) ≠ 0 := by decide
theorem hpExp725507 : ¬ 725507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 725507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp725519 : Nat.Prime 725519 := by norm_num
theorem hc1725519 : (K28Cubic.c1 : ZMod 725519) ≠ 0 := by decide
theorem hpExp725519 : ¬ 725519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 725519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp725537 : Nat.Prime 725537 := by norm_num
theorem hc1725537 : (K28Cubic.c1 : ZMod 725537) ≠ 0 := by decide
theorem hpExp725537 : ¬ 725537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 725537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp725579 : Nat.Prime 725579 := by norm_num
theorem hc1725579 : (K28Cubic.c1 : ZMod 725579) ≠ 0 := by decide
theorem hpExp725579 : ¬ 725579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 725579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp725587 : Nat.Prime 725587 := by norm_num
theorem hc1725587 : (K28Cubic.c1 : ZMod 725587) ≠ 0 := by decide
theorem hpExp725587 : ¬ 725587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 725587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp725597 : Nat.Prime 725597 := by norm_num
theorem hc1725597 : (K28Cubic.c1 : ZMod 725597) ≠ 0 := by decide
theorem hpExp725597 : ¬ 725597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 725597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp725603 : Nat.Prime 725603 := by norm_num
theorem hc1725603 : (K28Cubic.c1 : ZMod 725603) ≠ 0 := by decide
theorem hpExp725603 : ¬ 725603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 725603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp725639 : Nat.Prime 725639 := by norm_num
theorem hc1725639 : (K28Cubic.c1 : ZMod 725639) ≠ 0 := by decide
theorem hpExp725639 : ¬ 725639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 725639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp725653 : Nat.Prime 725653 := by norm_num
theorem hc1725653 : (K28Cubic.c1 : ZMod 725653) ≠ 0 := by decide
theorem hpExp725653 : ¬ 725653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 725653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp725663 : Nat.Prime 725663 := by norm_num
theorem hc1725663 : (K28Cubic.c1 : ZMod 725663) ≠ 0 := by decide
theorem hpExp725663 : ¬ 725663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 725663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp725723 : Nat.Prime 725723 := by norm_num
theorem hc1725723 : (K28Cubic.c1 : ZMod 725723) ≠ 0 := by decide
theorem hpExp725723 : ¬ 725723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 725723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp725731 : Nat.Prime 725731 := by norm_num
theorem hc1725731 : (K28Cubic.c1 : ZMod 725731) ≠ 0 := by decide
theorem hpExp725731 : ¬ 725731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 725731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp725737 : Nat.Prime 725737 := by norm_num
theorem hc1725737 : (K28Cubic.c1 : ZMod 725737) ≠ 0 := by decide
theorem hpExp725737 : ¬ 725737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 725737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp725749 : Nat.Prime 725749 := by norm_num
theorem hc1725749 : (K28Cubic.c1 : ZMod 725749) ≠ 0 := by decide
theorem hpExp725749 : ¬ 725749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 725749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp725789 : Nat.Prime 725789 := by norm_num
theorem hc1725789 : (K28Cubic.c1 : ZMod 725789) ≠ 0 := by decide
theorem hpExp725789 : ¬ 725789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 725789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp725801 : Nat.Prime 725801 := by norm_num
theorem hc1725801 : (K28Cubic.c1 : ZMod 725801) ≠ 0 := by decide
theorem hpExp725801 : ¬ 725801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 725801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp725807 : Nat.Prime 725807 := by norm_num
theorem hc1725807 : (K28Cubic.c1 : ZMod 725807) ≠ 0 := by decide
theorem hpExp725807 : ¬ 725807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 725807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp725827 : Nat.Prime 725827 := by norm_num
theorem hc1725827 : (K28Cubic.c1 : ZMod 725827) ≠ 0 := by decide
theorem hpExp725827 : ¬ 725827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 725827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp725861 : Nat.Prime 725861 := by norm_num
theorem hc1725861 : (K28Cubic.c1 : ZMod 725861) ≠ 0 := by decide
theorem hpExp725861 : ¬ 725861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 725861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp725863 : Nat.Prime 725863 := by norm_num
theorem hc1725863 : (K28Cubic.c1 : ZMod 725863) ≠ 0 := by decide
theorem hpExp725863 : ¬ 725863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 725863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp725867 : Nat.Prime 725867 := by norm_num
theorem hc1725867 : (K28Cubic.c1 : ZMod 725867) ≠ 0 := by decide
theorem hpExp725867 : ¬ 725867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 725867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp725891 : Nat.Prime 725891 := by norm_num
theorem hc1725891 : (K28Cubic.c1 : ZMod 725891) ≠ 0 := by decide
theorem hpExp725891 : ¬ 725891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 725891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp725897 : Nat.Prime 725897 := by norm_num
theorem hc1725897 : (K28Cubic.c1 : ZMod 725897) ≠ 0 := by decide
theorem hpExp725897 : ¬ 725897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 725897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp725909 : Nat.Prime 725909 := by norm_num
theorem hc1725909 : (K28Cubic.c1 : ZMod 725909) ≠ 0 := by decide
theorem hpExp725909 : ¬ 725909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 725909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp725929 : Nat.Prime 725929 := by norm_num
theorem hc1725929 : (K28Cubic.c1 : ZMod 725929) ≠ 0 := by decide
theorem hpExp725929 : ¬ 725929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 725929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp725939 : Nat.Prime 725939 := by norm_num
theorem hc1725939 : (K28Cubic.c1 : ZMod 725939) ≠ 0 := by decide
theorem hpExp725939 : ¬ 725939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 725939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp725953 : Nat.Prime 725953 := by norm_num
theorem hc1725953 : (K28Cubic.c1 : ZMod 725953) ≠ 0 := by decide
theorem hpExp725953 : ¬ 725953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 725953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp725993 : Nat.Prime 725993 := by norm_num
theorem hc1725993 : (K28Cubic.c1 : ZMod 725993) ≠ 0 := by decide
theorem hpExp725993 : ¬ 725993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 725993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp726007 : Nat.Prime 726007 := by norm_num
theorem hc1726007 : (K28Cubic.c1 : ZMod 726007) ≠ 0 := by decide
theorem hpExp726007 : ¬ 726007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 726007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp726013 : Nat.Prime 726013 := by norm_num
theorem hc1726013 : (K28Cubic.c1 : ZMod 726013) ≠ 0 := by decide
theorem hpExp726013 : ¬ 726013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 726013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp726043 : Nat.Prime 726043 := by norm_num
theorem hc1726043 : (K28Cubic.c1 : ZMod 726043) ≠ 0 := by decide
theorem hpExp726043 : ¬ 726043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 726043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp726091 : Nat.Prime 726091 := by norm_num
theorem hc1726091 : (K28Cubic.c1 : ZMod 726091) ≠ 0 := by decide
theorem hpExp726091 : ¬ 726091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 726091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp726101 : Nat.Prime 726101 := by norm_num
theorem hc1726101 : (K28Cubic.c1 : ZMod 726101) ≠ 0 := by decide
theorem hpExp726101 : ¬ 726101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 726101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp726149 : Nat.Prime 726149 := by norm_num
theorem hc1726149 : (K28Cubic.c1 : ZMod 726149) ≠ 0 := by decide
theorem hpExp726149 : ¬ 726149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 726149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp726181 : Nat.Prime 726181 := by norm_num
theorem hc1726181 : (K28Cubic.c1 : ZMod 726181) ≠ 0 := by decide
theorem hpExp726181 : ¬ 726181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 726181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp726221 : Nat.Prime 726221 := by norm_num
theorem hc1726221 : (K28Cubic.c1 : ZMod 726221) ≠ 0 := by decide
theorem hpExp726221 : ¬ 726221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 726221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp726287 : Nat.Prime 726287 := by norm_num
theorem hc1726287 : (K28Cubic.c1 : ZMod 726287) ≠ 0 := by decide
theorem hpExp726287 : ¬ 726287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 726287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp726289 : Nat.Prime 726289 := by norm_num
theorem hc1726289 : (K28Cubic.c1 : ZMod 726289) ≠ 0 := by decide
theorem hpExp726289 : ¬ 726289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 726289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp726307 : Nat.Prime 726307 := by norm_num
theorem hc1726307 : (K28Cubic.c1 : ZMod 726307) ≠ 0 := by decide
theorem hpExp726307 : ¬ 726307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 726307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp726331 : Nat.Prime 726331 := by norm_num
theorem hc1726331 : (K28Cubic.c1 : ZMod 726331) ≠ 0 := by decide
theorem hpExp726331 : ¬ 726331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 726331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp726367 : Nat.Prime 726367 := by norm_num
theorem hc1726367 : (K28Cubic.c1 : ZMod 726367) ≠ 0 := by decide
theorem hpExp726367 : ¬ 726367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 726367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp726371 : Nat.Prime 726371 := by norm_num
theorem hc1726371 : (K28Cubic.c1 : ZMod 726371) ≠ 0 := by decide
theorem hpExp726371 : ¬ 726371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 726371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp726377 : Nat.Prime 726377 := by norm_num
theorem hc1726377 : (K28Cubic.c1 : ZMod 726377) ≠ 0 := by decide
theorem hpExp726377 : ¬ 726377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 726377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp726379 : Nat.Prime 726379 := by norm_num
theorem hc1726379 : (K28Cubic.c1 : ZMod 726379) ≠ 0 := by decide
theorem hpExp726379 : ¬ 726379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 726379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp726391 : Nat.Prime 726391 := by norm_num
theorem hc1726391 : (K28Cubic.c1 : ZMod 726391) ≠ 0 := by decide
theorem hpExp726391 : ¬ 726391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 726391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp726469 : Nat.Prime 726469 := by norm_num
theorem hc1726469 : (K28Cubic.c1 : ZMod 726469) ≠ 0 := by decide
theorem hpExp726469 : ¬ 726469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 726469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp726497 : Nat.Prime 726497 := by norm_num
theorem hc1726497 : (K28Cubic.c1 : ZMod 726497) ≠ 0 := by decide
theorem hpExp726497 : ¬ 726497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 726497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp726521 : Nat.Prime 726521 := by norm_num
theorem hc1726521 : (K28Cubic.c1 : ZMod 726521) ≠ 0 := by decide
theorem hpExp726521 : ¬ 726521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 726521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp726527 : Nat.Prime 726527 := by norm_num
theorem hc1726527 : (K28Cubic.c1 : ZMod 726527) ≠ 0 := by decide
theorem hpExp726527 : ¬ 726527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 726527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp726533 : Nat.Prime 726533 := by norm_num
theorem hc1726533 : (K28Cubic.c1 : ZMod 726533) ≠ 0 := by decide
theorem hpExp726533 : ¬ 726533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 726533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp726589 : Nat.Prime 726589 := by norm_num
theorem hc1726589 : (K28Cubic.c1 : ZMod 726589) ≠ 0 := by decide
theorem hpExp726589 : ¬ 726589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 726589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp726599 : Nat.Prime 726599 := by norm_num
theorem hc1726599 : (K28Cubic.c1 : ZMod 726599) ≠ 0 := by decide
theorem hpExp726599 : ¬ 726599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 726599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp726601 : Nat.Prime 726601 := by norm_num
theorem hc1726601 : (K28Cubic.c1 : ZMod 726601) ≠ 0 := by decide
theorem hpExp726601 : ¬ 726601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 726601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp726619 : Nat.Prime 726619 := by norm_num
theorem hc1726619 : (K28Cubic.c1 : ZMod 726619) ≠ 0 := by decide
theorem hpExp726619 : ¬ 726619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 726619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp726659 : Nat.Prime 726659 := by norm_num
theorem hc1726659 : (K28Cubic.c1 : ZMod 726659) ≠ 0 := by decide
theorem hpExp726659 : ¬ 726659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 726659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp726679 : Nat.Prime 726679 := by norm_num
theorem hc1726679 : (K28Cubic.c1 : ZMod 726679) ≠ 0 := by decide
theorem hpExp726679 : ¬ 726679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 726679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp726701 : Nat.Prime 726701 := by norm_num
theorem hc1726701 : (K28Cubic.c1 : ZMod 726701) ≠ 0 := by decide
theorem hpExp726701 : ¬ 726701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 726701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp726707 : Nat.Prime 726707 := by norm_num
theorem hc1726707 : (K28Cubic.c1 : ZMod 726707) ≠ 0 := by decide
theorem hpExp726707 : ¬ 726707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 726707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp726751 : Nat.Prime 726751 := by norm_num
theorem hc1726751 : (K28Cubic.c1 : ZMod 726751) ≠ 0 := by decide
theorem hpExp726751 : ¬ 726751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 726751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp726779 : Nat.Prime 726779 := by norm_num
theorem hc1726779 : (K28Cubic.c1 : ZMod 726779) ≠ 0 := by decide
theorem hpExp726779 : ¬ 726779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 726779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp726787 : Nat.Prime 726787 := by norm_num
theorem hc1726787 : (K28Cubic.c1 : ZMod 726787) ≠ 0 := by decide
theorem hpExp726787 : ¬ 726787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 726787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp726809 : Nat.Prime 726809 := by norm_num
theorem hc1726809 : (K28Cubic.c1 : ZMod 726809) ≠ 0 := by decide
theorem hpExp726809 : ¬ 726809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 726809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp726811 : Nat.Prime 726811 := by norm_num
theorem hc1726811 : (K28Cubic.c1 : ZMod 726811) ≠ 0 := by decide
theorem hpExp726811 : ¬ 726811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 726811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp726839 : Nat.Prime 726839 := by norm_num
theorem hc1726839 : (K28Cubic.c1 : ZMod 726839) ≠ 0 := by decide
theorem hpExp726839 : ¬ 726839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 726839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp726853 : Nat.Prime 726853 := by norm_num
theorem hc1726853 : (K28Cubic.c1 : ZMod 726853) ≠ 0 := by decide
theorem hpExp726853 : ¬ 726853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 726853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp726893 : Nat.Prime 726893 := by norm_num
theorem hc1726893 : (K28Cubic.c1 : ZMod 726893) ≠ 0 := by decide
theorem hpExp726893 : ¬ 726893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 726893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp726899 : Nat.Prime 726899 := by norm_num
theorem hc1726899 : (K28Cubic.c1 : ZMod 726899) ≠ 0 := by decide
theorem hpExp726899 : ¬ 726899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 726899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp726911 : Nat.Prime 726911 := by norm_num
theorem hc1726911 : (K28Cubic.c1 : ZMod 726911) ≠ 0 := by decide
theorem hpExp726911 : ¬ 726911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 726911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp726917 : Nat.Prime 726917 := by norm_num
theorem hc1726917 : (K28Cubic.c1 : ZMod 726917) ≠ 0 := by decide
theorem hpExp726917 : ¬ 726917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 726917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp726923 : Nat.Prime 726923 := by norm_num
theorem hc1726923 : (K28Cubic.c1 : ZMod 726923) ≠ 0 := by decide
theorem hpExp726923 : ¬ 726923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 726923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp726983 : Nat.Prime 726983 := by norm_num
theorem hc1726983 : (K28Cubic.c1 : ZMod 726983) ≠ 0 := by decide
theorem hpExp726983 : ¬ 726983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 726983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp726991 : Nat.Prime 726991 := by norm_num
theorem hc1726991 : (K28Cubic.c1 : ZMod 726991) ≠ 0 := by decide
theorem hpExp726991 : ¬ 726991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 726991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp727009 : Nat.Prime 727009 := by norm_num
theorem hc1727009 : (K28Cubic.c1 : ZMod 727009) ≠ 0 := by decide
theorem hpExp727009 : ¬ 727009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 727009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp727019 : Nat.Prime 727019 := by norm_num
theorem hc1727019 : (K28Cubic.c1 : ZMod 727019) ≠ 0 := by decide
theorem hpExp727019 : ¬ 727019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 727019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp727021 : Nat.Prime 727021 := by norm_num
theorem hc1727021 : (K28Cubic.c1 : ZMod 727021) ≠ 0 := by decide
theorem hpExp727021 : ¬ 727021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 727021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp727049 : Nat.Prime 727049 := by norm_num
theorem hc1727049 : (K28Cubic.c1 : ZMod 727049) ≠ 0 := by decide
theorem hpExp727049 : ¬ 727049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 727049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp727061 : Nat.Prime 727061 := by norm_num
theorem hc1727061 : (K28Cubic.c1 : ZMod 727061) ≠ 0 := by decide
theorem hpExp727061 : ¬ 727061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 727061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp727123 : Nat.Prime 727123 := by norm_num
theorem hc1727123 : (K28Cubic.c1 : ZMod 727123) ≠ 0 := by decide
theorem hpExp727123 : ¬ 727123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 727123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp727157 : Nat.Prime 727157 := by norm_num
theorem hc1727157 : (K28Cubic.c1 : ZMod 727157) ≠ 0 := by decide
theorem hpExp727157 : ¬ 727157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 727157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp727159 : Nat.Prime 727159 := by norm_num
theorem hc1727159 : (K28Cubic.c1 : ZMod 727159) ≠ 0 := by decide
theorem hpExp727159 : ¬ 727159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 727159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp727183 : Nat.Prime 727183 := by norm_num
theorem hc1727183 : (K28Cubic.c1 : ZMod 727183) ≠ 0 := by decide
theorem hpExp727183 : ¬ 727183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 727183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp727189 : Nat.Prime 727189 := by norm_num
theorem hc1727189 : (K28Cubic.c1 : ZMod 727189) ≠ 0 := by decide
theorem hpExp727189 : ¬ 727189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 727189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp727201 : Nat.Prime 727201 := by norm_num
theorem hc1727201 : (K28Cubic.c1 : ZMod 727201) ≠ 0 := by decide
theorem hpExp727201 : ¬ 727201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 727201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp727211 : Nat.Prime 727211 := by norm_num
theorem hc1727211 : (K28Cubic.c1 : ZMod 727211) ≠ 0 := by decide
theorem hpExp727211 : ¬ 727211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 727211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp727241 : Nat.Prime 727241 := by norm_num
theorem hc1727241 : (K28Cubic.c1 : ZMod 727241) ≠ 0 := by decide
theorem hpExp727241 : ¬ 727241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 727241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp727249 : Nat.Prime 727249 := by norm_num
theorem hc1727249 : (K28Cubic.c1 : ZMod 727249) ≠ 0 := by decide
theorem hpExp727249 : ¬ 727249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 727249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp727261 : Nat.Prime 727261 := by norm_num
theorem hc1727261 : (K28Cubic.c1 : ZMod 727261) ≠ 0 := by decide
theorem hpExp727261 : ¬ 727261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 727261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp727267 : Nat.Prime 727267 := by norm_num
theorem hc1727267 : (K28Cubic.c1 : ZMod 727267) ≠ 0 := by decide
theorem hpExp727267 : ¬ 727267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 727267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp727289 : Nat.Prime 727289 := by norm_num
theorem hc1727289 : (K28Cubic.c1 : ZMod 727289) ≠ 0 := by decide
theorem hpExp727289 : ¬ 727289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 727289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp727297 : Nat.Prime 727297 := by norm_num
theorem hc1727297 : (K28Cubic.c1 : ZMod 727297) ≠ 0 := by decide
theorem hpExp727297 : ¬ 727297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 727297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp727313 : Nat.Prime 727313 := by norm_num
theorem hc1727313 : (K28Cubic.c1 : ZMod 727313) ≠ 0 := by decide
theorem hpExp727313 : ¬ 727313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 727313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp727327 : Nat.Prime 727327 := by norm_num
theorem hc1727327 : (K28Cubic.c1 : ZMod 727327) ≠ 0 := by decide
theorem hpExp727327 : ¬ 727327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 727327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp727343 : Nat.Prime 727343 := by norm_num
theorem hc1727343 : (K28Cubic.c1 : ZMod 727343) ≠ 0 := by decide
theorem hpExp727343 : ¬ 727343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 727343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block58112

/-- Raw-root certificates 58112 through 58367; original columns are stored explicitly. -/
def cert58112 : Fin 256 → RootCert := ![
  { original := ⟨58129, by norm_num⟩, p := 723959, hp := Block58112.hp723959, r := 139557, t := 501950, hrt := by decide, hc1 := Block58112.hc1723959, hpExp := Block58112.hpExp723959, ht := by decide },
  { original := ⟨58130, by norm_num⟩, p := 723997, hp := Block58112.hp723997, r := 145310, t := 622992, hrt := by decide, hc1 := Block58112.hc1723997, hpExp := Block58112.hpExp723997, ht := by decide },
  { original := ⟨58131, by norm_num⟩, p := 724021, hp := Block58112.hp724021, r := 43913, t := 384113, hrt := by decide, hc1 := Block58112.hc1724021, hpExp := Block58112.hpExp724021, ht := by decide },
  { original := ⟨58132, by norm_num⟩, p := 724021, hp := Block58112.hp724021, r := 285916, t := 224865, hrt := by decide, hc1 := Block58112.hc1724021, hpExp := Block58112.hpExp724021, ht := by decide },
  { original := ⟨58133, by norm_num⟩, p := 724021, hp := Block58112.hp724021, r := 602870, t := 115043, hrt := by decide, hc1 := Block58112.hc1724021, hpExp := Block58112.hpExp724021, ht := by decide },
  { original := ⟨58134, by norm_num⟩, p := 724079, hp := Block58112.hp724079, r := 217418, t := 484048, hrt := by decide, hc1 := Block58112.hc1724079, hpExp := Block58112.hpExp724079, ht := by decide },
  { original := ⟨58135, by norm_num⟩, p := 724117, hp := Block58112.hp724117, r := 567300, t := 369671, hrt := by decide, hc1 := Block58112.hc1724117, hpExp := Block58112.hpExp724117, ht := by decide },
  { original := ⟨58136, by norm_num⟩, p := 724123, hp := Block58112.hp724123, r := 418301, t := 313144, hrt := by decide, hc1 := Block58112.hc1724123, hpExp := Block58112.hpExp724123, ht := by decide },
  { original := ⟨58137, by norm_num⟩, p := 724153, hp := Block58112.hp724153, r := 103502, t := 712571, hrt := by decide, hc1 := Block58112.hc1724153, hpExp := Block58112.hpExp724153, ht := by decide },
  { original := ⟨58138, by norm_num⟩, p := 724153, hp := Block58112.hp724153, r := 463807, t := 149026, hrt := by decide, hc1 := Block58112.hc1724153, hpExp := Block58112.hpExp724153, ht := by decide },
  { original := ⟨58139, by norm_num⟩, p := 724153, hp := Block58112.hp724153, r := 582334, t := 586709, hrt := by decide, hc1 := Block58112.hc1724153, hpExp := Block58112.hpExp724153, ht := by decide },
  { original := ⟨58140, by norm_num⟩, p := 724187, hp := Block58112.hp724187, r := 530524, t := 630115, hrt := by decide, hc1 := Block58112.hc1724187, hpExp := Block58112.hpExp724187, ht := by decide },
  { original := ⟨58141, by norm_num⟩, p := 724211, hp := Block58112.hp724211, r := 408696, t := 339354, hrt := by decide, hc1 := Block58112.hc1724211, hpExp := Block58112.hpExp724211, ht := by decide },
  { original := ⟨58142, by norm_num⟩, p := 724219, hp := Block58112.hp724219, r := 172832, t := 86898, hrt := by decide, hc1 := Block58112.hc1724219, hpExp := Block58112.hpExp724219, ht := by decide },
  { original := ⟨58143, by norm_num⟩, p := 724219, hp := Block58112.hp724219, r := 211288, t := 591623, hrt := by decide, hc1 := Block58112.hc1724219, hpExp := Block58112.hpExp724219, ht := by decide },
  { original := ⟨58144, by norm_num⟩, p := 724219, hp := Block58112.hp724219, r := 544519, t := 45698, hrt := by decide, hc1 := Block58112.hc1724219, hpExp := Block58112.hpExp724219, ht := by decide },
  { original := ⟨58145, by norm_num⟩, p := 724259, hp := Block58112.hp724259, r := 509390, t := 253668, hrt := by decide, hc1 := Block58112.hc1724259, hpExp := Block58112.hpExp724259, ht := by decide },
  { original := ⟨58146, by norm_num⟩, p := 724291, hp := Block58112.hp724291, r := 468961, t := 696065, hrt := by decide, hc1 := Block58112.hc1724291, hpExp := Block58112.hpExp724291, ht := by decide },
  { original := ⟨58147, by norm_num⟩, p := 724291, hp := Block58112.hp724291, r := 631053, t := 546951, hrt := by decide, hc1 := Block58112.hc1724291, hpExp := Block58112.hpExp724291, ht := by decide },
  { original := ⟨58148, by norm_num⟩, p := 724291, hp := Block58112.hp724291, r := 683152, t := 205566, hrt := by decide, hc1 := Block58112.hc1724291, hpExp := Block58112.hpExp724291, ht := by decide },
  { original := ⟨58149, by norm_num⟩, p := 724393, hp := Block58112.hp724393, r := 683636, t := 541033, hrt := by decide, hc1 := Block58112.hc1724393, hpExp := Block58112.hpExp724393, ht := by decide },
  { original := ⟨58150, by norm_num⟩, p := 724403, hp := Block58112.hp724403, r := 164927, t := 502112, hrt := by decide, hc1 := Block58112.hc1724403, hpExp := Block58112.hpExp724403, ht := by decide },
  { original := ⟨58151, by norm_num⟩, p := 724433, hp := Block58112.hp724433, r := 639435, t := 550059, hrt := by decide, hc1 := Block58112.hc1724433, hpExp := Block58112.hpExp724433, ht := by decide },
  { original := ⟨58152, by norm_num⟩, p := 724441, hp := Block58112.hp724441, r := 467467, t := 43930, hrt := by decide, hc1 := Block58112.hc1724441, hpExp := Block58112.hpExp724441, ht := by decide },
  { original := ⟨58153, by norm_num⟩, p := 724459, hp := Block58112.hp724459, r := 50365, t := 59423, hrt := by decide, hc1 := Block58112.hc1724459, hpExp := Block58112.hpExp724459, ht := by decide },
  { original := ⟨58154, by norm_num⟩, p := 724459, hp := Block58112.hp724459, r := 419484, t := 171748, hrt := by decide, hc1 := Block58112.hc1724459, hpExp := Block58112.hpExp724459, ht := by decide },
  { original := ⟨58155, by norm_num⟩, p := 724459, hp := Block58112.hp724459, r := 522600, t := 493288, hrt := by decide, hc1 := Block58112.hc1724459, hpExp := Block58112.hpExp724459, ht := by decide },
  { original := ⟨58156, by norm_num⟩, p := 724469, hp := Block58112.hp724469, r := 28310, t := 88568, hrt := by decide, hc1 := Block58112.hc1724469, hpExp := Block58112.hpExp724469, ht := by decide },
  { original := ⟨58157, by norm_num⟩, p := 724469, hp := Block58112.hp724469, r := 103504, t := 585761, hrt := by decide, hc1 := Block58112.hc1724469, hpExp := Block58112.hpExp724469, ht := by decide },
  { original := ⟨58158, by norm_num⟩, p := 724469, hp := Block58112.hp724469, r := 275046, t := 50140, hrt := by decide, hc1 := Block58112.hc1724469, hpExp := Block58112.hpExp724469, ht := by decide },
  { original := ⟨58159, by norm_num⟩, p := 724499, hp := Block58112.hp724499, r := 119012, t := 457, hrt := by decide, hc1 := Block58112.hc1724499, hpExp := Block58112.hpExp724499, ht := by decide },
  { original := ⟨58160, by norm_num⟩, p := 724513, hp := Block58112.hp724513, r := 267584, t := 65722, hrt := by decide, hc1 := Block58112.hc1724513, hpExp := Block58112.hpExp724513, ht := by decide },
  { original := ⟨58161, by norm_num⟩, p := 724513, hp := Block58112.hp724513, r := 518848, t := 490173, hrt := by decide, hc1 := Block58112.hc1724513, hpExp := Block58112.hpExp724513, ht := by decide },
  { original := ⟨58162, by norm_num⟩, p := 724513, hp := Block58112.hp724513, r := 574041, t := 168618, hrt := by decide, hc1 := Block58112.hc1724513, hpExp := Block58112.hpExp724513, ht := by decide },
  { original := ⟨58163, by norm_num⟩, p := 724517, hp := Block58112.hp724517, r := 433300, t := 284313, hrt := by decide, hc1 := Block58112.hc1724517, hpExp := Block58112.hpExp724517, ht := by decide },
  { original := ⟨58164, by norm_num⟩, p := 724519, hp := Block58112.hp724519, r := 330973, t := 610648, hrt := by decide, hc1 := Block58112.hc1724519, hpExp := Block58112.hpExp724519, ht := by decide },
  { original := ⟨58165, by norm_num⟩, p := 724531, hp := Block58112.hp724531, r := 580214, t := 20096, hrt := by decide, hc1 := Block58112.hc1724531, hpExp := Block58112.hpExp724531, ht := by decide },
  { original := ⟨58166, by norm_num⟩, p := 724547, hp := Block58112.hp724547, r := 588336, t := 95510, hrt := by decide, hc1 := Block58112.hc1724547, hpExp := Block58112.hpExp724547, ht := by decide },
  { original := ⟨58167, by norm_num⟩, p := 724573, hp := Block58112.hp724573, r := 626750, t := 680412, hrt := by decide, hc1 := Block58112.hc1724573, hpExp := Block58112.hpExp724573, ht := by decide },
  { original := ⟨58168, by norm_num⟩, p := 724583, hp := Block58112.hp724583, r := 368965, t := 242224, hrt := by decide, hc1 := Block58112.hc1724583, hpExp := Block58112.hpExp724583, ht := by decide },
  { original := ⟨58169, by norm_num⟩, p := 724597, hp := Block58112.hp724597, r := 174711, t := 349696, hrt := by decide, hc1 := Block58112.hc1724597, hpExp := Block58112.hpExp724597, ht := by decide },
  { original := ⟨58170, by norm_num⟩, p := 724621, hp := Block58112.hp724621, r := 170299, t := 709533, hrt := by decide, hc1 := Block58112.hc1724621, hpExp := Block58112.hpExp724621, ht := by decide },
  { original := ⟨58171, by norm_num⟩, p := 724621, hp := Block58112.hp724621, r := 275259, t := 489291, hrt := by decide, hc1 := Block58112.hc1724621, hpExp := Block58112.hpExp724621, ht := by decide },
  { original := ⟨58172, by norm_num⟩, p := 724621, hp := Block58112.hp724621, r := 479780, t := 250418, hrt := by decide, hc1 := Block58112.hc1724621, hpExp := Block58112.hpExp724621, ht := by decide },
  { original := ⟨58173, by norm_num⟩, p := 724627, hp := Block58112.hp724627, r := 96047, t := 413856, hrt := by decide, hc1 := Block58112.hc1724627, hpExp := Block58112.hpExp724627, ht := by decide },
  { original := ⟨58174, by norm_num⟩, p := 724631, hp := Block58112.hp724631, r := 87033, t := 321716, hrt := by decide, hc1 := Block58112.hc1724631, hpExp := Block58112.hpExp724631, ht := by decide },
  { original := ⟨58175, by norm_num⟩, p := 724639, hp := Block58112.hp724639, r := 112277, t := 260595, hrt := by decide, hc1 := Block58112.hc1724639, hpExp := Block58112.hpExp724639, ht := by decide },
  { original := ⟨58176, by norm_num⟩, p := 724643, hp := Block58112.hp724643, r := 296533, t := 294771, hrt := by decide, hc1 := Block58112.hc1724643, hpExp := Block58112.hpExp724643, ht := by decide },
  { original := ⟨58177, by norm_num⟩, p := 724651, hp := Block58112.hp724651, r := 348605, t := 434151, hrt := by decide, hc1 := Block58112.hc1724651, hpExp := Block58112.hpExp724651, ht := by decide },
  { original := ⟨58178, by norm_num⟩, p := 724721, hp := Block58112.hp724721, r := 152277, t := 103280, hrt := by decide, hc1 := Block58112.hc1724721, hpExp := Block58112.hpExp724721, ht := by decide },
  { original := ⟨58179, by norm_num⟩, p := 724721, hp := Block58112.hp724721, r := 318197, t := 707825, hrt := by decide, hc1 := Block58112.hc1724721, hpExp := Block58112.hpExp724721, ht := by decide },
  { original := ⟨58180, by norm_num⟩, p := 724721, hp := Block58112.hp724721, r := 666644, t := 638337, hrt := by decide, hc1 := Block58112.hc1724721, hpExp := Block58112.hpExp724721, ht := by decide },
  { original := ⟨58181, by norm_num⟩, p := 724729, hp := Block58112.hp724729, r := 143598, t := 430958, hrt := by decide, hc1 := Block58112.hc1724729, hpExp := Block58112.hpExp724729, ht := by decide },
  { original := ⟨58182, by norm_num⟩, p := 724733, hp := Block58112.hp724733, r := 211978, t := 127746, hrt := by decide, hc1 := Block58112.hc1724733, hpExp := Block58112.hpExp724733, ht := by decide },
  { original := ⟨58183, by norm_num⟩, p := 724747, hp := Block58112.hp724747, r := 330989, t := 425283, hrt := by decide, hc1 := Block58112.hc1724747, hpExp := Block58112.hpExp724747, ht := by decide },
  { original := ⟨58184, by norm_num⟩, p := 724747, hp := Block58112.hp724747, r := 505787, t := 252575, hrt := by decide, hc1 := Block58112.hc1724747, hpExp := Block58112.hpExp724747, ht := by decide },
  { original := ⟨58185, by norm_num⟩, p := 724747, hp := Block58112.hp724747, r := 666862, t := 46889, hrt := by decide, hc1 := Block58112.hc1724747, hpExp := Block58112.hpExp724747, ht := by decide },
  { original := ⟨58186, by norm_num⟩, p := 724751, hp := Block58112.hp724751, r := 472199, t := 73228, hrt := by decide, hc1 := Block58112.hc1724751, hpExp := Block58112.hpExp724751, ht := by decide },
  { original := ⟨58187, by norm_num⟩, p := 724769, hp := Block58112.hp724769, r := 451776, t := 375983, hrt := by decide, hc1 := Block58112.hc1724769, hpExp := Block58112.hpExp724769, ht := by decide },
  { original := ⟨58188, by norm_num⟩, p := 724777, hp := Block58112.hp724777, r := 35930, t := 392608, hrt := by decide, hc1 := Block58112.hc1724777, hpExp := Block58112.hpExp724777, ht := by decide },
  { original := ⟨58189, by norm_num⟩, p := 724777, hp := Block58112.hp724777, r := 214925, t := 345248, hrt := by decide, hc1 := Block58112.hc1724777, hpExp := Block58112.hpExp724777, ht := by decide },
  { original := ⟨58190, by norm_num⟩, p := 724777, hp := Block58112.hp724777, r := 388306, t := 711698, hrt := by decide, hc1 := Block58112.hc1724777, hpExp := Block58112.hpExp724777, ht := by decide },
  { original := ⟨58191, by norm_num⟩, p := 724781, hp := Block58112.hp724781, r := 140992, t := 353260, hrt := by decide, hc1 := Block58112.hc1724781, hpExp := Block58112.hpExp724781, ht := by decide },
  { original := ⟨58192, by norm_num⟩, p := 724781, hp := Block58112.hp724781, r := 232950, t := 307956, hrt := by decide, hc1 := Block58112.hc1724781, hpExp := Block58112.hpExp724781, ht := by decide },
  { original := ⟨58193, by norm_num⟩, p := 724781, hp := Block58112.hp724781, r := 559018, t := 63565, hrt := by decide, hc1 := Block58112.hc1724781, hpExp := Block58112.hpExp724781, ht := by decide },
  { original := ⟨58194, by norm_num⟩, p := 724813, hp := Block58112.hp724813, r := 609788, t := 590931, hrt := by decide, hc1 := Block58112.hc1724813, hpExp := Block58112.hpExp724813, ht := by decide },
  { original := ⟨58195, by norm_num⟩, p := 724837, hp := Block58112.hp724837, r := 715484, t := 236844, hrt := by decide, hc1 := Block58112.hc1724837, hpExp := Block58112.hpExp724837, ht := by decide },
  { original := ⟨58196, by norm_num⟩, p := 724847, hp := Block58112.hp724847, r := 595594, t := 591256, hrt := by decide, hc1 := Block58112.hc1724847, hpExp := Block58112.hpExp724847, ht := by decide },
  { original := ⟨58197, by norm_num⟩, p := 724853, hp := Block58112.hp724853, r := 316941, t := 329182, hrt := by decide, hc1 := Block58112.hc1724853, hpExp := Block58112.hpExp724853, ht := by decide },
  { original := ⟨58198, by norm_num⟩, p := 724879, hp := Block58112.hp724879, r := 467397, t := 338940, hrt := by decide, hc1 := Block58112.hc1724879, hpExp := Block58112.hpExp724879, ht := by decide },
  { original := ⟨58199, by norm_num⟩, p := 724879, hp := Block58112.hp724879, r := 552144, t := 621000, hrt := by decide, hc1 := Block58112.hc1724879, hpExp := Block58112.hpExp724879, ht := by decide },
  { original := ⟨58200, by norm_num⟩, p := 724879, hp := Block58112.hp724879, r := 666479, t := 489818, hrt := by decide, hc1 := Block58112.hc1724879, hpExp := Block58112.hpExp724879, ht := by decide },
  { original := ⟨58201, by norm_num⟩, p := 724901, hp := Block58112.hp724901, r := 183310, t := 265631, hrt := by decide, hc1 := Block58112.hc1724901, hpExp := Block58112.hpExp724901, ht := by decide },
  { original := ⟨58202, by norm_num⟩, p := 724903, hp := Block58112.hp724903, r := 25008, t := 633067, hrt := by decide, hc1 := Block58112.hc1724903, hpExp := Block58112.hpExp724903, ht := by decide },
  { original := ⟨58203, by norm_num⟩, p := 724961, hp := Block58112.hp724961, r := 205656, t := 495541, hrt := by decide, hc1 := Block58112.hc1724961, hpExp := Block58112.hpExp724961, ht := by decide },
  { original := ⟨58204, by norm_num⟩, p := 724967, hp := Block58112.hp724967, r := 128499, t := 100723, hrt := by decide, hc1 := Block58112.hc1724967, hpExp := Block58112.hpExp724967, ht := by decide },
  { original := ⟨58205, by norm_num⟩, p := 724993, hp := Block58112.hp724993, r := 85737, t := 134082, hrt := by decide, hc1 := Block58112.hc1724993, hpExp := Block58112.hpExp724993, ht := by decide },
  { original := ⟨58206, by norm_num⟩, p := 724993, hp := Block58112.hp724993, r := 101949, t := 113997, hrt := by decide, hc1 := Block58112.hc1724993, hpExp := Block58112.hpExp724993, ht := by decide },
  { original := ⟨58207, by norm_num⟩, p := 724993, hp := Block58112.hp724993, r := 512457, t := 476914, hrt := by decide, hc1 := Block58112.hc1724993, hpExp := Block58112.hpExp724993, ht := by decide },
  { original := ⟨58208, by norm_num⟩, p := 725009, hp := Block58112.hp725009, r := 444517, t := 671376, hrt := by decide, hc1 := Block58112.hc1725009, hpExp := Block58112.hpExp725009, ht := by decide },
  { original := ⟨58209, by norm_num⟩, p := 725041, hp := Block58112.hp725041, r := 675022, t := 264572, hrt := by decide, hc1 := Block58112.hc1725041, hpExp := Block58112.hpExp725041, ht := by decide },
  { original := ⟨58210, by norm_num⟩, p := 725077, hp := Block58112.hp725077, r := 629499, t := 491465, hrt := by decide, hc1 := Block58112.hc1725077, hpExp := Block58112.hpExp725077, ht := by decide },
  { original := ⟨58211, by norm_num⟩, p := 725099, hp := Block58112.hp725099, r := 659343, t := 209657, hrt := by decide, hc1 := Block58112.hc1725099, hpExp := Block58112.hpExp725099, ht := by decide },
  { original := ⟨58212, by norm_num⟩, p := 725113, hp := Block58112.hp725113, r := 327105, t := 690085, hrt := by decide, hc1 := Block58112.hc1725113, hpExp := Block58112.hpExp725113, ht := by decide },
  { original := ⟨58213, by norm_num⟩, p := 725147, hp := Block58112.hp725147, r := 419193, t := 135873, hrt := by decide, hc1 := Block58112.hc1725147, hpExp := Block58112.hpExp725147, ht := by decide },
  { original := ⟨58214, by norm_num⟩, p := 725147, hp := Block58112.hp725147, r := 510328, t := 704934, hrt := by decide, hc1 := Block58112.hc1725147, hpExp := Block58112.hpExp725147, ht := by decide },
  { original := ⟨58215, by norm_num⟩, p := 725147, hp := Block58112.hp725147, r := 512793, t := 609487, hrt := by decide, hc1 := Block58112.hc1725147, hpExp := Block58112.hpExp725147, ht := by decide },
  { original := ⟨58216, by norm_num⟩, p := 725149, hp := Block58112.hp725149, r := 47195, t := 713834, hrt := by decide, hc1 := Block58112.hc1725149, hpExp := Block58112.hpExp725149, ht := by decide },
  { original := ⟨58217, by norm_num⟩, p := 725149, hp := Block58112.hp725149, r := 435604, t := 220090, hrt := by decide, hc1 := Block58112.hc1725149, hpExp := Block58112.hpExp725149, ht := by decide },
  { original := ⟨58218, by norm_num⟩, p := 725149, hp := Block58112.hp725149, r := 485754, t := 516374, hrt := by decide, hc1 := Block58112.hc1725149, hpExp := Block58112.hpExp725149, ht := by decide },
  { original := ⟨58219, by norm_num⟩, p := 725159, hp := Block58112.hp725159, r := 521423, t := 187718, hrt := by decide, hc1 := Block58112.hc1725159, hpExp := Block58112.hpExp725159, ht := by decide },
  { original := ⟨58220, by norm_num⟩, p := 725189, hp := Block58112.hp725189, r := 225314, t := 614019, hrt := by decide, hc1 := Block58112.hc1725189, hpExp := Block58112.hpExp725189, ht := by decide },
  { original := ⟨58221, by norm_num⟩, p := 725189, hp := Block58112.hp725189, r := 329767, t := 122919, hrt := by decide, hc1 := Block58112.hc1725189, hpExp := Block58112.hpExp725189, ht := by decide },
  { original := ⟨58222, by norm_num⟩, p := 725189, hp := Block58112.hp725189, r := 709507, t := 713440, hrt := by decide, hc1 := Block58112.hc1725189, hpExp := Block58112.hpExp725189, ht := by decide },
  { original := ⟨58223, by norm_num⟩, p := 725201, hp := Block58112.hp725201, r := 359156, t := 364677, hrt := by decide, hc1 := Block58112.hc1725201, hpExp := Block58112.hpExp725201, ht := by decide },
  { original := ⟨58224, by norm_num⟩, p := 725201, hp := Block58112.hp725201, r := 503176, t := 284072, hrt := by decide, hc1 := Block58112.hc1725201, hpExp := Block58112.hpExp725201, ht := by decide },
  { original := ⟨58225, by norm_num⟩, p := 725201, hp := Block58112.hp725201, r := 572470, t := 76452, hrt := by decide, hc1 := Block58112.hc1725201, hpExp := Block58112.hpExp725201, ht := by decide },
  { original := ⟨58226, by norm_num⟩, p := 725209, hp := Block58112.hp725209, r := 508650, t := 21171, hrt := by decide, hc1 := Block58112.hc1725209, hpExp := Block58112.hpExp725209, ht := by decide },
  { original := ⟨58227, by norm_num⟩, p := 725273, hp := Block58112.hp725273, r := 153307, t := 564674, hrt := by decide, hc1 := Block58112.hc1725273, hpExp := Block58112.hpExp725273, ht := by decide },
  { original := ⟨58228, by norm_num⟩, p := 725293, hp := Block58112.hp725293, r := 90631, t := 124424, hrt := by decide, hc1 := Block58112.hc1725293, hpExp := Block58112.hpExp725293, ht := by decide },
  { original := ⟨58229, by norm_num⟩, p := 725293, hp := Block58112.hp725293, r := 413627, t := 303845, hrt := by decide, hc1 := Block58112.hc1725293, hpExp := Block58112.hpExp725293, ht := by decide },
  { original := ⟨58230, by norm_num⟩, p := 725293, hp := Block58112.hp725293, r := 635860, t := 297024, hrt := by decide, hc1 := Block58112.hc1725293, hpExp := Block58112.hpExp725293, ht := by decide },
  { original := ⟨58231, by norm_num⟩, p := 725303, hp := Block58112.hp725303, r := 19222, t := 426488, hrt := by decide, hc1 := Block58112.hc1725303, hpExp := Block58112.hpExp725303, ht := by decide },
  { original := ⟨58232, by norm_num⟩, p := 725303, hp := Block58112.hp725303, r := 369016, t := 446098, hrt := by decide, hc1 := Block58112.hc1725303, hpExp := Block58112.hpExp725303, ht := by decide },
  { original := ⟨58233, by norm_num⟩, p := 725303, hp := Block58112.hp725303, r := 453582, t := 578020, hrt := by decide, hc1 := Block58112.hc1725303, hpExp := Block58112.hpExp725303, ht := by decide },
  { original := ⟨58234, by norm_num⟩, p := 725321, hp := Block58112.hp725321, r := 642188, t := 463545, hrt := by decide, hc1 := Block58112.hc1725321, hpExp := Block58112.hpExp725321, ht := by decide },
  { original := ⟨58235, by norm_num⟩, p := 725323, hp := Block58112.hp725323, r := 695903, t := 590036, hrt := by decide, hc1 := Block58112.hc1725323, hpExp := Block58112.hpExp725323, ht := by decide },
  { original := ⟨58236, by norm_num⟩, p := 725327, hp := Block58112.hp725327, r := 271366, t := 92802, hrt := by decide, hc1 := Block58112.hc1725327, hpExp := Block58112.hpExp725327, ht := by decide },
  { original := ⟨58237, by norm_num⟩, p := 725341, hp := Block58112.hp725341, r := 432951, t := 453900, hrt := by decide, hc1 := Block58112.hc1725341, hpExp := Block58112.hpExp725341, ht := by decide },
  { original := ⟨58238, by norm_num⟩, p := 725341, hp := Block58112.hp725341, r := 479703, t := 386064, hrt := by decide, hc1 := Block58112.hc1725341, hpExp := Block58112.hpExp725341, ht := by decide },
  { original := ⟨58239, by norm_num⟩, p := 725341, hp := Block58112.hp725341, r := 512977, t := 610718, hrt := by decide, hc1 := Block58112.hc1725341, hpExp := Block58112.hpExp725341, ht := by decide },
  { original := ⟨58240, by norm_num⟩, p := 725359, hp := Block58112.hp725359, r := 145362, t := 453756, hrt := by decide, hc1 := Block58112.hc1725359, hpExp := Block58112.hpExp725359, ht := by decide },
  { original := ⟨58241, by norm_num⟩, p := 725371, hp := Block58112.hp725371, r := 689743, t := 614805, hrt := by decide, hc1 := Block58112.hc1725371, hpExp := Block58112.hpExp725371, ht := by decide },
  { original := ⟨58242, by norm_num⟩, p := 725381, hp := Block58112.hp725381, r := 395755, t := 235687, hrt := by decide, hc1 := Block58112.hc1725381, hpExp := Block58112.hpExp725381, ht := by decide },
  { original := ⟨58243, by norm_num⟩, p := 725393, hp := Block58112.hp725393, r := 464717, t := 361938, hrt := by decide, hc1 := Block58112.hc1725393, hpExp := Block58112.hpExp725393, ht := by decide },
  { original := ⟨58244, by norm_num⟩, p := 725399, hp := Block58112.hp725399, r := 582423, t := 239942, hrt := by decide, hc1 := Block58112.hc1725399, hpExp := Block58112.hpExp725399, ht := by decide },
  { original := ⟨58245, by norm_num⟩, p := 725447, hp := Block58112.hp725447, r := 160933, t := 340004, hrt := by decide, hc1 := Block58112.hc1725447, hpExp := Block58112.hpExp725447, ht := by decide },
  { original := ⟨58246, by norm_num⟩, p := 725507, hp := Block58112.hp725507, r := 251307, t := 209163, hrt := by decide, hc1 := Block58112.hc1725507, hpExp := Block58112.hpExp725507, ht := by decide },
  { original := ⟨58247, by norm_num⟩, p := 725519, hp := Block58112.hp725519, r := 331650, t := 238465, hrt := by decide, hc1 := Block58112.hc1725519, hpExp := Block58112.hpExp725519, ht := by decide },
  { original := ⟨58248, by norm_num⟩, p := 725537, hp := Block58112.hp725537, r := 96290, t := 150033, hrt := by decide, hc1 := Block58112.hc1725537, hpExp := Block58112.hpExp725537, ht := by decide },
  { original := ⟨58249, by norm_num⟩, p := 725537, hp := Block58112.hp725537, r := 116334, t := 634118, hrt := by decide, hc1 := Block58112.hc1725537, hpExp := Block58112.hpExp725537, ht := by decide },
  { original := ⟨58250, by norm_num⟩, p := 725537, hp := Block58112.hp725537, r := 461505, t := 666923, hrt := by decide, hc1 := Block58112.hc1725537, hpExp := Block58112.hpExp725537, ht := by decide },
  { original := ⟨58251, by norm_num⟩, p := 725579, hp := Block58112.hp725579, r := 680595, t := 638071, hrt := by decide, hc1 := Block58112.hc1725579, hpExp := Block58112.hpExp725579, ht := by decide },
  { original := ⟨58252, by norm_num⟩, p := 725587, hp := Block58112.hp725587, r := 599435, t := 271562, hrt := by decide, hc1 := Block58112.hc1725587, hpExp := Block58112.hpExp725587, ht := by decide },
  { original := ⟨58253, by norm_num⟩, p := 725597, hp := Block58112.hp725597, r := 453174, t := 536567, hrt := by decide, hc1 := Block58112.hc1725597, hpExp := Block58112.hpExp725597, ht := by decide },
  { original := ⟨58254, by norm_num⟩, p := 725603, hp := Block58112.hp725603, r := 168807, t := 713282, hrt := by decide, hc1 := Block58112.hc1725603, hpExp := Block58112.hpExp725603, ht := by decide },
  { original := ⟨58255, by norm_num⟩, p := 725603, hp := Block58112.hp725603, r := 478396, t := 414746, hrt := by decide, hc1 := Block58112.hc1725603, hpExp := Block58112.hpExp725603, ht := by decide },
  { original := ⟨58256, by norm_num⟩, p := 725603, hp := Block58112.hp725603, r := 481616, t := 323178, hrt := by decide, hc1 := Block58112.hc1725603, hpExp := Block58112.hpExp725603, ht := by decide },
  { original := ⟨58257, by norm_num⟩, p := 725639, hp := Block58112.hp725639, r := 30139, t := 302577, hrt := by decide, hc1 := Block58112.hc1725639, hpExp := Block58112.hpExp725639, ht := by decide },
  { original := ⟨58258, by norm_num⟩, p := 725639, hp := Block58112.hp725639, r := 316995, t := 67815, hrt := by decide, hc1 := Block58112.hc1725639, hpExp := Block58112.hpExp725639, ht := by decide },
  { original := ⟨58259, by norm_num⟩, p := 725639, hp := Block58112.hp725639, r := 541336, t := 355247, hrt := by decide, hc1 := Block58112.hc1725639, hpExp := Block58112.hpExp725639, ht := by decide },
  { original := ⟨58260, by norm_num⟩, p := 725653, hp := Block58112.hp725653, r := 392471, t := 140799, hrt := by decide, hc1 := Block58112.hc1725653, hpExp := Block58112.hpExp725653, ht := by decide },
  { original := ⟨58261, by norm_num⟩, p := 725653, hp := Block58112.hp725653, r := 423717, t := 509010, hrt := by decide, hc1 := Block58112.hc1725653, hpExp := Block58112.hpExp725653, ht := by decide },
  { original := ⟨58262, by norm_num⟩, p := 725653, hp := Block58112.hp725653, r := 621857, t := 75844, hrt := by decide, hc1 := Block58112.hc1725653, hpExp := Block58112.hpExp725653, ht := by decide },
  { original := ⟨58263, by norm_num⟩, p := 725663, hp := Block58112.hp725663, r := 277895, t := 593660, hrt := by decide, hc1 := Block58112.hc1725663, hpExp := Block58112.hpExp725663, ht := by decide },
  { original := ⟨58264, by norm_num⟩, p := 725723, hp := Block58112.hp725723, r := 399387, t := 274052, hrt := by decide, hc1 := Block58112.hc1725723, hpExp := Block58112.hpExp725723, ht := by decide },
  { original := ⟨58265, by norm_num⟩, p := 725723, hp := Block58112.hp725723, r := 646920, t := 659373, hrt := by decide, hc1 := Block58112.hc1725723, hpExp := Block58112.hpExp725723, ht := by decide },
  { original := ⟨58266, by norm_num⟩, p := 725723, hp := Block58112.hp725723, r := 663884, t := 518021, hrt := by decide, hc1 := Block58112.hc1725723, hpExp := Block58112.hpExp725723, ht := by decide },
  { original := ⟨58267, by norm_num⟩, p := 725731, hp := Block58112.hp725731, r := 666783, t := 408234, hrt := by decide, hc1 := Block58112.hc1725731, hpExp := Block58112.hpExp725731, ht := by decide },
  { original := ⟨58268, by norm_num⟩, p := 725737, hp := Block58112.hp725737, r := 676340, t := 496409, hrt := by decide, hc1 := Block58112.hc1725737, hpExp := Block58112.hpExp725737, ht := by decide },
  { original := ⟨58269, by norm_num⟩, p := 725749, hp := Block58112.hp725749, r := 534048, t := 51426, hrt := by decide, hc1 := Block58112.hc1725749, hpExp := Block58112.hpExp725749, ht := by decide },
  { original := ⟨58270, by norm_num⟩, p := 725789, hp := Block58112.hp725789, r := 646028, t := 226315, hrt := by decide, hc1 := Block58112.hc1725789, hpExp := Block58112.hpExp725789, ht := by decide },
  { original := ⟨58271, by norm_num⟩, p := 725801, hp := Block58112.hp725801, r := 245290, t := 677537, hrt := by decide, hc1 := Block58112.hc1725801, hpExp := Block58112.hpExp725801, ht := by decide },
  { original := ⟨58272, by norm_num⟩, p := 725807, hp := Block58112.hp725807, r := 691853, t := 613750, hrt := by decide, hc1 := Block58112.hc1725807, hpExp := Block58112.hpExp725807, ht := by decide },
  { original := ⟨58273, by norm_num⟩, p := 725827, hp := Block58112.hp725827, r := 678792, t := 243956, hrt := by decide, hc1 := Block58112.hc1725827, hpExp := Block58112.hpExp725827, ht := by decide },
  { original := ⟨58274, by norm_num⟩, p := 725861, hp := Block58112.hp725861, r := 47450, t := 443492, hrt := by decide, hc1 := Block58112.hc1725861, hpExp := Block58112.hpExp725861, ht := by decide },
  { original := ⟨58275, by norm_num⟩, p := 725863, hp := Block58112.hp725863, r := 312456, t := 156710, hrt := by decide, hc1 := Block58112.hc1725863, hpExp := Block58112.hpExp725863, ht := by decide },
  { original := ⟨58276, by norm_num⟩, p := 725867, hp := Block58112.hp725867, r := 378778, t := 5431, hrt := by decide, hc1 := Block58112.hc1725867, hpExp := Block58112.hpExp725867, ht := by decide },
  { original := ⟨58277, by norm_num⟩, p := 725891, hp := Block58112.hp725891, r := 21721, t := 533851, hrt := by decide, hc1 := Block58112.hc1725891, hpExp := Block58112.hpExp725891, ht := by decide },
  { original := ⟨58278, by norm_num⟩, p := 725891, hp := Block58112.hp725891, r := 318616, t := 722104, hrt := by decide, hc1 := Block58112.hc1725891, hpExp := Block58112.hpExp725891, ht := by decide },
  { original := ⟨58279, by norm_num⟩, p := 725891, hp := Block58112.hp725891, r := 361805, t := 195827, hrt := by decide, hc1 := Block58112.hc1725891, hpExp := Block58112.hpExp725891, ht := by decide },
  { original := ⟨58280, by norm_num⟩, p := 725897, hp := Block58112.hp725897, r := 714543, t := 258187, hrt := by decide, hc1 := Block58112.hc1725897, hpExp := Block58112.hpExp725897, ht := by decide },
  { original := ⟨58281, by norm_num⟩, p := 725909, hp := Block58112.hp725909, r := 118231, t := 209658, hrt := by decide, hc1 := Block58112.hc1725909, hpExp := Block58112.hpExp725909, ht := by decide },
  { original := ⟨58282, by norm_num⟩, p := 725929, hp := Block58112.hp725929, r := 293024, t := 238827, hrt := by decide, hc1 := Block58112.hc1725929, hpExp := Block58112.hpExp725929, ht := by decide },
  { original := ⟨58283, by norm_num⟩, p := 725939, hp := Block58112.hp725939, r := 150775, t := 162326, hrt := by decide, hc1 := Block58112.hc1725939, hpExp := Block58112.hpExp725939, ht := by decide },
  { original := ⟨58284, by norm_num⟩, p := 725953, hp := Block58112.hp725953, r := 368390, t := 221823, hrt := by decide, hc1 := Block58112.hc1725953, hpExp := Block58112.hpExp725953, ht := by decide },
  { original := ⟨58285, by norm_num⟩, p := 725993, hp := Block58112.hp725993, r := 175729, t := 644328, hrt := by decide, hc1 := Block58112.hc1725993, hpExp := Block58112.hpExp725993, ht := by decide },
  { original := ⟨58286, by norm_num⟩, p := 726007, hp := Block58112.hp726007, r := 528135, t := 397242, hrt := by decide, hc1 := Block58112.hc1726007, hpExp := Block58112.hpExp726007, ht := by decide },
  { original := ⟨58287, by norm_num⟩, p := 726007, hp := Block58112.hp726007, r := 620695, t := 202537, hrt := by decide, hc1 := Block58112.hc1726007, hpExp := Block58112.hpExp726007, ht := by decide },
  { original := ⟨58288, by norm_num⟩, p := 726007, hp := Block58112.hp726007, r := 694874, t := 126228, hrt := by decide, hc1 := Block58112.hc1726007, hpExp := Block58112.hpExp726007, ht := by decide },
  { original := ⟨58289, by norm_num⟩, p := 726013, hp := Block58112.hp726013, r := 13119, t := 591000, hrt := by decide, hc1 := Block58112.hc1726013, hpExp := Block58112.hpExp726013, ht := by decide },
  { original := ⟨58290, by norm_num⟩, p := 726043, hp := Block58112.hp726043, r := 159406, t := 392735, hrt := by decide, hc1 := Block58112.hc1726043, hpExp := Block58112.hpExp726043, ht := by decide },
  { original := ⟨58291, by norm_num⟩, p := 726091, hp := Block58112.hp726091, r := 46030, t := 325808, hrt := by decide, hc1 := Block58112.hc1726091, hpExp := Block58112.hpExp726091, ht := by decide },
  { original := ⟨58292, by norm_num⟩, p := 726091, hp := Block58112.hp726091, r := 196695, t := 3172, hrt := by decide, hc1 := Block58112.hc1726091, hpExp := Block58112.hpExp726091, ht := by decide },
  { original := ⟨58293, by norm_num⟩, p := 726091, hp := Block58112.hp726091, r := 448035, t := 397111, hrt := by decide, hc1 := Block58112.hc1726091, hpExp := Block58112.hpExp726091, ht := by decide },
  { original := ⟨58294, by norm_num⟩, p := 726101, hp := Block58112.hp726101, r := 576957, t := 622505, hrt := by decide, hc1 := Block58112.hc1726101, hpExp := Block58112.hpExp726101, ht := by decide },
  { original := ⟨58295, by norm_num⟩, p := 726149, hp := Block58112.hp726149, r := 191365, t := 321017, hrt := by decide, hc1 := Block58112.hc1726149, hpExp := Block58112.hpExp726149, ht := by decide },
  { original := ⟨58296, by norm_num⟩, p := 726149, hp := Block58112.hp726149, r := 230961, t := 689318, hrt := by decide, hc1 := Block58112.hc1726149, hpExp := Block58112.hpExp726149, ht := by decide },
  { original := ⟨58297, by norm_num⟩, p := 726149, hp := Block58112.hp726149, r := 576292, t := 441963, hrt := by decide, hc1 := Block58112.hc1726149, hpExp := Block58112.hpExp726149, ht := by decide },
  { original := ⟨58298, by norm_num⟩, p := 726181, hp := Block58112.hp726181, r := 183317, t := 688304, hrt := by decide, hc1 := Block58112.hc1726181, hpExp := Block58112.hpExp726181, ht := by decide },
  { original := ⟨58299, by norm_num⟩, p := 726221, hp := Block58112.hp726221, r := 509716, t := 542202, hrt := by decide, hc1 := Block58112.hc1726221, hpExp := Block58112.hpExp726221, ht := by decide },
  { original := ⟨58300, by norm_num⟩, p := 726287, hp := Block58112.hp726287, r := 97302, t := 625441, hrt := by decide, hc1 := Block58112.hc1726287, hpExp := Block58112.hpExp726287, ht := by decide },
  { original := ⟨58301, by norm_num⟩, p := 726289, hp := Block58112.hp726289, r := 599415, t := 177907, hrt := by decide, hc1 := Block58112.hc1726289, hpExp := Block58112.hpExp726289, ht := by decide },
  { original := ⟨58302, by norm_num⟩, p := 726289, hp := Block58112.hp726289, r := 716629, t := 408114, hrt := by decide, hc1 := Block58112.hc1726289, hpExp := Block58112.hpExp726289, ht := by decide },
  { original := ⟨58303, by norm_num⟩, p := 726289, hp := Block58112.hp726289, r := 721374, t := 140268, hrt := by decide, hc1 := Block58112.hc1726289, hpExp := Block58112.hpExp726289, ht := by decide },
  { original := ⟨58304, by norm_num⟩, p := 726307, hp := Block58112.hp726307, r := 486886, t := 435355, hrt := by decide, hc1 := Block58112.hc1726307, hpExp := Block58112.hpExp726307, ht := by decide },
  { original := ⟨58305, by norm_num⟩, p := 726331, hp := Block58112.hp726331, r := 348568, t := 566717, hrt := by decide, hc1 := Block58112.hc1726331, hpExp := Block58112.hpExp726331, ht := by decide },
  { original := ⟨58306, by norm_num⟩, p := 726367, hp := Block58112.hp726367, r := 143324, t := 32767, hrt := by decide, hc1 := Block58112.hc1726367, hpExp := Block58112.hpExp726367, ht := by decide },
  { original := ⟨58307, by norm_num⟩, p := 726371, hp := Block58112.hp726371, r := 477346, t := 158085, hrt := by decide, hc1 := Block58112.hc1726371, hpExp := Block58112.hpExp726371, ht := by decide },
  { original := ⟨58308, by norm_num⟩, p := 726377, hp := Block58112.hp726377, r := 547070, t := 74841, hrt := by decide, hc1 := Block58112.hc1726377, hpExp := Block58112.hpExp726377, ht := by decide },
  { original := ⟨58309, by norm_num⟩, p := 726379, hp := Block58112.hp726379, r := 659677, t := 344871, hrt := by decide, hc1 := Block58112.hc1726379, hpExp := Block58112.hpExp726379, ht := by decide },
  { original := ⟨58310, by norm_num⟩, p := 726391, hp := Block58112.hp726391, r := 189076, t := 44599, hrt := by decide, hc1 := Block58112.hc1726391, hpExp := Block58112.hpExp726391, ht := by decide },
  { original := ⟨58311, by norm_num⟩, p := 726469, hp := Block58112.hp726469, r := 69533, t := 365461, hrt := by decide, hc1 := Block58112.hc1726469, hpExp := Block58112.hpExp726469, ht := by decide },
  { original := ⟨58312, by norm_num⟩, p := 726497, hp := Block58112.hp726497, r := 475959, t := 550815, hrt := by decide, hc1 := Block58112.hc1726497, hpExp := Block58112.hpExp726497, ht := by decide },
  { original := ⟨58313, by norm_num⟩, p := 726521, hp := Block58112.hp726521, r := 119957, t := 522220, hrt := by decide, hc1 := Block58112.hc1726521, hpExp := Block58112.hpExp726521, ht := by decide },
  { original := ⟨58314, by norm_num⟩, p := 726527, hp := Block58112.hp726527, r := 688773, t := 379080, hrt := by decide, hc1 := Block58112.hc1726527, hpExp := Block58112.hpExp726527, ht := by decide },
  { original := ⟨58315, by norm_num⟩, p := 726533, hp := Block58112.hp726533, r := 323216, t := 628220, hrt := by decide, hc1 := Block58112.hc1726533, hpExp := Block58112.hpExp726533, ht := by decide },
  { original := ⟨58316, by norm_num⟩, p := 726589, hp := Block58112.hp726589, r := 21989, t := 512109, hrt := by decide, hc1 := Block58112.hc1726589, hpExp := Block58112.hpExp726589, ht := by decide },
  { original := ⟨58317, by norm_num⟩, p := 726589, hp := Block58112.hp726589, r := 526069, t := 266235, hrt := by decide, hc1 := Block58112.hc1726589, hpExp := Block58112.hpExp726589, ht := by decide },
  { original := ⟨58318, by norm_num⟩, p := 726589, hp := Block58112.hp726589, r := 675124, t := 674834, hrt := by decide, hc1 := Block58112.hc1726589, hpExp := Block58112.hpExp726589, ht := by decide },
  { original := ⟨58319, by norm_num⟩, p := 726599, hp := Block58112.hp726599, r := 159946, t := 41457, hrt := by decide, hc1 := Block58112.hc1726599, hpExp := Block58112.hpExp726599, ht := by decide },
  { original := ⟨58320, by norm_num⟩, p := 726601, hp := Block58112.hp726601, r := 422807, t := 406579, hrt := by decide, hc1 := Block58112.hc1726601, hpExp := Block58112.hpExp726601, ht := by decide },
  { original := ⟨58321, by norm_num⟩, p := 726619, hp := Block58112.hp726619, r := 616122, t := 636693, hrt := by decide, hc1 := Block58112.hc1726619, hpExp := Block58112.hpExp726619, ht := by decide },
  { original := ⟨58322, by norm_num⟩, p := 726659, hp := Block58112.hp726659, r := 185592, t := 171496, hrt := by decide, hc1 := Block58112.hc1726659, hpExp := Block58112.hpExp726659, ht := by decide },
  { original := ⟨58323, by norm_num⟩, p := 726659, hp := Block58112.hp726659, r := 575501, t := 567023, hrt := by decide, hc1 := Block58112.hc1726659, hpExp := Block58112.hpExp726659, ht := by decide },
  { original := ⟨58324, by norm_num⟩, p := 726659, hp := Block58112.hp726659, r := 720219, t := 714799, hrt := by decide, hc1 := Block58112.hc1726659, hpExp := Block58112.hpExp726659, ht := by decide },
  { original := ⟨58325, by norm_num⟩, p := 726679, hp := Block58112.hp726679, r := 88629, t := 138927, hrt := by decide, hc1 := Block58112.hc1726679, hpExp := Block58112.hpExp726679, ht := by decide },
  { original := ⟨58326, by norm_num⟩, p := 726679, hp := Block58112.hp726679, r := 611117, t := 591590, hrt := by decide, hc1 := Block58112.hc1726679, hpExp := Block58112.hpExp726679, ht := by decide },
  { original := ⟨58327, by norm_num⟩, p := 726679, hp := Block58112.hp726679, r := 624752, t := 722841, hrt := by decide, hc1 := Block58112.hc1726679, hpExp := Block58112.hpExp726679, ht := by decide },
  { original := ⟨58328, by norm_num⟩, p := 726701, hp := Block58112.hp726701, r := 175166, t := 69559, hrt := by decide, hc1 := Block58112.hc1726701, hpExp := Block58112.hpExp726701, ht := by decide },
  { original := ⟨58329, by norm_num⟩, p := 726707, hp := Block58112.hp726707, r := 460462, t := 269793, hrt := by decide, hc1 := Block58112.hc1726707, hpExp := Block58112.hpExp726707, ht := by decide },
  { original := ⟨58330, by norm_num⟩, p := 726751, hp := Block58112.hp726751, r := 419082, t := 284885, hrt := by decide, hc1 := Block58112.hc1726751, hpExp := Block58112.hpExp726751, ht := by decide },
  { original := ⟨58331, by norm_num⟩, p := 726779, hp := Block58112.hp726779, r := 154368, t := 312904, hrt := by decide, hc1 := Block58112.hc1726779, hpExp := Block58112.hpExp726779, ht := by decide },
  { original := ⟨58332, by norm_num⟩, p := 726787, hp := Block58112.hp726787, r := 252334, t := 295957, hrt := by decide, hc1 := Block58112.hc1726787, hpExp := Block58112.hpExp726787, ht := by decide },
  { original := ⟨58333, by norm_num⟩, p := 726787, hp := Block58112.hp726787, r := 301376, t := 146518, hrt := by decide, hc1 := Block58112.hc1726787, hpExp := Block58112.hpExp726787, ht := by decide },
  { original := ⟨58334, by norm_num⟩, p := 726787, hp := Block58112.hp726787, r := 689478, t := 284312, hrt := by decide, hc1 := Block58112.hc1726787, hpExp := Block58112.hpExp726787, ht := by decide },
  { original := ⟨58335, by norm_num⟩, p := 726809, hp := Block58112.hp726809, r := 211500, t := 343917, hrt := by decide, hc1 := Block58112.hc1726809, hpExp := Block58112.hpExp726809, ht := by decide },
  { original := ⟨58336, by norm_num⟩, p := 726809, hp := Block58112.hp726809, r := 403323, t := 373529, hrt := by decide, hc1 := Block58112.hc1726809, hpExp := Block58112.hpExp726809, ht := by decide },
  { original := ⟨58337, by norm_num⟩, p := 726809, hp := Block58112.hp726809, r := 509294, t := 9363, hrt := by decide, hc1 := Block58112.hc1726809, hpExp := Block58112.hpExp726809, ht := by decide },
  { original := ⟨58338, by norm_num⟩, p := 726811, hp := Block58112.hp726811, r := 143083, t := 207525, hrt := by decide, hc1 := Block58112.hc1726811, hpExp := Block58112.hpExp726811, ht := by decide },
  { original := ⟨58339, by norm_num⟩, p := 726811, hp := Block58112.hp726811, r := 306211, t := 506468, hrt := by decide, hc1 := Block58112.hc1726811, hpExp := Block58112.hpExp726811, ht := by decide },
  { original := ⟨58340, by norm_num⟩, p := 726811, hp := Block58112.hp726811, r := 406237, t := 12818, hrt := by decide, hc1 := Block58112.hc1726811, hpExp := Block58112.hpExp726811, ht := by decide },
  { original := ⟨58341, by norm_num⟩, p := 726839, hp := Block58112.hp726839, r := 183599, t := 417327, hrt := by decide, hc1 := Block58112.hc1726839, hpExp := Block58112.hpExp726839, ht := by decide },
  { original := ⟨58342, by norm_num⟩, p := 726853, hp := Block58112.hp726853, r := 137520, t := 302022, hrt := by decide, hc1 := Block58112.hc1726853, hpExp := Block58112.hpExp726853, ht := by decide },
  { original := ⟨58343, by norm_num⟩, p := 726853, hp := Block58112.hp726853, r := 141383, t := 312831, hrt := by decide, hc1 := Block58112.hc1726853, hpExp := Block58112.hpExp726853, ht := by decide },
  { original := ⟨58344, by norm_num⟩, p := 726853, hp := Block58112.hp726853, r := 661366, t := 112000, hrt := by decide, hc1 := Block58112.hc1726853, hpExp := Block58112.hpExp726853, ht := by decide },
  { original := ⟨58345, by norm_num⟩, p := 726893, hp := Block58112.hp726893, r := 143758, t := 323812, hrt := by decide, hc1 := Block58112.hc1726893, hpExp := Block58112.hpExp726893, ht := by decide },
  { original := ⟨58346, by norm_num⟩, p := 726893, hp := Block58112.hp726893, r := 201962, t := 713162, hrt := by decide, hc1 := Block58112.hc1726893, hpExp := Block58112.hpExp726893, ht := by decide },
  { original := ⟨58347, by norm_num⟩, p := 726893, hp := Block58112.hp726893, r := 397469, t := 416812, hrt := by decide, hc1 := Block58112.hc1726893, hpExp := Block58112.hpExp726893, ht := by decide },
  { original := ⟨58348, by norm_num⟩, p := 726899, hp := Block58112.hp726899, r := 135143, t := 719658, hrt := by decide, hc1 := Block58112.hc1726899, hpExp := Block58112.hpExp726899, ht := by decide },
  { original := ⟨58349, by norm_num⟩, p := 726911, hp := Block58112.hp726911, r := 596872, t := 368144, hrt := by decide, hc1 := Block58112.hc1726911, hpExp := Block58112.hpExp726911, ht := by decide },
  { original := ⟨58350, by norm_num⟩, p := 726917, hp := Block58112.hp726917, r := 603532, t := 347317, hrt := by decide, hc1 := Block58112.hc1726917, hpExp := Block58112.hpExp726917, ht := by decide },
  { original := ⟨58351, by norm_num⟩, p := 726923, hp := Block58112.hp726923, r := 242131, t := 516438, hrt := by decide, hc1 := Block58112.hc1726923, hpExp := Block58112.hpExp726923, ht := by decide },
  { original := ⟨58352, by norm_num⟩, p := 726983, hp := Block58112.hp726983, r := 375353, t := 572951, hrt := by decide, hc1 := Block58112.hc1726983, hpExp := Block58112.hpExp726983, ht := by decide },
  { original := ⟨58353, by norm_num⟩, p := 726983, hp := Block58112.hp726983, r := 456630, t := 151072, hrt := by decide, hc1 := Block58112.hc1726983, hpExp := Block58112.hpExp726983, ht := by decide },
  { original := ⟨58354, by norm_num⟩, p := 726983, hp := Block58112.hp726983, r := 594755, t := 2960, hrt := by decide, hc1 := Block58112.hc1726983, hpExp := Block58112.hpExp726983, ht := by decide },
  { original := ⟨58355, by norm_num⟩, p := 726991, hp := Block58112.hp726991, r := 339070, t := 34375, hrt := by decide, hc1 := Block58112.hc1726991, hpExp := Block58112.hpExp726991, ht := by decide },
  { original := ⟨58356, by norm_num⟩, p := 727009, hp := Block58112.hp727009, r := 549402, t := 62701, hrt := by decide, hc1 := Block58112.hc1727009, hpExp := Block58112.hpExp727009, ht := by decide },
  { original := ⟨58357, by norm_num⟩, p := 727019, hp := Block58112.hp727019, r := 232352, t := 176150, hrt := by decide, hc1 := Block58112.hc1727019, hpExp := Block58112.hpExp727019, ht := by decide },
  { original := ⟨58358, by norm_num⟩, p := 727019, hp := Block58112.hp727019, r := 694838, t := 690421, hrt := by decide, hc1 := Block58112.hc1727019, hpExp := Block58112.hpExp727019, ht := by decide },
  { original := ⟨58359, by norm_num⟩, p := 727019, hp := Block58112.hp727019, r := 720827, t := 587467, hrt := by decide, hc1 := Block58112.hc1727019, hpExp := Block58112.hpExp727019, ht := by decide },
  { original := ⟨58360, by norm_num⟩, p := 727021, hp := Block58112.hp727021, r := 552630, t := 630623, hrt := by decide, hc1 := Block58112.hc1727021, hpExp := Block58112.hpExp727021, ht := by decide },
  { original := ⟨58361, by norm_num⟩, p := 727049, hp := Block58112.hp727049, r := 202568, t := 14464, hrt := by decide, hc1 := Block58112.hc1727049, hpExp := Block58112.hpExp727049, ht := by decide },
  { original := ⟨58362, by norm_num⟩, p := 727061, hp := Block58112.hp727061, r := 116203, t := 290986, hrt := by decide, hc1 := Block58112.hc1727061, hpExp := Block58112.hpExp727061, ht := by decide },
  { original := ⟨58363, by norm_num⟩, p := 727061, hp := Block58112.hp727061, r := 239954, t := 324927, hrt := by decide, hc1 := Block58112.hc1727061, hpExp := Block58112.hpExp727061, ht := by decide },
  { original := ⟨58364, by norm_num⟩, p := 727061, hp := Block58112.hp727061, r := 629014, t := 111148, hrt := by decide, hc1 := Block58112.hc1727061, hpExp := Block58112.hpExp727061, ht := by decide },
  { original := ⟨58365, by norm_num⟩, p := 727123, hp := Block58112.hp727123, r := 651461, t := 506357, hrt := by decide, hc1 := Block58112.hc1727123, hpExp := Block58112.hpExp727123, ht := by decide },
  { original := ⟨58366, by norm_num⟩, p := 727157, hp := Block58112.hp727157, r := 576712, t := 493752, hrt := by decide, hc1 := Block58112.hc1727157, hpExp := Block58112.hpExp727157, ht := by decide },
  { original := ⟨58367, by norm_num⟩, p := 727159, hp := Block58112.hp727159, r := 374089, t := 640572, hrt := by decide, hc1 := Block58112.hc1727159, hpExp := Block58112.hpExp727159, ht := by decide },
  { original := ⟨58368, by norm_num⟩, p := 727183, hp := Block58112.hp727183, r := 110187, t := 298354, hrt := by decide, hc1 := Block58112.hc1727183, hpExp := Block58112.hpExp727183, ht := by decide },
  { original := ⟨58369, by norm_num⟩, p := 727189, hp := Block58112.hp727189, r := 240141, t := 621879, hrt := by decide, hc1 := Block58112.hc1727189, hpExp := Block58112.hpExp727189, ht := by decide },
  { original := ⟨58370, by norm_num⟩, p := 727201, hp := Block58112.hp727201, r := 509104, t := 464358, hrt := by decide, hc1 := Block58112.hc1727201, hpExp := Block58112.hpExp727201, ht := by decide },
  { original := ⟨58371, by norm_num⟩, p := 727211, hp := Block58112.hp727211, r := 682959, t := 224194, hrt := by decide, hc1 := Block58112.hc1727211, hpExp := Block58112.hpExp727211, ht := by decide },
  { original := ⟨58372, by norm_num⟩, p := 727241, hp := Block58112.hp727241, r := 118276, t := 236505, hrt := by decide, hc1 := Block58112.hc1727241, hpExp := Block58112.hpExp727241, ht := by decide },
  { original := ⟨58373, by norm_num⟩, p := 727249, hp := Block58112.hp727249, r := 677132, t := 232848, hrt := by decide, hc1 := Block58112.hc1727249, hpExp := Block58112.hpExp727249, ht := by decide },
  { original := ⟨58374, by norm_num⟩, p := 727261, hp := Block58112.hp727261, r := 222287, t := 291221, hrt := by decide, hc1 := Block58112.hc1727261, hpExp := Block58112.hpExp727261, ht := by decide },
  { original := ⟨58375, by norm_num⟩, p := 727267, hp := Block58112.hp727267, r := 680965, t := 548620, hrt := by decide, hc1 := Block58112.hc1727267, hpExp := Block58112.hpExp727267, ht := by decide },
  { original := ⟨58376, by norm_num⟩, p := 727289, hp := Block58112.hp727289, r := 5421, t := 184388, hrt := by decide, hc1 := Block58112.hc1727289, hpExp := Block58112.hpExp727289, ht := by decide },
  { original := ⟨58377, by norm_num⟩, p := 727289, hp := Block58112.hp727289, r := 77801, t := 27971, hrt := by decide, hc1 := Block58112.hc1727289, hpExp := Block58112.hpExp727289, ht := by decide },
  { original := ⟨58378, by norm_num⟩, p := 727289, hp := Block58112.hp727289, r := 280349, t := 514930, hrt := by decide, hc1 := Block58112.hc1727289, hpExp := Block58112.hpExp727289, ht := by decide },
  { original := ⟨58379, by norm_num⟩, p := 727297, hp := Block58112.hp727297, r := 432095, t := 650132, hrt := by decide, hc1 := Block58112.hc1727297, hpExp := Block58112.hpExp727297, ht := by decide },
  { original := ⟨58380, by norm_num⟩, p := 727313, hp := Block58112.hp727313, r := 390340, t := 714884, hrt := by decide, hc1 := Block58112.hc1727313, hpExp := Block58112.hpExp727313, ht := by decide },
  { original := ⟨58381, by norm_num⟩, p := 727313, hp := Block58112.hp727313, r := 442590, t := 232357, hrt := by decide, hc1 := Block58112.hc1727313, hpExp := Block58112.hpExp727313, ht := by decide },
  { original := ⟨58382, by norm_num⟩, p := 727313, hp := Block58112.hp727313, r := 618492, t := 507385, hrt := by decide, hc1 := Block58112.hc1727313, hpExp := Block58112.hpExp727313, ht := by decide },
  { original := ⟨58383, by norm_num⟩, p := 727327, hp := Block58112.hp727327, r := 663457, t := 347648, hrt := by decide, hc1 := Block58112.hc1727327, hpExp := Block58112.hpExp727327, ht := by decide },
  { original := ⟨58384, by norm_num⟩, p := 727343, hp := Block58112.hp727343, r := 384832, t := 636909, hrt := by decide, hc1 := Block58112.hc1727343, hpExp := Block58112.hpExp727343, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime58112 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert58112 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert58112_original : CertSeq 58112 cert58112 := by intro i; fin_cases i <;> rfl

theorem cert58112_rawRoot (i : Fin 256) : rawEval (cert58112 i).p (cert58112 i).r = 0 := by
  exact cert_rawRoot (cert58112 i)

@[simp] theorem prime58112_absNorm (i : Fin 256) :
    (prime58112 i).asIdeal.absNorm = (cert58112 i).p := by
  simp [prime58112]

@[simp] theorem prime58112_inertiaDeg (i : Fin 256) :
    (prime58112 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime58112]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert58112_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert58112_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime58112_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime58112_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
