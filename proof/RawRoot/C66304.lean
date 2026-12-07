import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block66304
theorem hp834523 : Nat.Prime 834523 := by norm_num
theorem hc1834523 : (K28Cubic.c1 : ZMod 834523) ≠ 0 := by decide
theorem hpExp834523 : ¬ 834523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 834523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp834569 : Nat.Prime 834569 := by norm_num
theorem hc1834569 : (K28Cubic.c1 : ZMod 834569) ≠ 0 := by decide
theorem hpExp834569 : ¬ 834569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 834569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp834593 : Nat.Prime 834593 := by norm_num
theorem hc1834593 : (K28Cubic.c1 : ZMod 834593) ≠ 0 := by decide
theorem hpExp834593 : ¬ 834593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 834593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp834599 : Nat.Prime 834599 := by norm_num
theorem hc1834599 : (K28Cubic.c1 : ZMod 834599) ≠ 0 := by decide
theorem hpExp834599 : ¬ 834599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 834599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp834607 : Nat.Prime 834607 := by norm_num
theorem hc1834607 : (K28Cubic.c1 : ZMod 834607) ≠ 0 := by decide
theorem hpExp834607 : ¬ 834607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 834607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp834611 : Nat.Prime 834611 := by norm_num
theorem hc1834611 : (K28Cubic.c1 : ZMod 834611) ≠ 0 := by decide
theorem hpExp834611 : ¬ 834611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 834611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp834623 : Nat.Prime 834623 := by norm_num
theorem hc1834623 : (K28Cubic.c1 : ZMod 834623) ≠ 0 := by decide
theorem hpExp834623 : ¬ 834623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 834623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp834629 : Nat.Prime 834629 := by norm_num
theorem hc1834629 : (K28Cubic.c1 : ZMod 834629) ≠ 0 := by decide
theorem hpExp834629 : ¬ 834629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 834629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp834653 : Nat.Prime 834653 := by norm_num
theorem hc1834653 : (K28Cubic.c1 : ZMod 834653) ≠ 0 := by decide
theorem hpExp834653 : ¬ 834653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 834653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp834671 : Nat.Prime 834671 := by norm_num
theorem hc1834671 : (K28Cubic.c1 : ZMod 834671) ≠ 0 := by decide
theorem hpExp834671 : ¬ 834671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 834671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp834703 : Nat.Prime 834703 := by norm_num
theorem hc1834703 : (K28Cubic.c1 : ZMod 834703) ≠ 0 := by decide
theorem hpExp834703 : ¬ 834703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 834703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp834709 : Nat.Prime 834709 := by norm_num
theorem hc1834709 : (K28Cubic.c1 : ZMod 834709) ≠ 0 := by decide
theorem hpExp834709 : ¬ 834709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 834709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp834721 : Nat.Prime 834721 := by norm_num
theorem hc1834721 : (K28Cubic.c1 : ZMod 834721) ≠ 0 := by decide
theorem hpExp834721 : ¬ 834721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 834721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp834761 : Nat.Prime 834761 := by norm_num
theorem hc1834761 : (K28Cubic.c1 : ZMod 834761) ≠ 0 := by decide
theorem hpExp834761 : ¬ 834761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 834761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp834773 : Nat.Prime 834773 := by norm_num
theorem hc1834773 : (K28Cubic.c1 : ZMod 834773) ≠ 0 := by decide
theorem hpExp834773 : ¬ 834773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 834773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp834781 : Nat.Prime 834781 := by norm_num
theorem hc1834781 : (K28Cubic.c1 : ZMod 834781) ≠ 0 := by decide
theorem hpExp834781 : ¬ 834781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 834781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp834787 : Nat.Prime 834787 := by norm_num
theorem hc1834787 : (K28Cubic.c1 : ZMod 834787) ≠ 0 := by decide
theorem hpExp834787 : ¬ 834787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 834787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp834797 : Nat.Prime 834797 := by norm_num
theorem hc1834797 : (K28Cubic.c1 : ZMod 834797) ≠ 0 := by decide
theorem hpExp834797 : ¬ 834797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 834797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp834811 : Nat.Prime 834811 := by norm_num
theorem hc1834811 : (K28Cubic.c1 : ZMod 834811) ≠ 0 := by decide
theorem hpExp834811 : ¬ 834811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 834811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp834829 : Nat.Prime 834829 := by norm_num
theorem hc1834829 : (K28Cubic.c1 : ZMod 834829) ≠ 0 := by decide
theorem hpExp834829 : ¬ 834829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 834829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp834857 : Nat.Prime 834857 := by norm_num
theorem hc1834857 : (K28Cubic.c1 : ZMod 834857) ≠ 0 := by decide
theorem hpExp834857 : ¬ 834857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 834857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp834893 : Nat.Prime 834893 := by norm_num
theorem hc1834893 : (K28Cubic.c1 : ZMod 834893) ≠ 0 := by decide
theorem hpExp834893 : ¬ 834893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 834893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp834913 : Nat.Prime 834913 := by norm_num
theorem hc1834913 : (K28Cubic.c1 : ZMod 834913) ≠ 0 := by decide
theorem hpExp834913 : ¬ 834913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 834913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp834941 : Nat.Prime 834941 := by norm_num
theorem hc1834941 : (K28Cubic.c1 : ZMod 834941) ≠ 0 := by decide
theorem hpExp834941 : ¬ 834941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 834941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp834947 : Nat.Prime 834947 := by norm_num
theorem hc1834947 : (K28Cubic.c1 : ZMod 834947) ≠ 0 := by decide
theorem hpExp834947 : ¬ 834947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 834947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp834949 : Nat.Prime 834949 := by norm_num
theorem hc1834949 : (K28Cubic.c1 : ZMod 834949) ≠ 0 := by decide
theorem hpExp834949 : ¬ 834949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 834949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp834959 : Nat.Prime 834959 := by norm_num
theorem hc1834959 : (K28Cubic.c1 : ZMod 834959) ≠ 0 := by decide
theorem hpExp834959 : ¬ 834959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 834959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp834961 : Nat.Prime 834961 := by norm_num
theorem hc1834961 : (K28Cubic.c1 : ZMod 834961) ≠ 0 := by decide
theorem hpExp834961 : ¬ 834961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 834961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp834983 : Nat.Prime 834983 := by norm_num
theorem hc1834983 : (K28Cubic.c1 : ZMod 834983) ≠ 0 := by decide
theorem hpExp834983 : ¬ 834983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 834983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp835001 : Nat.Prime 835001 := by norm_num
theorem hc1835001 : (K28Cubic.c1 : ZMod 835001) ≠ 0 := by decide
theorem hpExp835001 : ¬ 835001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 835001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp835013 : Nat.Prime 835013 := by norm_num
theorem hc1835013 : (K28Cubic.c1 : ZMod 835013) ≠ 0 := by decide
theorem hpExp835013 : ¬ 835013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 835013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp835033 : Nat.Prime 835033 := by norm_num
theorem hc1835033 : (K28Cubic.c1 : ZMod 835033) ≠ 0 := by decide
theorem hpExp835033 : ¬ 835033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 835033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp835039 : Nat.Prime 835039 := by norm_num
theorem hc1835039 : (K28Cubic.c1 : ZMod 835039) ≠ 0 := by decide
theorem hpExp835039 : ¬ 835039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 835039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp835097 : Nat.Prime 835097 := by norm_num
theorem hc1835097 : (K28Cubic.c1 : ZMod 835097) ≠ 0 := by decide
theorem hpExp835097 : ¬ 835097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 835097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp835099 : Nat.Prime 835099 := by norm_num
theorem hc1835099 : (K28Cubic.c1 : ZMod 835099) ≠ 0 := by decide
theorem hpExp835099 : ¬ 835099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 835099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp835117 : Nat.Prime 835117 := by norm_num
theorem hc1835117 : (K28Cubic.c1 : ZMod 835117) ≠ 0 := by decide
theorem hpExp835117 : ¬ 835117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 835117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp835123 : Nat.Prime 835123 := by norm_num
theorem hc1835123 : (K28Cubic.c1 : ZMod 835123) ≠ 0 := by decide
theorem hpExp835123 : ¬ 835123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 835123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp835139 : Nat.Prime 835139 := by norm_num
theorem hc1835139 : (K28Cubic.c1 : ZMod 835139) ≠ 0 := by decide
theorem hpExp835139 : ¬ 835139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 835139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp835141 : Nat.Prime 835141 := by norm_num
theorem hc1835141 : (K28Cubic.c1 : ZMod 835141) ≠ 0 := by decide
theorem hpExp835141 : ¬ 835141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 835141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp835207 : Nat.Prime 835207 := by norm_num
theorem hc1835207 : (K28Cubic.c1 : ZMod 835207) ≠ 0 := by decide
theorem hpExp835207 : ¬ 835207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 835207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp835213 : Nat.Prime 835213 := by norm_num
theorem hc1835213 : (K28Cubic.c1 : ZMod 835213) ≠ 0 := by decide
theorem hpExp835213 : ¬ 835213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 835213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp835217 : Nat.Prime 835217 := by norm_num
theorem hc1835217 : (K28Cubic.c1 : ZMod 835217) ≠ 0 := by decide
theorem hpExp835217 : ¬ 835217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 835217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp835253 : Nat.Prime 835253 := by norm_num
theorem hc1835253 : (K28Cubic.c1 : ZMod 835253) ≠ 0 := by decide
theorem hpExp835253 : ¬ 835253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 835253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp835271 : Nat.Prime 835271 := by norm_num
theorem hc1835271 : (K28Cubic.c1 : ZMod 835271) ≠ 0 := by decide
theorem hpExp835271 : ¬ 835271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 835271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp835313 : Nat.Prime 835313 := by norm_num
theorem hc1835313 : (K28Cubic.c1 : ZMod 835313) ≠ 0 := by decide
theorem hpExp835313 : ¬ 835313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 835313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp835319 : Nat.Prime 835319 := by norm_num
theorem hc1835319 : (K28Cubic.c1 : ZMod 835319) ≠ 0 := by decide
theorem hpExp835319 : ¬ 835319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 835319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp835321 : Nat.Prime 835321 := by norm_num
theorem hc1835321 : (K28Cubic.c1 : ZMod 835321) ≠ 0 := by decide
theorem hpExp835321 : ¬ 835321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 835321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp835369 : Nat.Prime 835369 := by norm_num
theorem hc1835369 : (K28Cubic.c1 : ZMod 835369) ≠ 0 := by decide
theorem hpExp835369 : ¬ 835369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 835369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp835399 : Nat.Prime 835399 := by norm_num
theorem hc1835399 : (K28Cubic.c1 : ZMod 835399) ≠ 0 := by decide
theorem hpExp835399 : ¬ 835399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 835399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp835427 : Nat.Prime 835427 := by norm_num
theorem hc1835427 : (K28Cubic.c1 : ZMod 835427) ≠ 0 := by decide
theorem hpExp835427 : ¬ 835427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 835427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp835441 : Nat.Prime 835441 := by norm_num
theorem hc1835441 : (K28Cubic.c1 : ZMod 835441) ≠ 0 := by decide
theorem hpExp835441 : ¬ 835441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 835441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp835453 : Nat.Prime 835453 := by norm_num
theorem hc1835453 : (K28Cubic.c1 : ZMod 835453) ≠ 0 := by decide
theorem hpExp835453 : ¬ 835453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 835453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp835531 : Nat.Prime 835531 := by norm_num
theorem hc1835531 : (K28Cubic.c1 : ZMod 835531) ≠ 0 := by decide
theorem hpExp835531 : ¬ 835531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 835531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp835553 : Nat.Prime 835553 := by norm_num
theorem hc1835553 : (K28Cubic.c1 : ZMod 835553) ≠ 0 := by decide
theorem hpExp835553 : ¬ 835553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 835553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp835559 : Nat.Prime 835559 := by norm_num
theorem hc1835559 : (K28Cubic.c1 : ZMod 835559) ≠ 0 := by decide
theorem hpExp835559 : ¬ 835559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 835559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp835591 : Nat.Prime 835591 := by norm_num
theorem hc1835591 : (K28Cubic.c1 : ZMod 835591) ≠ 0 := by decide
theorem hpExp835591 : ¬ 835591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 835591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp835603 : Nat.Prime 835603 := by norm_num
theorem hc1835603 : (K28Cubic.c1 : ZMod 835603) ≠ 0 := by decide
theorem hpExp835603 : ¬ 835603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 835603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp835607 : Nat.Prime 835607 := by norm_num
theorem hc1835607 : (K28Cubic.c1 : ZMod 835607) ≠ 0 := by decide
theorem hpExp835607 : ¬ 835607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 835607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp835633 : Nat.Prime 835633 := by norm_num
theorem hc1835633 : (K28Cubic.c1 : ZMod 835633) ≠ 0 := by decide
theorem hpExp835633 : ¬ 835633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 835633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp835661 : Nat.Prime 835661 := by norm_num
theorem hc1835661 : (K28Cubic.c1 : ZMod 835661) ≠ 0 := by decide
theorem hpExp835661 : ¬ 835661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 835661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp835663 : Nat.Prime 835663 := by norm_num
theorem hc1835663 : (K28Cubic.c1 : ZMod 835663) ≠ 0 := by decide
theorem hpExp835663 : ¬ 835663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 835663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp835673 : Nat.Prime 835673 := by norm_num
theorem hc1835673 : (K28Cubic.c1 : ZMod 835673) ≠ 0 := by decide
theorem hpExp835673 : ¬ 835673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 835673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp835687 : Nat.Prime 835687 := by norm_num
theorem hc1835687 : (K28Cubic.c1 : ZMod 835687) ≠ 0 := by decide
theorem hpExp835687 : ¬ 835687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 835687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp835717 : Nat.Prime 835717 := by norm_num
theorem hc1835717 : (K28Cubic.c1 : ZMod 835717) ≠ 0 := by decide
theorem hpExp835717 : ¬ 835717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 835717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp835733 : Nat.Prime 835733 := by norm_num
theorem hc1835733 : (K28Cubic.c1 : ZMod 835733) ≠ 0 := by decide
theorem hpExp835733 : ¬ 835733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 835733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp835739 : Nat.Prime 835739 := by norm_num
theorem hc1835739 : (K28Cubic.c1 : ZMod 835739) ≠ 0 := by decide
theorem hpExp835739 : ¬ 835739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 835739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp835759 : Nat.Prime 835759 := by norm_num
theorem hc1835759 : (K28Cubic.c1 : ZMod 835759) ≠ 0 := by decide
theorem hpExp835759 : ¬ 835759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 835759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp835789 : Nat.Prime 835789 := by norm_num
theorem hc1835789 : (K28Cubic.c1 : ZMod 835789) ≠ 0 := by decide
theorem hpExp835789 : ¬ 835789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 835789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp835811 : Nat.Prime 835811 := by norm_num
theorem hc1835811 : (K28Cubic.c1 : ZMod 835811) ≠ 0 := by decide
theorem hpExp835811 : ¬ 835811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 835811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp835817 : Nat.Prime 835817 := by norm_num
theorem hc1835817 : (K28Cubic.c1 : ZMod 835817) ≠ 0 := by decide
theorem hpExp835817 : ¬ 835817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 835817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp835819 : Nat.Prime 835819 := by norm_num
theorem hc1835819 : (K28Cubic.c1 : ZMod 835819) ≠ 0 := by decide
theorem hpExp835819 : ¬ 835819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 835819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp835831 : Nat.Prime 835831 := by norm_num
theorem hc1835831 : (K28Cubic.c1 : ZMod 835831) ≠ 0 := by decide
theorem hpExp835831 : ¬ 835831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 835831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp835841 : Nat.Prime 835841 := by norm_num
theorem hc1835841 : (K28Cubic.c1 : ZMod 835841) ≠ 0 := by decide
theorem hpExp835841 : ¬ 835841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 835841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp835847 : Nat.Prime 835847 := by norm_num
theorem hc1835847 : (K28Cubic.c1 : ZMod 835847) ≠ 0 := by decide
theorem hpExp835847 : ¬ 835847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 835847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp835897 : Nat.Prime 835897 := by norm_num
theorem hc1835897 : (K28Cubic.c1 : ZMod 835897) ≠ 0 := by decide
theorem hpExp835897 : ¬ 835897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 835897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp835909 : Nat.Prime 835909 := by norm_num
theorem hc1835909 : (K28Cubic.c1 : ZMod 835909) ≠ 0 := by decide
theorem hpExp835909 : ¬ 835909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 835909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp835927 : Nat.Prime 835927 := by norm_num
theorem hc1835927 : (K28Cubic.c1 : ZMod 835927) ≠ 0 := by decide
theorem hpExp835927 : ¬ 835927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 835927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp835951 : Nat.Prime 835951 := by norm_num
theorem hc1835951 : (K28Cubic.c1 : ZMod 835951) ≠ 0 := by decide
theorem hpExp835951 : ¬ 835951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 835951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp835957 : Nat.Prime 835957 := by norm_num
theorem hc1835957 : (K28Cubic.c1 : ZMod 835957) ≠ 0 := by decide
theorem hpExp835957 : ¬ 835957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 835957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp835973 : Nat.Prime 835973 := by norm_num
theorem hc1835973 : (K28Cubic.c1 : ZMod 835973) ≠ 0 := by decide
theorem hpExp835973 : ¬ 835973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 835973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp835979 : Nat.Prime 835979 := by norm_num
theorem hc1835979 : (K28Cubic.c1 : ZMod 835979) ≠ 0 := by decide
theorem hpExp835979 : ¬ 835979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 835979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp835987 : Nat.Prime 835987 := by norm_num
theorem hc1835987 : (K28Cubic.c1 : ZMod 835987) ≠ 0 := by decide
theorem hpExp835987 : ¬ 835987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 835987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp835993 : Nat.Prime 835993 := by norm_num
theorem hc1835993 : (K28Cubic.c1 : ZMod 835993) ≠ 0 := by decide
theorem hpExp835993 : ¬ 835993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 835993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp836047 : Nat.Prime 836047 := by norm_num
theorem hc1836047 : (K28Cubic.c1 : ZMod 836047) ≠ 0 := by decide
theorem hpExp836047 : ¬ 836047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 836047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp836063 : Nat.Prime 836063 := by norm_num
theorem hc1836063 : (K28Cubic.c1 : ZMod 836063) ≠ 0 := by decide
theorem hpExp836063 : ¬ 836063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 836063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp836107 : Nat.Prime 836107 := by norm_num
theorem hc1836107 : (K28Cubic.c1 : ZMod 836107) ≠ 0 := by decide
theorem hpExp836107 : ¬ 836107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 836107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp836117 : Nat.Prime 836117 := by norm_num
theorem hc1836117 : (K28Cubic.c1 : ZMod 836117) ≠ 0 := by decide
theorem hpExp836117 : ¬ 836117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 836117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp836131 : Nat.Prime 836131 := by norm_num
theorem hc1836131 : (K28Cubic.c1 : ZMod 836131) ≠ 0 := by decide
theorem hpExp836131 : ¬ 836131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 836131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp836137 : Nat.Prime 836137 := by norm_num
theorem hc1836137 : (K28Cubic.c1 : ZMod 836137) ≠ 0 := by decide
theorem hpExp836137 : ¬ 836137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 836137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp836149 : Nat.Prime 836149 := by norm_num
theorem hc1836149 : (K28Cubic.c1 : ZMod 836149) ≠ 0 := by decide
theorem hpExp836149 : ¬ 836149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 836149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp836153 : Nat.Prime 836153 := by norm_num
theorem hc1836153 : (K28Cubic.c1 : ZMod 836153) ≠ 0 := by decide
theorem hpExp836153 : ¬ 836153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 836153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp836159 : Nat.Prime 836159 := by norm_num
theorem hc1836159 : (K28Cubic.c1 : ZMod 836159) ≠ 0 := by decide
theorem hpExp836159 : ¬ 836159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 836159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp836161 : Nat.Prime 836161 := by norm_num
theorem hc1836161 : (K28Cubic.c1 : ZMod 836161) ≠ 0 := by decide
theorem hpExp836161 : ¬ 836161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 836161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp836191 : Nat.Prime 836191 := by norm_num
theorem hc1836191 : (K28Cubic.c1 : ZMod 836191) ≠ 0 := by decide
theorem hpExp836191 : ¬ 836191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 836191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp836203 : Nat.Prime 836203 := by norm_num
theorem hc1836203 : (K28Cubic.c1 : ZMod 836203) ≠ 0 := by decide
theorem hpExp836203 : ¬ 836203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 836203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp836233 : Nat.Prime 836233 := by norm_num
theorem hc1836233 : (K28Cubic.c1 : ZMod 836233) ≠ 0 := by decide
theorem hpExp836233 : ¬ 836233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 836233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp836291 : Nat.Prime 836291 := by norm_num
theorem hc1836291 : (K28Cubic.c1 : ZMod 836291) ≠ 0 := by decide
theorem hpExp836291 : ¬ 836291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 836291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp836327 : Nat.Prime 836327 := by norm_num
theorem hc1836327 : (K28Cubic.c1 : ZMod 836327) ≠ 0 := by decide
theorem hpExp836327 : ¬ 836327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 836327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp836369 : Nat.Prime 836369 := by norm_num
theorem hc1836369 : (K28Cubic.c1 : ZMod 836369) ≠ 0 := by decide
theorem hpExp836369 : ¬ 836369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 836369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp836377 : Nat.Prime 836377 := by norm_num
theorem hc1836377 : (K28Cubic.c1 : ZMod 836377) ≠ 0 := by decide
theorem hpExp836377 : ¬ 836377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 836377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp836387 : Nat.Prime 836387 := by norm_num
theorem hc1836387 : (K28Cubic.c1 : ZMod 836387) ≠ 0 := by decide
theorem hpExp836387 : ¬ 836387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 836387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp836449 : Nat.Prime 836449 := by norm_num
theorem hc1836449 : (K28Cubic.c1 : ZMod 836449) ≠ 0 := by decide
theorem hpExp836449 : ¬ 836449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 836449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp836477 : Nat.Prime 836477 := by norm_num
theorem hc1836477 : (K28Cubic.c1 : ZMod 836477) ≠ 0 := by decide
theorem hpExp836477 : ¬ 836477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 836477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp836497 : Nat.Prime 836497 := by norm_num
theorem hc1836497 : (K28Cubic.c1 : ZMod 836497) ≠ 0 := by decide
theorem hpExp836497 : ¬ 836497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 836497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp836501 : Nat.Prime 836501 := by norm_num
theorem hc1836501 : (K28Cubic.c1 : ZMod 836501) ≠ 0 := by decide
theorem hpExp836501 : ¬ 836501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 836501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp836567 : Nat.Prime 836567 := by norm_num
theorem hc1836567 : (K28Cubic.c1 : ZMod 836567) ≠ 0 := by decide
theorem hpExp836567 : ¬ 836567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 836567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp836573 : Nat.Prime 836573 := by norm_num
theorem hc1836573 : (K28Cubic.c1 : ZMod 836573) ≠ 0 := by decide
theorem hpExp836573 : ¬ 836573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 836573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp836611 : Nat.Prime 836611 := by norm_num
theorem hc1836611 : (K28Cubic.c1 : ZMod 836611) ≠ 0 := by decide
theorem hpExp836611 : ¬ 836611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 836611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp836663 : Nat.Prime 836663 := by norm_num
theorem hc1836663 : (K28Cubic.c1 : ZMod 836663) ≠ 0 := by decide
theorem hpExp836663 : ¬ 836663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 836663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp836683 : Nat.Prime 836683 := by norm_num
theorem hc1836683 : (K28Cubic.c1 : ZMod 836683) ≠ 0 := by decide
theorem hpExp836683 : ¬ 836683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 836683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp836699 : Nat.Prime 836699 := by norm_num
theorem hc1836699 : (K28Cubic.c1 : ZMod 836699) ≠ 0 := by decide
theorem hpExp836699 : ¬ 836699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 836699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp836701 : Nat.Prime 836701 := by norm_num
theorem hc1836701 : (K28Cubic.c1 : ZMod 836701) ≠ 0 := by decide
theorem hpExp836701 : ¬ 836701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 836701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp836713 : Nat.Prime 836713 := by norm_num
theorem hc1836713 : (K28Cubic.c1 : ZMod 836713) ≠ 0 := by decide
theorem hpExp836713 : ¬ 836713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 836713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp836729 : Nat.Prime 836729 := by norm_num
theorem hc1836729 : (K28Cubic.c1 : ZMod 836729) ≠ 0 := by decide
theorem hpExp836729 : ¬ 836729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 836729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp836747 : Nat.Prime 836747 := by norm_num
theorem hc1836747 : (K28Cubic.c1 : ZMod 836747) ≠ 0 := by decide
theorem hpExp836747 : ¬ 836747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 836747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp836761 : Nat.Prime 836761 := by norm_num
theorem hc1836761 : (K28Cubic.c1 : ZMod 836761) ≠ 0 := by decide
theorem hpExp836761 : ¬ 836761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 836761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp836821 : Nat.Prime 836821 := by norm_num
theorem hc1836821 : (K28Cubic.c1 : ZMod 836821) ≠ 0 := by decide
theorem hpExp836821 : ¬ 836821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 836821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp836861 : Nat.Prime 836861 := by norm_num
theorem hc1836861 : (K28Cubic.c1 : ZMod 836861) ≠ 0 := by decide
theorem hpExp836861 : ¬ 836861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 836861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp836873 : Nat.Prime 836873 := by norm_num
theorem hc1836873 : (K28Cubic.c1 : ZMod 836873) ≠ 0 := by decide
theorem hpExp836873 : ¬ 836873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 836873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp836881 : Nat.Prime 836881 := by norm_num
theorem hc1836881 : (K28Cubic.c1 : ZMod 836881) ≠ 0 := by decide
theorem hpExp836881 : ¬ 836881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 836881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp836917 : Nat.Prime 836917 := by norm_num
theorem hc1836917 : (K28Cubic.c1 : ZMod 836917) ≠ 0 := by decide
theorem hpExp836917 : ¬ 836917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 836917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp836971 : Nat.Prime 836971 := by norm_num
theorem hc1836971 : (K28Cubic.c1 : ZMod 836971) ≠ 0 := by decide
theorem hpExp836971 : ¬ 836971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 836971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp837017 : Nat.Prime 837017 := by norm_num
theorem hc1837017 : (K28Cubic.c1 : ZMod 837017) ≠ 0 := by decide
theorem hpExp837017 : ¬ 837017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 837017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp837047 : Nat.Prime 837047 := by norm_num
theorem hc1837047 : (K28Cubic.c1 : ZMod 837047) ≠ 0 := by decide
theorem hpExp837047 : ¬ 837047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 837047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp837071 : Nat.Prime 837071 := by norm_num
theorem hc1837071 : (K28Cubic.c1 : ZMod 837071) ≠ 0 := by decide
theorem hpExp837071 : ¬ 837071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 837071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp837073 : Nat.Prime 837073 := by norm_num
theorem hc1837073 : (K28Cubic.c1 : ZMod 837073) ≠ 0 := by decide
theorem hpExp837073 : ¬ 837073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 837073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp837077 : Nat.Prime 837077 := by norm_num
theorem hc1837077 : (K28Cubic.c1 : ZMod 837077) ≠ 0 := by decide
theorem hpExp837077 : ¬ 837077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 837077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp837107 : Nat.Prime 837107 := by norm_num
theorem hc1837107 : (K28Cubic.c1 : ZMod 837107) ≠ 0 := by decide
theorem hpExp837107 : ¬ 837107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 837107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp837149 : Nat.Prime 837149 := by norm_num
theorem hc1837149 : (K28Cubic.c1 : ZMod 837149) ≠ 0 := by decide
theorem hpExp837149 : ¬ 837149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 837149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp837203 : Nat.Prime 837203 := by norm_num
theorem hc1837203 : (K28Cubic.c1 : ZMod 837203) ≠ 0 := by decide
theorem hpExp837203 : ¬ 837203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 837203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp837271 : Nat.Prime 837271 := by norm_num
theorem hc1837271 : (K28Cubic.c1 : ZMod 837271) ≠ 0 := by decide
theorem hpExp837271 : ¬ 837271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 837271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp837283 : Nat.Prime 837283 := by norm_num
theorem hc1837283 : (K28Cubic.c1 : ZMod 837283) ≠ 0 := by decide
theorem hpExp837283 : ¬ 837283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 837283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp837307 : Nat.Prime 837307 := by norm_num
theorem hc1837307 : (K28Cubic.c1 : ZMod 837307) ≠ 0 := by decide
theorem hpExp837307 : ¬ 837307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 837307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp837313 : Nat.Prime 837313 := by norm_num
theorem hc1837313 : (K28Cubic.c1 : ZMod 837313) ≠ 0 := by decide
theorem hpExp837313 : ¬ 837313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 837313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp837367 : Nat.Prime 837367 := by norm_num
theorem hc1837367 : (K28Cubic.c1 : ZMod 837367) ≠ 0 := by decide
theorem hpExp837367 : ¬ 837367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 837367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp837377 : Nat.Prime 837377 := by norm_num
theorem hc1837377 : (K28Cubic.c1 : ZMod 837377) ≠ 0 := by decide
theorem hpExp837377 : ¬ 837377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 837377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp837409 : Nat.Prime 837409 := by norm_num
theorem hc1837409 : (K28Cubic.c1 : ZMod 837409) ≠ 0 := by decide
theorem hpExp837409 : ¬ 837409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 837409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp837413 : Nat.Prime 837413 := by norm_num
theorem hc1837413 : (K28Cubic.c1 : ZMod 837413) ≠ 0 := by decide
theorem hpExp837413 : ¬ 837413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 837413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp837439 : Nat.Prime 837439 := by norm_num
theorem hc1837439 : (K28Cubic.c1 : ZMod 837439) ≠ 0 := by decide
theorem hpExp837439 : ¬ 837439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 837439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp837461 : Nat.Prime 837461 := by norm_num
theorem hc1837461 : (K28Cubic.c1 : ZMod 837461) ≠ 0 := by decide
theorem hpExp837461 : ¬ 837461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 837461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp837467 : Nat.Prime 837467 := by norm_num
theorem hc1837467 : (K28Cubic.c1 : ZMod 837467) ≠ 0 := by decide
theorem hpExp837467 : ¬ 837467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 837467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp837497 : Nat.Prime 837497 := by norm_num
theorem hc1837497 : (K28Cubic.c1 : ZMod 837497) ≠ 0 := by decide
theorem hpExp837497 : ¬ 837497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 837497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp837509 : Nat.Prime 837509 := by norm_num
theorem hc1837509 : (K28Cubic.c1 : ZMod 837509) ≠ 0 := by decide
theorem hpExp837509 : ¬ 837509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 837509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp837521 : Nat.Prime 837521 := by norm_num
theorem hc1837521 : (K28Cubic.c1 : ZMod 837521) ≠ 0 := by decide
theorem hpExp837521 : ¬ 837521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 837521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp837533 : Nat.Prime 837533 := by norm_num
theorem hc1837533 : (K28Cubic.c1 : ZMod 837533) ≠ 0 := by decide
theorem hpExp837533 : ¬ 837533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 837533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp837583 : Nat.Prime 837583 := by norm_num
theorem hc1837583 : (K28Cubic.c1 : ZMod 837583) ≠ 0 := by decide
theorem hpExp837583 : ¬ 837583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 837583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp837601 : Nat.Prime 837601 := by norm_num
theorem hc1837601 : (K28Cubic.c1 : ZMod 837601) ≠ 0 := by decide
theorem hpExp837601 : ¬ 837601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 837601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp837611 : Nat.Prime 837611 := by norm_num
theorem hc1837611 : (K28Cubic.c1 : ZMod 837611) ≠ 0 := by decide
theorem hpExp837611 : ¬ 837611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 837611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp837619 : Nat.Prime 837619 := by norm_num
theorem hc1837619 : (K28Cubic.c1 : ZMod 837619) ≠ 0 := by decide
theorem hpExp837619 : ¬ 837619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 837619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp837659 : Nat.Prime 837659 := by norm_num
theorem hc1837659 : (K28Cubic.c1 : ZMod 837659) ≠ 0 := by decide
theorem hpExp837659 : ¬ 837659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 837659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp837667 : Nat.Prime 837667 := by norm_num
theorem hc1837667 : (K28Cubic.c1 : ZMod 837667) ≠ 0 := by decide
theorem hpExp837667 : ¬ 837667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 837667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp837673 : Nat.Prime 837673 := by norm_num
theorem hc1837673 : (K28Cubic.c1 : ZMod 837673) ≠ 0 := by decide
theorem hpExp837673 : ¬ 837673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 837673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp837677 : Nat.Prime 837677 := by norm_num
theorem hc1837677 : (K28Cubic.c1 : ZMod 837677) ≠ 0 := by decide
theorem hpExp837677 : ¬ 837677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 837677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp837679 : Nat.Prime 837679 := by norm_num
theorem hc1837679 : (K28Cubic.c1 : ZMod 837679) ≠ 0 := by decide
theorem hpExp837679 : ¬ 837679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 837679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp837731 : Nat.Prime 837731 := by norm_num
theorem hc1837731 : (K28Cubic.c1 : ZMod 837731) ≠ 0 := by decide
theorem hpExp837731 : ¬ 837731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 837731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp837737 : Nat.Prime 837737 := by norm_num
theorem hc1837737 : (K28Cubic.c1 : ZMod 837737) ≠ 0 := by decide
theorem hpExp837737 : ¬ 837737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 837737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp837773 : Nat.Prime 837773 := by norm_num
theorem hc1837773 : (K28Cubic.c1 : ZMod 837773) ≠ 0 := by decide
theorem hpExp837773 : ¬ 837773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 837773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp837797 : Nat.Prime 837797 := by norm_num
theorem hc1837797 : (K28Cubic.c1 : ZMod 837797) ≠ 0 := by decide
theorem hpExp837797 : ¬ 837797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 837797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp837817 : Nat.Prime 837817 := by norm_num
theorem hc1837817 : (K28Cubic.c1 : ZMod 837817) ≠ 0 := by decide
theorem hpExp837817 : ¬ 837817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 837817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp837833 : Nat.Prime 837833 := by norm_num
theorem hc1837833 : (K28Cubic.c1 : ZMod 837833) ≠ 0 := by decide
theorem hpExp837833 : ¬ 837833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 837833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp837847 : Nat.Prime 837847 := by norm_num
theorem hc1837847 : (K28Cubic.c1 : ZMod 837847) ≠ 0 := by decide
theorem hpExp837847 : ¬ 837847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 837847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp837853 : Nat.Prime 837853 := by norm_num
theorem hc1837853 : (K28Cubic.c1 : ZMod 837853) ≠ 0 := by decide
theorem hpExp837853 : ¬ 837853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 837853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp837923 : Nat.Prime 837923 := by norm_num
theorem hc1837923 : (K28Cubic.c1 : ZMod 837923) ≠ 0 := by decide
theorem hpExp837923 : ¬ 837923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 837923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp837929 : Nat.Prime 837929 := by norm_num
theorem hc1837929 : (K28Cubic.c1 : ZMod 837929) ≠ 0 := by decide
theorem hpExp837929 : ¬ 837929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 837929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp837931 : Nat.Prime 837931 := by norm_num
theorem hc1837931 : (K28Cubic.c1 : ZMod 837931) ≠ 0 := by decide
theorem hpExp837931 : ¬ 837931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 837931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp837937 : Nat.Prime 837937 := by norm_num
theorem hc1837937 : (K28Cubic.c1 : ZMod 837937) ≠ 0 := by decide
theorem hpExp837937 : ¬ 837937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 837937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp837979 : Nat.Prime 837979 := by norm_num
theorem hc1837979 : (K28Cubic.c1 : ZMod 837979) ≠ 0 := by decide
theorem hpExp837979 : ¬ 837979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 837979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp838003 : Nat.Prime 838003 := by norm_num
theorem hc1838003 : (K28Cubic.c1 : ZMod 838003) ≠ 0 := by decide
theorem hpExp838003 : ¬ 838003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 838003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp838037 : Nat.Prime 838037 := by norm_num
theorem hc1838037 : (K28Cubic.c1 : ZMod 838037) ≠ 0 := by decide
theorem hpExp838037 : ¬ 838037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 838037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp838039 : Nat.Prime 838039 := by norm_num
theorem hc1838039 : (K28Cubic.c1 : ZMod 838039) ≠ 0 := by decide
theorem hpExp838039 : ¬ 838039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 838039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp838043 : Nat.Prime 838043 := by norm_num
theorem hc1838043 : (K28Cubic.c1 : ZMod 838043) ≠ 0 := by decide
theorem hpExp838043 : ¬ 838043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 838043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp838063 : Nat.Prime 838063 := by norm_num
theorem hc1838063 : (K28Cubic.c1 : ZMod 838063) ≠ 0 := by decide
theorem hpExp838063 : ¬ 838063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 838063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp838069 : Nat.Prime 838069 := by norm_num
theorem hc1838069 : (K28Cubic.c1 : ZMod 838069) ≠ 0 := by decide
theorem hpExp838069 : ¬ 838069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 838069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp838093 : Nat.Prime 838093 := by norm_num
theorem hc1838093 : (K28Cubic.c1 : ZMod 838093) ≠ 0 := by decide
theorem hpExp838093 : ¬ 838093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 838093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp838099 : Nat.Prime 838099 := by norm_num
theorem hc1838099 : (K28Cubic.c1 : ZMod 838099) ≠ 0 := by decide
theorem hpExp838099 : ¬ 838099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 838099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp838133 : Nat.Prime 838133 := by norm_num
theorem hc1838133 : (K28Cubic.c1 : ZMod 838133) ≠ 0 := by decide
theorem hpExp838133 : ¬ 838133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 838133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block66304

/-- Raw-root certificates 66304 through 66559; original columns are stored explicitly. -/
def cert66304 : Fin 256 → RootCert := ![
  { original := ⟨66321, by norm_num⟩, p := 834523, hp := Block66304.hp834523, r := 575348, t := 578592, hrt := by decide, hc1 := Block66304.hc1834523, hpExp := Block66304.hpExp834523, ht := by decide },
  { original := ⟨66322, by norm_num⟩, p := 834569, hp := Block66304.hp834569, r := 774849, t := 481677, hrt := by decide, hc1 := Block66304.hc1834569, hpExp := Block66304.hpExp834569, ht := by decide },
  { original := ⟨66323, by norm_num⟩, p := 834593, hp := Block66304.hp834593, r := 355907, t := 60992, hrt := by decide, hc1 := Block66304.hc1834593, hpExp := Block66304.hpExp834593, ht := by decide },
  { original := ⟨66324, by norm_num⟩, p := 834593, hp := Block66304.hp834593, r := 377345, t := 24089, hrt := by decide, hc1 := Block66304.hc1834593, hpExp := Block66304.hpExp834593, ht := by decide },
  { original := ⟨66325, by norm_num⟩, p := 834593, hp := Block66304.hp834593, r := 707813, t := 749512, hrt := by decide, hc1 := Block66304.hc1834593, hpExp := Block66304.hpExp834593, ht := by decide },
  { original := ⟨66326, by norm_num⟩, p := 834599, hp := Block66304.hp834599, r := 13949, t := 179993, hrt := by decide, hc1 := Block66304.hc1834599, hpExp := Block66304.hpExp834599, ht := by decide },
  { original := ⟨66327, by norm_num⟩, p := 834607, hp := Block66304.hp834607, r := 330018, t := 754391, hrt := by decide, hc1 := Block66304.hc1834607, hpExp := Block66304.hpExp834607, ht := by decide },
  { original := ⟨66328, by norm_num⟩, p := 834611, hp := Block66304.hp834611, r := 333586, t := 522715, hrt := by decide, hc1 := Block66304.hc1834611, hpExp := Block66304.hpExp834611, ht := by decide },
  { original := ⟨66329, by norm_num⟩, p := 834623, hp := Block66304.hp834623, r := 471367, t := 357297, hrt := by decide, hc1 := Block66304.hc1834623, hpExp := Block66304.hpExp834623, ht := by decide },
  { original := ⟨66330, by norm_num⟩, p := 834629, hp := Block66304.hp834629, r := 107235, t := 408172, hrt := by decide, hc1 := Block66304.hc1834629, hpExp := Block66304.hpExp834629, ht := by decide },
  { original := ⟨66331, by norm_num⟩, p := 834629, hp := Block66304.hp834629, r := 188962, t := 812768, hrt := by decide, hc1 := Block66304.hc1834629, hpExp := Block66304.hpExp834629, ht := by decide },
  { original := ⟨66332, by norm_num⟩, p := 834629, hp := Block66304.hp834629, r := 337008, t := 448318, hrt := by decide, hc1 := Block66304.hc1834629, hpExp := Block66304.hpExp834629, ht := by decide },
  { original := ⟨66333, by norm_num⟩, p := 834653, hp := Block66304.hp834653, r := 316644, t := 784911, hrt := by decide, hc1 := Block66304.hc1834653, hpExp := Block66304.hpExp834653, ht := by decide },
  { original := ⟨66334, by norm_num⟩, p := 834671, hp := Block66304.hp834671, r := 79271, t := 159080, hrt := by decide, hc1 := Block66304.hc1834671, hpExp := Block66304.hpExp834671, ht := by decide },
  { original := ⟨66335, by norm_num⟩, p := 834703, hp := Block66304.hp834703, r := 656400, t := 183909, hrt := by decide, hc1 := Block66304.hc1834703, hpExp := Block66304.hpExp834703, ht := by decide },
  { original := ⟨66336, by norm_num⟩, p := 834709, hp := Block66304.hp834709, r := 75544, t := 77745, hrt := by decide, hc1 := Block66304.hc1834709, hpExp := Block66304.hpExp834709, ht := by decide },
  { original := ⟨66337, by norm_num⟩, p := 834721, hp := Block66304.hp834721, r := 722064, t := 66522, hrt := by decide, hc1 := Block66304.hc1834721, hpExp := Block66304.hpExp834721, ht := by decide },
  { original := ⟨66338, by norm_num⟩, p := 834761, hp := Block66304.hp834761, r := 515792, t := 431498, hrt := by decide, hc1 := Block66304.hc1834761, hpExp := Block66304.hpExp834761, ht := by decide },
  { original := ⟨66339, by norm_num⟩, p := 834773, hp := Block66304.hp834773, r := 536576, t := 148897, hrt := by decide, hc1 := Block66304.hc1834773, hpExp := Block66304.hpExp834773, ht := by decide },
  { original := ⟨66340, by norm_num⟩, p := 834781, hp := Block66304.hp834781, r := 98488, t := 486423, hrt := by decide, hc1 := Block66304.hc1834781, hpExp := Block66304.hpExp834781, ht := by decide },
  { original := ⟨66341, by norm_num⟩, p := 834787, hp := Block66304.hp834787, r := 296321, t := 44739, hrt := by decide, hc1 := Block66304.hc1834787, hpExp := Block66304.hpExp834787, ht := by decide },
  { original := ⟨66342, by norm_num⟩, p := 834787, hp := Block66304.hp834787, r := 520381, t := 496557, hrt := by decide, hc1 := Block66304.hc1834787, hpExp := Block66304.hpExp834787, ht := by decide },
  { original := ⟨66343, by norm_num⟩, p := 834787, hp := Block66304.hp834787, r := 696818, t := 293491, hrt := by decide, hc1 := Block66304.hc1834787, hpExp := Block66304.hpExp834787, ht := by decide },
  { original := ⟨66344, by norm_num⟩, p := 834797, hp := Block66304.hp834797, r := 186473, t := 584522, hrt := by decide, hc1 := Block66304.hc1834797, hpExp := Block66304.hpExp834797, ht := by decide },
  { original := ⟨66345, by norm_num⟩, p := 834797, hp := Block66304.hp834797, r := 411713, t := 182034, hrt := by decide, hc1 := Block66304.hc1834797, hpExp := Block66304.hpExp834797, ht := by decide },
  { original := ⟨66346, by norm_num⟩, p := 834797, hp := Block66304.hp834797, r := 418182, t := 68241, hrt := by decide, hc1 := Block66304.hc1834797, hpExp := Block66304.hpExp834797, ht := by decide },
  { original := ⟨66347, by norm_num⟩, p := 834811, hp := Block66304.hp834811, r := 384614, t := 246313, hrt := by decide, hc1 := Block66304.hc1834811, hpExp := Block66304.hpExp834811, ht := by decide },
  { original := ⟨66348, by norm_num⟩, p := 834811, hp := Block66304.hp834811, r := 438284, t := 206374, hrt := by decide, hc1 := Block66304.hc1834811, hpExp := Block66304.hpExp834811, ht := by decide },
  { original := ⟨66349, by norm_num⟩, p := 834811, hp := Block66304.hp834811, r := 489056, t := 382124, hrt := by decide, hc1 := Block66304.hc1834811, hpExp := Block66304.hpExp834811, ht := by decide },
  { original := ⟨66350, by norm_num⟩, p := 834829, hp := Block66304.hp834829, r := 95309, t := 461866, hrt := by decide, hc1 := Block66304.hc1834829, hpExp := Block66304.hpExp834829, ht := by decide },
  { original := ⟨66351, by norm_num⟩, p := 834829, hp := Block66304.hp834829, r := 125331, t := 596785, hrt := by decide, hc1 := Block66304.hc1834829, hpExp := Block66304.hpExp834829, ht := by decide },
  { original := ⟨66352, by norm_num⟩, p := 834829, hp := Block66304.hp834829, r := 731536, t := 611007, hrt := by decide, hc1 := Block66304.hc1834829, hpExp := Block66304.hpExp834829, ht := by decide },
  { original := ⟨66353, by norm_num⟩, p := 834857, hp := Block66304.hp834857, r := 765075, t := 50700, hrt := by decide, hc1 := Block66304.hc1834857, hpExp := Block66304.hpExp834857, ht := by decide },
  { original := ⟨66354, by norm_num⟩, p := 834893, hp := Block66304.hp834893, r := 500918, t := 289744, hrt := by decide, hc1 := Block66304.hc1834893, hpExp := Block66304.hpExp834893, ht := by decide },
  { original := ⟨66355, by norm_num⟩, p := 834913, hp := Block66304.hp834913, r := 18643, t := 717757, hrt := by decide, hc1 := Block66304.hc1834913, hpExp := Block66304.hpExp834913, ht := by decide },
  { original := ⟨66356, by norm_num⟩, p := 834913, hp := Block66304.hp834913, r := 370755, t := 241158, hrt := by decide, hc1 := Block66304.hc1834913, hpExp := Block66304.hpExp834913, ht := by decide },
  { original := ⟨66357, by norm_num⟩, p := 834913, hp := Block66304.hp834913, r := 652399, t := 710911, hrt := by decide, hc1 := Block66304.hc1834913, hpExp := Block66304.hpExp834913, ht := by decide },
  { original := ⟨66358, by norm_num⟩, p := 834941, hp := Block66304.hp834941, r := 63906, t := 678744, hrt := by decide, hc1 := Block66304.hc1834941, hpExp := Block66304.hpExp834941, ht := by decide },
  { original := ⟨66359, by norm_num⟩, p := 834947, hp := Block66304.hp834947, r := 54067, t := 774061, hrt := by decide, hc1 := Block66304.hc1834947, hpExp := Block66304.hpExp834947, ht := by decide },
  { original := ⟨66360, by norm_num⟩, p := 834949, hp := Block66304.hp834949, r := 354818, t := 767399, hrt := by decide, hc1 := Block66304.hc1834949, hpExp := Block66304.hpExp834949, ht := by decide },
  { original := ⟨66361, by norm_num⟩, p := 834949, hp := Block66304.hp834949, r := 472017, t := 317578, hrt := by decide, hc1 := Block66304.hc1834949, hpExp := Block66304.hpExp834949, ht := by decide },
  { original := ⟨66362, by norm_num⟩, p := 834949, hp := Block66304.hp834949, r := 491427, t := 584921, hrt := by decide, hc1 := Block66304.hc1834949, hpExp := Block66304.hpExp834949, ht := by decide },
  { original := ⟨66363, by norm_num⟩, p := 834959, hp := Block66304.hp834959, r := 32200, t := 414409, hrt := by decide, hc1 := Block66304.hc1834959, hpExp := Block66304.hpExp834959, ht := by decide },
  { original := ⟨66364, by norm_num⟩, p := 834961, hp := Block66304.hp834961, r := 75718, t := 196451, hrt := by decide, hc1 := Block66304.hc1834961, hpExp := Block66304.hpExp834961, ht := by decide },
  { original := ⟨66365, by norm_num⟩, p := 834983, hp := Block66304.hp834983, r := 768344, t := 45370, hrt := by decide, hc1 := Block66304.hc1834983, hpExp := Block66304.hpExp834983, ht := by decide },
  { original := ⟨66366, by norm_num⟩, p := 835001, hp := Block66304.hp835001, r := 437102, t := 448668, hrt := by decide, hc1 := Block66304.hc1835001, hpExp := Block66304.hpExp835001, ht := by decide },
  { original := ⟨66367, by norm_num⟩, p := 835013, hp := Block66304.hp835013, r := 288486, t := 659488, hrt := by decide, hc1 := Block66304.hc1835013, hpExp := Block66304.hpExp835013, ht := by decide },
  { original := ⟨66368, by norm_num⟩, p := 835033, hp := Block66304.hp835033, r := 50265, t := 409572, hrt := by decide, hc1 := Block66304.hc1835033, hpExp := Block66304.hpExp835033, ht := by decide },
  { original := ⟨66369, by norm_num⟩, p := 835033, hp := Block66304.hp835033, r := 193976, t := 545611, hrt := by decide, hc1 := Block66304.hc1835033, hpExp := Block66304.hpExp835033, ht := by decide },
  { original := ⟨66370, by norm_num⟩, p := 835033, hp := Block66304.hp835033, r := 364035, t := 714883, hrt := by decide, hc1 := Block66304.hc1835033, hpExp := Block66304.hpExp835033, ht := by decide },
  { original := ⟨66371, by norm_num⟩, p := 835039, hp := Block66304.hp835039, r := 261535, t := 807925, hrt := by decide, hc1 := Block66304.hc1835039, hpExp := Block66304.hpExp835039, ht := by decide },
  { original := ⟨66372, by norm_num⟩, p := 835097, hp := Block66304.hp835097, r := 179494, t := 810131, hrt := by decide, hc1 := Block66304.hc1835097, hpExp := Block66304.hpExp835097, ht := by decide },
  { original := ⟨66373, by norm_num⟩, p := 835099, hp := Block66304.hp835099, r := 601812, t := 328365, hrt := by decide, hc1 := Block66304.hc1835099, hpExp := Block66304.hpExp835099, ht := by decide },
  { original := ⟨66374, by norm_num⟩, p := 835117, hp := Block66304.hp835117, r := 702441, t := 623631, hrt := by decide, hc1 := Block66304.hc1835117, hpExp := Block66304.hpExp835117, ht := by decide },
  { original := ⟨66375, by norm_num⟩, p := 835123, hp := Block66304.hp835123, r := 37063, t := 133348, hrt := by decide, hc1 := Block66304.hc1835123, hpExp := Block66304.hpExp835123, ht := by decide },
  { original := ⟨66376, by norm_num⟩, p := 835139, hp := Block66304.hp835139, r := 14389, t := 457869, hrt := by decide, hc1 := Block66304.hc1835139, hpExp := Block66304.hpExp835139, ht := by decide },
  { original := ⟨66377, by norm_num⟩, p := 835141, hp := Block66304.hp835141, r := 794879, t := 505347, hrt := by decide, hc1 := Block66304.hc1835141, hpExp := Block66304.hpExp835141, ht := by decide },
  { original := ⟨66378, by norm_num⟩, p := 835207, hp := Block66304.hp835207, r := 691814, t := 720053, hrt := by decide, hc1 := Block66304.hc1835207, hpExp := Block66304.hpExp835207, ht := by decide },
  { original := ⟨66379, by norm_num⟩, p := 835213, hp := Block66304.hp835213, r := 754552, t := 46253, hrt := by decide, hc1 := Block66304.hc1835213, hpExp := Block66304.hpExp835213, ht := by decide },
  { original := ⟨66380, by norm_num⟩, p := 835217, hp := Block66304.hp835217, r := 638899, t := 1546, hrt := by decide, hc1 := Block66304.hc1835217, hpExp := Block66304.hpExp835217, ht := by decide },
  { original := ⟨66381, by norm_num⟩, p := 835253, hp := Block66304.hp835253, r := 152054, t := 96867, hrt := by decide, hc1 := Block66304.hc1835253, hpExp := Block66304.hpExp835253, ht := by decide },
  { original := ⟨66382, by norm_num⟩, p := 835271, hp := Block66304.hp835271, r := 723256, t := 708668, hrt := by decide, hc1 := Block66304.hc1835271, hpExp := Block66304.hpExp835271, ht := by decide },
  { original := ⟨66383, by norm_num⟩, p := 835313, hp := Block66304.hp835313, r := 797688, t := 157616, hrt := by decide, hc1 := Block66304.hc1835313, hpExp := Block66304.hpExp835313, ht := by decide },
  { original := ⟨66384, by norm_num⟩, p := 835319, hp := Block66304.hp835319, r := 792601, t := 628459, hrt := by decide, hc1 := Block66304.hc1835319, hpExp := Block66304.hpExp835319, ht := by decide },
  { original := ⟨66385, by norm_num⟩, p := 835321, hp := Block66304.hp835321, r := 407753, t := 152553, hrt := by decide, hc1 := Block66304.hc1835321, hpExp := Block66304.hpExp835321, ht := by decide },
  { original := ⟨66386, by norm_num⟩, p := 835369, hp := Block66304.hp835369, r := 341874, t := 134324, hrt := by decide, hc1 := Block66304.hc1835369, hpExp := Block66304.hpExp835369, ht := by decide },
  { original := ⟨66387, by norm_num⟩, p := 835399, hp := Block66304.hp835399, r := 156524, t := 194190, hrt := by decide, hc1 := Block66304.hc1835399, hpExp := Block66304.hpExp835399, ht := by decide },
  { original := ⟨66388, by norm_num⟩, p := 835427, hp := Block66304.hp835427, r := 351401, t := 590270, hrt := by decide, hc1 := Block66304.hc1835427, hpExp := Block66304.hpExp835427, ht := by decide },
  { original := ⟨66389, by norm_num⟩, p := 835441, hp := Block66304.hp835441, r := 261714, t := 746679, hrt := by decide, hc1 := Block66304.hc1835441, hpExp := Block66304.hpExp835441, ht := by decide },
  { original := ⟨66390, by norm_num⟩, p := 835441, hp := Block66304.hp835441, r := 268912, t := 120571, hrt := by decide, hc1 := Block66304.hc1835441, hpExp := Block66304.hpExp835441, ht := by decide },
  { original := ⟨66391, by norm_num⟩, p := 835441, hp := Block66304.hp835441, r := 697674, t := 803632, hrt := by decide, hc1 := Block66304.hc1835441, hpExp := Block66304.hpExp835441, ht := by decide },
  { original := ⟨66392, by norm_num⟩, p := 835453, hp := Block66304.hp835453, r := 668156, t := 170943, hrt := by decide, hc1 := Block66304.hc1835453, hpExp := Block66304.hpExp835453, ht := by decide },
  { original := ⟨66393, by norm_num⟩, p := 835531, hp := Block66304.hp835531, r := 594918, t := 287203, hrt := by decide, hc1 := Block66304.hc1835531, hpExp := Block66304.hpExp835531, ht := by decide },
  { original := ⟨66394, by norm_num⟩, p := 835553, hp := Block66304.hp835553, r := 267039, t := 327800, hrt := by decide, hc1 := Block66304.hc1835553, hpExp := Block66304.hpExp835553, ht := by decide },
  { original := ⟨66395, by norm_num⟩, p := 835559, hp := Block66304.hp835559, r := 134884, t := 884, hrt := by decide, hc1 := Block66304.hc1835559, hpExp := Block66304.hpExp835559, ht := by decide },
  { original := ⟨66396, by norm_num⟩, p := 835559, hp := Block66304.hp835559, r := 329481, t := 744196, hrt := by decide, hc1 := Block66304.hc1835559, hpExp := Block66304.hpExp835559, ht := by decide },
  { original := ⟨66397, by norm_num⟩, p := 835559, hp := Block66304.hp835559, r := 695246, t := 90479, hrt := by decide, hc1 := Block66304.hc1835559, hpExp := Block66304.hpExp835559, ht := by decide },
  { original := ⟨66398, by norm_num⟩, p := 835591, hp := Block66304.hp835591, r := 236363, t := 717613, hrt := by decide, hc1 := Block66304.hc1835591, hpExp := Block66304.hpExp835591, ht := by decide },
  { original := ⟨66399, by norm_num⟩, p := 835603, hp := Block66304.hp835603, r := 827614, t := 586143, hrt := by decide, hc1 := Block66304.hc1835603, hpExp := Block66304.hpExp835603, ht := by decide },
  { original := ⟨66400, by norm_num⟩, p := 835607, hp := Block66304.hp835607, r := 196593, t := 676992, hrt := by decide, hc1 := Block66304.hc1835607, hpExp := Block66304.hpExp835607, ht := by decide },
  { original := ⟨66401, by norm_num⟩, p := 835633, hp := Block66304.hp835633, r := 325390, t := 806353, hrt := by decide, hc1 := Block66304.hc1835633, hpExp := Block66304.hpExp835633, ht := by decide },
  { original := ⟨66402, by norm_num⟩, p := 835633, hp := Block66304.hp835633, r := 444142, t := 784800, hrt := by decide, hc1 := Block66304.hc1835633, hpExp := Block66304.hpExp835633, ht := by decide },
  { original := ⟨66403, by norm_num⟩, p := 835633, hp := Block66304.hp835633, r := 519018, t := 80113, hrt := by decide, hc1 := Block66304.hc1835633, hpExp := Block66304.hpExp835633, ht := by decide },
  { original := ⟨66404, by norm_num⟩, p := 835661, hp := Block66304.hp835661, r := 744500, t := 394235, hrt := by decide, hc1 := Block66304.hc1835661, hpExp := Block66304.hpExp835661, ht := by decide },
  { original := ⟨66405, by norm_num⟩, p := 835663, hp := Block66304.hp835663, r := 340759, t := 513345, hrt := by decide, hc1 := Block66304.hc1835663, hpExp := Block66304.hpExp835663, ht := by decide },
  { original := ⟨66406, by norm_num⟩, p := 835673, hp := Block66304.hp835673, r := 394665, t := 325202, hrt := by decide, hc1 := Block66304.hc1835673, hpExp := Block66304.hpExp835673, ht := by decide },
  { original := ⟨66407, by norm_num⟩, p := 835687, hp := Block66304.hp835687, r := 745292, t := 172228, hrt := by decide, hc1 := Block66304.hc1835687, hpExp := Block66304.hpExp835687, ht := by decide },
  { original := ⟨66408, by norm_num⟩, p := 835717, hp := Block66304.hp835717, r := 247906, t := 457590, hrt := by decide, hc1 := Block66304.hc1835717, hpExp := Block66304.hpExp835717, ht := by decide },
  { original := ⟨66409, by norm_num⟩, p := 835717, hp := Block66304.hp835717, r := 325205, t := 645778, hrt := by decide, hc1 := Block66304.hc1835717, hpExp := Block66304.hpExp835717, ht := by decide },
  { original := ⟨66410, by norm_num⟩, p := 835717, hp := Block66304.hp835717, r := 719927, t := 568066, hrt := by decide, hc1 := Block66304.hc1835717, hpExp := Block66304.hpExp835717, ht := by decide },
  { original := ⟨66411, by norm_num⟩, p := 835733, hp := Block66304.hp835733, r := 574192, t := 454385, hrt := by decide, hc1 := Block66304.hc1835733, hpExp := Block66304.hpExp835733, ht := by decide },
  { original := ⟨66412, by norm_num⟩, p := 835739, hp := Block66304.hp835739, r := 109723, t := 433578, hrt := by decide, hc1 := Block66304.hc1835739, hpExp := Block66304.hpExp835739, ht := by decide },
  { original := ⟨66413, by norm_num⟩, p := 835739, hp := Block66304.hp835739, r := 171445, t := 214465, hrt := by decide, hc1 := Block66304.hc1835739, hpExp := Block66304.hpExp835739, ht := by decide },
  { original := ⟨66414, by norm_num⟩, p := 835739, hp := Block66304.hp835739, r := 210117, t := 187696, hrt := by decide, hc1 := Block66304.hc1835739, hpExp := Block66304.hpExp835739, ht := by decide },
  { original := ⟨66415, by norm_num⟩, p := 835759, hp := Block66304.hp835759, r := 613918, t := 6008, hrt := by decide, hc1 := Block66304.hc1835759, hpExp := Block66304.hpExp835759, ht := by decide },
  { original := ⟨66416, by norm_num⟩, p := 835789, hp := Block66304.hp835789, r := 724531, t := 556251, hrt := by decide, hc1 := Block66304.hc1835789, hpExp := Block66304.hpExp835789, ht := by decide },
  { original := ⟨66417, by norm_num⟩, p := 835811, hp := Block66304.hp835811, r := 158597, t := 468682, hrt := by decide, hc1 := Block66304.hc1835811, hpExp := Block66304.hpExp835811, ht := by decide },
  { original := ⟨66418, by norm_num⟩, p := 835817, hp := Block66304.hp835817, r := 346251, t := 133246, hrt := by decide, hc1 := Block66304.hc1835817, hpExp := Block66304.hpExp835817, ht := by decide },
  { original := ⟨66419, by norm_num⟩, p := 835819, hp := Block66304.hp835819, r := 548223, t := 84099, hrt := by decide, hc1 := Block66304.hc1835819, hpExp := Block66304.hpExp835819, ht := by decide },
  { original := ⟨66420, by norm_num⟩, p := 835831, hp := Block66304.hp835831, r := 231402, t := 741756, hrt := by decide, hc1 := Block66304.hc1835831, hpExp := Block66304.hpExp835831, ht := by decide },
  { original := ⟨66421, by norm_num⟩, p := 835831, hp := Block66304.hp835831, r := 246700, t := 218880, hrt := by decide, hc1 := Block66304.hc1835831, hpExp := Block66304.hpExp835831, ht := by decide },
  { original := ⟨66422, by norm_num⟩, p := 835831, hp := Block66304.hp835831, r := 514831, t := 711026, hrt := by decide, hc1 := Block66304.hc1835831, hpExp := Block66304.hpExp835831, ht := by decide },
  { original := ⟨66423, by norm_num⟩, p := 835841, hp := Block66304.hp835841, r := 832275, t := 786986, hrt := by decide, hc1 := Block66304.hc1835841, hpExp := Block66304.hpExp835841, ht := by decide },
  { original := ⟨66424, by norm_num⟩, p := 835847, hp := Block66304.hp835847, r := 446851, t := 692176, hrt := by decide, hc1 := Block66304.hc1835847, hpExp := Block66304.hpExp835847, ht := by decide },
  { original := ⟨66425, by norm_num⟩, p := 835897, hp := Block66304.hp835897, r := 633126, t := 547874, hrt := by decide, hc1 := Block66304.hc1835897, hpExp := Block66304.hpExp835897, ht := by decide },
  { original := ⟨66426, by norm_num⟩, p := 835897, hp := Block66304.hp835897, r := 732071, t := 258447, hrt := by decide, hc1 := Block66304.hc1835897, hpExp := Block66304.hpExp835897, ht := by decide },
  { original := ⟨66427, by norm_num⟩, p := 835897, hp := Block66304.hp835897, r := 769996, t := 29576, hrt := by decide, hc1 := Block66304.hc1835897, hpExp := Block66304.hpExp835897, ht := by decide },
  { original := ⟨66428, by norm_num⟩, p := 835909, hp := Block66304.hp835909, r := 320482, t := 598360, hrt := by decide, hc1 := Block66304.hc1835909, hpExp := Block66304.hpExp835909, ht := by decide },
  { original := ⟨66429, by norm_num⟩, p := 835909, hp := Block66304.hp835909, r := 625779, t := 562528, hrt := by decide, hc1 := Block66304.hc1835909, hpExp := Block66304.hpExp835909, ht := by decide },
  { original := ⟨66430, by norm_num⟩, p := 835909, hp := Block66304.hp835909, r := 675959, t := 510930, hrt := by decide, hc1 := Block66304.hc1835909, hpExp := Block66304.hpExp835909, ht := by decide },
  { original := ⟨66431, by norm_num⟩, p := 835927, hp := Block66304.hp835927, r := 143098, t := 84643, hrt := by decide, hc1 := Block66304.hc1835927, hpExp := Block66304.hpExp835927, ht := by decide },
  { original := ⟨66432, by norm_num⟩, p := 835927, hp := Block66304.hp835927, r := 639355, t := 234640, hrt := by decide, hc1 := Block66304.hc1835927, hpExp := Block66304.hpExp835927, ht := by decide },
  { original := ⟨66433, by norm_num⟩, p := 835927, hp := Block66304.hp835927, r := 754446, t := 516644, hrt := by decide, hc1 := Block66304.hc1835927, hpExp := Block66304.hpExp835927, ht := by decide },
  { original := ⟨66434, by norm_num⟩, p := 835951, hp := Block66304.hp835951, r := 636459, t := 48084, hrt := by decide, hc1 := Block66304.hc1835951, hpExp := Block66304.hpExp835951, ht := by decide },
  { original := ⟨66435, by norm_num⟩, p := 835951, hp := Block66304.hp835951, r := 775480, t := 107375, hrt := by decide, hc1 := Block66304.hc1835951, hpExp := Block66304.hpExp835951, ht := by decide },
  { original := ⟨66436, by norm_num⟩, p := 835951, hp := Block66304.hp835951, r := 816226, t := 680492, hrt := by decide, hc1 := Block66304.hc1835951, hpExp := Block66304.hpExp835951, ht := by decide },
  { original := ⟨66437, by norm_num⟩, p := 835957, hp := Block66304.hp835957, r := 661351, t := 745898, hrt := by decide, hc1 := Block66304.hc1835957, hpExp := Block66304.hpExp835957, ht := by decide },
  { original := ⟨66438, by norm_num⟩, p := 835973, hp := Block66304.hp835973, r := 735479, t := 245661, hrt := by decide, hc1 := Block66304.hc1835973, hpExp := Block66304.hpExp835973, ht := by decide },
  { original := ⟨66439, by norm_num⟩, p := 835979, hp := Block66304.hp835979, r := 685254, t := 144476, hrt := by decide, hc1 := Block66304.hc1835979, hpExp := Block66304.hpExp835979, ht := by decide },
  { original := ⟨66440, by norm_num⟩, p := 835987, hp := Block66304.hp835987, r := 236831, t := 399734, hrt := by decide, hc1 := Block66304.hc1835987, hpExp := Block66304.hpExp835987, ht := by decide },
  { original := ⟨66441, by norm_num⟩, p := 835993, hp := Block66304.hp835993, r := 109783, t := 446992, hrt := by decide, hc1 := Block66304.hc1835993, hpExp := Block66304.hpExp835993, ht := by decide },
  { original := ⟨66442, by norm_num⟩, p := 835993, hp := Block66304.hp835993, r := 137785, t := 683778, hrt := by decide, hc1 := Block66304.hc1835993, hpExp := Block66304.hpExp835993, ht := by decide },
  { original := ⟨66443, by norm_num⟩, p := 835993, hp := Block66304.hp835993, r := 512856, t := 541216, hrt := by decide, hc1 := Block66304.hc1835993, hpExp := Block66304.hpExp835993, ht := by decide },
  { original := ⟨66444, by norm_num⟩, p := 836047, hp := Block66304.hp836047, r := 763114, t := 431374, hrt := by decide, hc1 := Block66304.hc1836047, hpExp := Block66304.hpExp836047, ht := by decide },
  { original := ⟨66445, by norm_num⟩, p := 836063, hp := Block66304.hp836063, r := 34018, t := 535729, hrt := by decide, hc1 := Block66304.hc1836063, hpExp := Block66304.hpExp836063, ht := by decide },
  { original := ⟨66446, by norm_num⟩, p := 836063, hp := Block66304.hp836063, r := 242996, t := 738291, hrt := by decide, hc1 := Block66304.hc1836063, hpExp := Block66304.hpExp836063, ht := by decide },
  { original := ⟨66447, by norm_num⟩, p := 836063, hp := Block66304.hp836063, r := 553376, t := 398106, hrt := by decide, hc1 := Block66304.hc1836063, hpExp := Block66304.hpExp836063, ht := by decide },
  { original := ⟨66448, by norm_num⟩, p := 836107, hp := Block66304.hp836107, r := 81013, t := 403921, hrt := by decide, hc1 := Block66304.hc1836107, hpExp := Block66304.hpExp836107, ht := by decide },
  { original := ⟨66449, by norm_num⟩, p := 836117, hp := Block66304.hp836117, r := 703439, t := 666360, hrt := by decide, hc1 := Block66304.hc1836117, hpExp := Block66304.hpExp836117, ht := by decide },
  { original := ⟨66450, by norm_num⟩, p := 836131, hp := Block66304.hp836131, r := 276234, t := 319940, hrt := by decide, hc1 := Block66304.hc1836131, hpExp := Block66304.hpExp836131, ht := by decide },
  { original := ⟨66451, by norm_num⟩, p := 836137, hp := Block66304.hp836137, r := 539746, t := 798840, hrt := by decide, hc1 := Block66304.hc1836137, hpExp := Block66304.hpExp836137, ht := by decide },
  { original := ⟨66452, by norm_num⟩, p := 836149, hp := Block66304.hp836149, r := 721679, t := 477912, hrt := by decide, hc1 := Block66304.hc1836149, hpExp := Block66304.hpExp836149, ht := by decide },
  { original := ⟨66453, by norm_num⟩, p := 836153, hp := Block66304.hp836153, r := 193618, t := 174424, hrt := by decide, hc1 := Block66304.hc1836153, hpExp := Block66304.hpExp836153, ht := by decide },
  { original := ⟨66454, by norm_num⟩, p := 836153, hp := Block66304.hp836153, r := 444662, t := 589829, hrt := by decide, hc1 := Block66304.hc1836153, hpExp := Block66304.hpExp836153, ht := by decide },
  { original := ⟨66455, by norm_num⟩, p := 836153, hp := Block66304.hp836153, r := 550580, t := 71900, hrt := by decide, hc1 := Block66304.hc1836153, hpExp := Block66304.hpExp836153, ht := by decide },
  { original := ⟨66456, by norm_num⟩, p := 836159, hp := Block66304.hp836159, r := 77341, t := 806315, hrt := by decide, hc1 := Block66304.hc1836159, hpExp := Block66304.hpExp836159, ht := by decide },
  { original := ⟨66457, by norm_num⟩, p := 836159, hp := Block66304.hp836159, r := 196146, t := 757212, hrt := by decide, hc1 := Block66304.hc1836159, hpExp := Block66304.hpExp836159, ht := by decide },
  { original := ⟨66458, by norm_num⟩, p := 836159, hp := Block66304.hp836159, r := 404192, t := 108791, hrt := by decide, hc1 := Block66304.hc1836159, hpExp := Block66304.hpExp836159, ht := by decide },
  { original := ⟨66459, by norm_num⟩, p := 836161, hp := Block66304.hp836161, r := 154223, t := 411811, hrt := by decide, hc1 := Block66304.hc1836161, hpExp := Block66304.hpExp836161, ht := by decide },
  { original := ⟨66460, by norm_num⟩, p := 836191, hp := Block66304.hp836191, r := 121686, t := 622398, hrt := by decide, hc1 := Block66304.hc1836191, hpExp := Block66304.hpExp836191, ht := by decide },
  { original := ⟨66461, by norm_num⟩, p := 836191, hp := Block66304.hp836191, r := 587254, t := 651839, hrt := by decide, hc1 := Block66304.hc1836191, hpExp := Block66304.hpExp836191, ht := by decide },
  { original := ⟨66462, by norm_num⟩, p := 836191, hp := Block66304.hp836191, r := 587345, t := 398145, hrt := by decide, hc1 := Block66304.hc1836191, hpExp := Block66304.hpExp836191, ht := by decide },
  { original := ⟨66463, by norm_num⟩, p := 836203, hp := Block66304.hp836203, r := 645990, t := 681271, hrt := by decide, hc1 := Block66304.hc1836203, hpExp := Block66304.hpExp836203, ht := by decide },
  { original := ⟨66464, by norm_num⟩, p := 836233, hp := Block66304.hp836233, r := 107812, t := 512930, hrt := by decide, hc1 := Block66304.hc1836233, hpExp := Block66304.hpExp836233, ht := by decide },
  { original := ⟨66465, by norm_num⟩, p := 836291, hp := Block66304.hp836291, r := 170729, t := 213705, hrt := by decide, hc1 := Block66304.hc1836291, hpExp := Block66304.hpExp836291, ht := by decide },
  { original := ⟨66466, by norm_num⟩, p := 836327, hp := Block66304.hp836327, r := 71132, t := 327718, hrt := by decide, hc1 := Block66304.hc1836327, hpExp := Block66304.hpExp836327, ht := by decide },
  { original := ⟨66467, by norm_num⟩, p := 836369, hp := Block66304.hp836369, r := 126421, t := 372841, hrt := by decide, hc1 := Block66304.hc1836369, hpExp := Block66304.hpExp836369, ht := by decide },
  { original := ⟨66468, by norm_num⟩, p := 836369, hp := Block66304.hp836369, r := 155715, t := 251939, hrt := by decide, hc1 := Block66304.hc1836369, hpExp := Block66304.hpExp836369, ht := by decide },
  { original := ⟨66469, by norm_num⟩, p := 836369, hp := Block66304.hp836369, r := 523471, t := 211589, hrt := by decide, hc1 := Block66304.hc1836369, hpExp := Block66304.hpExp836369, ht := by decide },
  { original := ⟨66470, by norm_num⟩, p := 836377, hp := Block66304.hp836377, r := 623985, t := 19101, hrt := by decide, hc1 := Block66304.hc1836377, hpExp := Block66304.hpExp836377, ht := by decide },
  { original := ⟨66471, by norm_num⟩, p := 836387, hp := Block66304.hp836387, r := 31605, t := 35660, hrt := by decide, hc1 := Block66304.hc1836387, hpExp := Block66304.hpExp836387, ht := by decide },
  { original := ⟨66472, by norm_num⟩, p := 836449, hp := Block66304.hp836449, r := 531914, t := 501458, hrt := by decide, hc1 := Block66304.hc1836449, hpExp := Block66304.hpExp836449, ht := by decide },
  { original := ⟨66473, by norm_num⟩, p := 836449, hp := Block66304.hp836449, r := 752670, t := 306353, hrt := by decide, hc1 := Block66304.hc1836449, hpExp := Block66304.hpExp836449, ht := by decide },
  { original := ⟨66474, by norm_num⟩, p := 836449, hp := Block66304.hp836449, r := 783279, t := 28638, hrt := by decide, hc1 := Block66304.hc1836449, hpExp := Block66304.hpExp836449, ht := by decide },
  { original := ⟨66475, by norm_num⟩, p := 836477, hp := Block66304.hp836477, r := 736696, t := 59243, hrt := by decide, hc1 := Block66304.hc1836477, hpExp := Block66304.hpExp836477, ht := by decide },
  { original := ⟨66476, by norm_num⟩, p := 836497, hp := Block66304.hp836497, r := 685985, t := 540953, hrt := by decide, hc1 := Block66304.hc1836497, hpExp := Block66304.hpExp836497, ht := by decide },
  { original := ⟨66477, by norm_num⟩, p := 836501, hp := Block66304.hp836501, r := 663311, t := 584755, hrt := by decide, hc1 := Block66304.hc1836501, hpExp := Block66304.hpExp836501, ht := by decide },
  { original := ⟨66478, by norm_num⟩, p := 836567, hp := Block66304.hp836567, r := 643775, t := 703520, hrt := by decide, hc1 := Block66304.hc1836567, hpExp := Block66304.hpExp836567, ht := by decide },
  { original := ⟨66479, by norm_num⟩, p := 836573, hp := Block66304.hp836573, r := 320657, t := 64605, hrt := by decide, hc1 := Block66304.hc1836573, hpExp := Block66304.hpExp836573, ht := by decide },
  { original := ⟨66480, by norm_num⟩, p := 836611, hp := Block66304.hp836611, r := 115932, t := 461367, hrt := by decide, hc1 := Block66304.hc1836611, hpExp := Block66304.hpExp836611, ht := by decide },
  { original := ⟨66481, by norm_num⟩, p := 836611, hp := Block66304.hp836611, r := 685281, t := 416775, hrt := by decide, hc1 := Block66304.hc1836611, hpExp := Block66304.hpExp836611, ht := by decide },
  { original := ⟨66482, by norm_num⟩, p := 836611, hp := Block66304.hp836611, r := 776434, t := 795080, hrt := by decide, hc1 := Block66304.hc1836611, hpExp := Block66304.hpExp836611, ht := by decide },
  { original := ⟨66483, by norm_num⟩, p := 836663, hp := Block66304.hp836663, r := 526177, t := 117947, hrt := by decide, hc1 := Block66304.hc1836663, hpExp := Block66304.hpExp836663, ht := by decide },
  { original := ⟨66484, by norm_num⟩, p := 836683, hp := Block66304.hp836683, r := 525363, t := 66509, hrt := by decide, hc1 := Block66304.hc1836683, hpExp := Block66304.hpExp836683, ht := by decide },
  { original := ⟨66485, by norm_num⟩, p := 836699, hp := Block66304.hp836699, r := 436070, t := 766149, hrt := by decide, hc1 := Block66304.hc1836699, hpExp := Block66304.hpExp836699, ht := by decide },
  { original := ⟨66486, by norm_num⟩, p := 836701, hp := Block66304.hp836701, r := 700569, t := 95152, hrt := by decide, hc1 := Block66304.hc1836701, hpExp := Block66304.hpExp836701, ht := by decide },
  { original := ⟨66487, by norm_num⟩, p := 836713, hp := Block66304.hp836713, r := 51320, t := 513745, hrt := by decide, hc1 := Block66304.hc1836713, hpExp := Block66304.hpExp836713, ht := by decide },
  { original := ⟨66488, by norm_num⟩, p := 836729, hp := Block66304.hp836729, r := 297815, t := 494116, hrt := by decide, hc1 := Block66304.hc1836729, hpExp := Block66304.hpExp836729, ht := by decide },
  { original := ⟨66489, by norm_num⟩, p := 836747, hp := Block66304.hp836747, r := 181158, t := 44872, hrt := by decide, hc1 := Block66304.hc1836747, hpExp := Block66304.hpExp836747, ht := by decide },
  { original := ⟨66490, by norm_num⟩, p := 836747, hp := Block66304.hp836747, r := 185423, t := 482366, hrt := by decide, hc1 := Block66304.hc1836747, hpExp := Block66304.hpExp836747, ht := by decide },
  { original := ⟨66491, by norm_num⟩, p := 836747, hp := Block66304.hp836747, r := 568029, t := 309509, hrt := by decide, hc1 := Block66304.hc1836747, hpExp := Block66304.hpExp836747, ht := by decide },
  { original := ⟨66492, by norm_num⟩, p := 836761, hp := Block66304.hp836761, r := 602627, t := 285936, hrt := by decide, hc1 := Block66304.hc1836761, hpExp := Block66304.hpExp836761, ht := by decide },
  { original := ⟨66493, by norm_num⟩, p := 836821, hp := Block66304.hp836821, r := 495043, t := 681987, hrt := by decide, hc1 := Block66304.hc1836821, hpExp := Block66304.hpExp836821, ht := by decide },
  { original := ⟨66494, by norm_num⟩, p := 836861, hp := Block66304.hp836861, r := 197250, t := 764589, hrt := by decide, hc1 := Block66304.hc1836861, hpExp := Block66304.hpExp836861, ht := by decide },
  { original := ⟨66495, by norm_num⟩, p := 836873, hp := Block66304.hp836873, r := 13023, t := 496087, hrt := by decide, hc1 := Block66304.hc1836873, hpExp := Block66304.hpExp836873, ht := by decide },
  { original := ⟨66496, by norm_num⟩, p := 836873, hp := Block66304.hp836873, r := 89120, t := 619211, hrt := by decide, hc1 := Block66304.hc1836873, hpExp := Block66304.hpExp836873, ht := by decide },
  { original := ⟨66497, by norm_num⟩, p := 836873, hp := Block66304.hp836873, r := 373301, t := 558448, hrt := by decide, hc1 := Block66304.hc1836873, hpExp := Block66304.hpExp836873, ht := by decide },
  { original := ⟨66498, by norm_num⟩, p := 836881, hp := Block66304.hp836881, r := 173964, t := 571310, hrt := by decide, hc1 := Block66304.hc1836881, hpExp := Block66304.hpExp836881, ht := by decide },
  { original := ⟨66499, by norm_num⟩, p := 836881, hp := Block66304.hp836881, r := 548940, t := 492263, hrt := by decide, hc1 := Block66304.hc1836881, hpExp := Block66304.hpExp836881, ht := by decide },
  { original := ⟨66500, by norm_num⟩, p := 836881, hp := Block66304.hp836881, r := 606022, t := 610189, hrt := by decide, hc1 := Block66304.hc1836881, hpExp := Block66304.hpExp836881, ht := by decide },
  { original := ⟨66501, by norm_num⟩, p := 836917, hp := Block66304.hp836917, r := 473756, t := 145926, hrt := by decide, hc1 := Block66304.hc1836917, hpExp := Block66304.hpExp836917, ht := by decide },
  { original := ⟨66502, by norm_num⟩, p := 836971, hp := Block66304.hp836971, r := 390196, t := 229726, hrt := by decide, hc1 := Block66304.hc1836971, hpExp := Block66304.hpExp836971, ht := by decide },
  { original := ⟨66503, by norm_num⟩, p := 837017, hp := Block66304.hp837017, r := 547188, t := 60218, hrt := by decide, hc1 := Block66304.hc1837017, hpExp := Block66304.hpExp837017, ht := by decide },
  { original := ⟨66504, by norm_num⟩, p := 837047, hp := Block66304.hp837047, r := 267561, t := 505771, hrt := by decide, hc1 := Block66304.hc1837047, hpExp := Block66304.hpExp837047, ht := by decide },
  { original := ⟨66505, by norm_num⟩, p := 837071, hp := Block66304.hp837071, r := 443513, t := 288554, hrt := by decide, hc1 := Block66304.hc1837071, hpExp := Block66304.hpExp837071, ht := by decide },
  { original := ⟨66506, by norm_num⟩, p := 837073, hp := Block66304.hp837073, r := 524099, t := 105642, hrt := by decide, hc1 := Block66304.hc1837073, hpExp := Block66304.hpExp837073, ht := by decide },
  { original := ⟨66507, by norm_num⟩, p := 837077, hp := Block66304.hp837077, r := 289498, t := 178319, hrt := by decide, hc1 := Block66304.hc1837077, hpExp := Block66304.hpExp837077, ht := by decide },
  { original := ⟨66508, by norm_num⟩, p := 837107, hp := Block66304.hp837107, r := 576145, t := 508081, hrt := by decide, hc1 := Block66304.hc1837107, hpExp := Block66304.hpExp837107, ht := by decide },
  { original := ⟨66509, by norm_num⟩, p := 837149, hp := Block66304.hp837149, r := 414302, t := 189312, hrt := by decide, hc1 := Block66304.hc1837149, hpExp := Block66304.hpExp837149, ht := by decide },
  { original := ⟨66510, by norm_num⟩, p := 837203, hp := Block66304.hp837203, r := 634553, t := 582196, hrt := by decide, hc1 := Block66304.hc1837203, hpExp := Block66304.hpExp837203, ht := by decide },
  { original := ⟨66511, by norm_num⟩, p := 837271, hp := Block66304.hp837271, r := 272453, t := 508413, hrt := by decide, hc1 := Block66304.hc1837271, hpExp := Block66304.hpExp837271, ht := by decide },
  { original := ⟨66512, by norm_num⟩, p := 837283, hp := Block66304.hp837283, r := 229774, t := 298963, hrt := by decide, hc1 := Block66304.hc1837283, hpExp := Block66304.hpExp837283, ht := by decide },
  { original := ⟨66513, by norm_num⟩, p := 837283, hp := Block66304.hp837283, r := 382674, t := 656889, hrt := by decide, hc1 := Block66304.hc1837283, hpExp := Block66304.hpExp837283, ht := by decide },
  { original := ⟨66514, by norm_num⟩, p := 837283, hp := Block66304.hp837283, r := 628325, t := 718714, hrt := by decide, hc1 := Block66304.hc1837283, hpExp := Block66304.hpExp837283, ht := by decide },
  { original := ⟨66515, by norm_num⟩, p := 837307, hp := Block66304.hp837307, r := 797966, t := 391709, hrt := by decide, hc1 := Block66304.hc1837307, hpExp := Block66304.hpExp837307, ht := by decide },
  { original := ⟨66516, by norm_num⟩, p := 837313, hp := Block66304.hp837313, r := 213535, t := 312561, hrt := by decide, hc1 := Block66304.hc1837313, hpExp := Block66304.hpExp837313, ht := by decide },
  { original := ⟨66517, by norm_num⟩, p := 837367, hp := Block66304.hp837367, r := 98750, t := 482075, hrt := by decide, hc1 := Block66304.hc1837367, hpExp := Block66304.hpExp837367, ht := by decide },
  { original := ⟨66518, by norm_num⟩, p := 837377, hp := Block66304.hp837377, r := 211801, t := 374438, hrt := by decide, hc1 := Block66304.hc1837377, hpExp := Block66304.hpExp837377, ht := by decide },
  { original := ⟨66519, by norm_num⟩, p := 837409, hp := Block66304.hp837409, r := 274701, t := 343366, hrt := by decide, hc1 := Block66304.hc1837409, hpExp := Block66304.hpExp837409, ht := by decide },
  { original := ⟨66520, by norm_num⟩, p := 837409, hp := Block66304.hp837409, r := 297298, t := 655393, hrt := by decide, hc1 := Block66304.hc1837409, hpExp := Block66304.hpExp837409, ht := by decide },
  { original := ⟨66521, by norm_num⟩, p := 837409, hp := Block66304.hp837409, r := 490958, t := 676059, hrt := by decide, hc1 := Block66304.hc1837409, hpExp := Block66304.hpExp837409, ht := by decide },
  { original := ⟨66522, by norm_num⟩, p := 837413, hp := Block66304.hp837413, r := 615613, t := 751006, hrt := by decide, hc1 := Block66304.hc1837413, hpExp := Block66304.hpExp837413, ht := by decide },
  { original := ⟨66523, by norm_num⟩, p := 837439, hp := Block66304.hp837439, r := 835186, t := 29385, hrt := by decide, hc1 := Block66304.hc1837439, hpExp := Block66304.hpExp837439, ht := by decide },
  { original := ⟨66524, by norm_num⟩, p := 837461, hp := Block66304.hp837461, r := 196157, t := 605569, hrt := by decide, hc1 := Block66304.hc1837461, hpExp := Block66304.hpExp837461, ht := by decide },
  { original := ⟨66525, by norm_num⟩, p := 837461, hp := Block66304.hp837461, r := 273727, t := 824739, hrt := by decide, hc1 := Block66304.hc1837461, hpExp := Block66304.hpExp837461, ht := by decide },
  { original := ⟨66526, by norm_num⟩, p := 837461, hp := Block66304.hp837461, r := 809041, t := 244614, hrt := by decide, hc1 := Block66304.hc1837461, hpExp := Block66304.hpExp837461, ht := by decide },
  { original := ⟨66527, by norm_num⟩, p := 837467, hp := Block66304.hp837467, r := 177944, t := 686525, hrt := by decide, hc1 := Block66304.hc1837467, hpExp := Block66304.hpExp837467, ht := by decide },
  { original := ⟨66528, by norm_num⟩, p := 837497, hp := Block66304.hp837497, r := 510954, t := 63281, hrt := by decide, hc1 := Block66304.hc1837497, hpExp := Block66304.hpExp837497, ht := by decide },
  { original := ⟨66529, by norm_num⟩, p := 837509, hp := Block66304.hp837509, r := 446978, t := 341252, hrt := by decide, hc1 := Block66304.hc1837509, hpExp := Block66304.hpExp837509, ht := by decide },
  { original := ⟨66530, by norm_num⟩, p := 837521, hp := Block66304.hp837521, r := 773204, t := 815757, hrt := by decide, hc1 := Block66304.hc1837521, hpExp := Block66304.hpExp837521, ht := by decide },
  { original := ⟨66531, by norm_num⟩, p := 837533, hp := Block66304.hp837533, r := 221425, t := 59914, hrt := by decide, hc1 := Block66304.hc1837533, hpExp := Block66304.hpExp837533, ht := by decide },
  { original := ⟨66532, by norm_num⟩, p := 837583, hp := Block66304.hp837583, r := 46157, t := 770584, hrt := by decide, hc1 := Block66304.hc1837583, hpExp := Block66304.hpExp837583, ht := by decide },
  { original := ⟨66533, by norm_num⟩, p := 837583, hp := Block66304.hp837583, r := 445511, t := 802252, hrt := by decide, hc1 := Block66304.hc1837583, hpExp := Block66304.hpExp837583, ht := by decide },
  { original := ⟨66534, by norm_num⟩, p := 837583, hp := Block66304.hp837583, r := 527763, t := 102330, hrt := by decide, hc1 := Block66304.hc1837583, hpExp := Block66304.hpExp837583, ht := by decide },
  { original := ⟨66535, by norm_num⟩, p := 837601, hp := Block66304.hp837601, r := 808834, t := 125988, hrt := by decide, hc1 := Block66304.hc1837601, hpExp := Block66304.hpExp837601, ht := by decide },
  { original := ⟨66536, by norm_num⟩, p := 837611, hp := Block66304.hp837611, r := 124171, t := 57179, hrt := by decide, hc1 := Block66304.hc1837611, hpExp := Block66304.hpExp837611, ht := by decide },
  { original := ⟨66537, by norm_num⟩, p := 837619, hp := Block66304.hp837619, r := 732938, t := 173072, hrt := by decide, hc1 := Block66304.hc1837619, hpExp := Block66304.hpExp837619, ht := by decide },
  { original := ⟨66538, by norm_num⟩, p := 837659, hp := Block66304.hp837659, r := 296554, t := 49646, hrt := by decide, hc1 := Block66304.hc1837659, hpExp := Block66304.hpExp837659, ht := by decide },
  { original := ⟨66539, by norm_num⟩, p := 837659, hp := Block66304.hp837659, r := 620578, t := 229567, hrt := by decide, hc1 := Block66304.hc1837659, hpExp := Block66304.hpExp837659, ht := by decide },
  { original := ⟨66540, by norm_num⟩, p := 837659, hp := Block66304.hp837659, r := 730682, t := 558446, hrt := by decide, hc1 := Block66304.hc1837659, hpExp := Block66304.hpExp837659, ht := by decide },
  { original := ⟨66541, by norm_num⟩, p := 837667, hp := Block66304.hp837667, r := 652338, t := 510416, hrt := by decide, hc1 := Block66304.hc1837667, hpExp := Block66304.hpExp837667, ht := by decide },
  { original := ⟨66542, by norm_num⟩, p := 837673, hp := Block66304.hp837673, r := 454089, t := 5795, hrt := by decide, hc1 := Block66304.hc1837673, hpExp := Block66304.hpExp837673, ht := by decide },
  { original := ⟨66543, by norm_num⟩, p := 837677, hp := Block66304.hp837677, r := 304322, t := 543859, hrt := by decide, hc1 := Block66304.hc1837677, hpExp := Block66304.hpExp837677, ht := by decide },
  { original := ⟨66544, by norm_num⟩, p := 837677, hp := Block66304.hp837677, r := 395320, t := 477259, hrt := by decide, hc1 := Block66304.hc1837677, hpExp := Block66304.hpExp837677, ht := by decide },
  { original := ⟨66545, by norm_num⟩, p := 837677, hp := Block66304.hp837677, r := 545910, t := 654236, hrt := by decide, hc1 := Block66304.hc1837677, hpExp := Block66304.hpExp837677, ht := by decide },
  { original := ⟨66546, by norm_num⟩, p := 837679, hp := Block66304.hp837679, r := 576527, t := 773261, hrt := by decide, hc1 := Block66304.hc1837679, hpExp := Block66304.hpExp837679, ht := by decide },
  { original := ⟨66547, by norm_num⟩, p := 837731, hp := Block66304.hp837731, r := 224281, t := 239785, hrt := by decide, hc1 := Block66304.hc1837731, hpExp := Block66304.hpExp837731, ht := by decide },
  { original := ⟨66548, by norm_num⟩, p := 837737, hp := Block66304.hp837737, r := 581773, t := 819851, hrt := by decide, hc1 := Block66304.hc1837737, hpExp := Block66304.hpExp837737, ht := by decide },
  { original := ⟨66549, by norm_num⟩, p := 837773, hp := Block66304.hp837773, r := 577785, t := 73048, hrt := by decide, hc1 := Block66304.hc1837773, hpExp := Block66304.hpExp837773, ht := by decide },
  { original := ⟨66550, by norm_num⟩, p := 837797, hp := Block66304.hp837797, r := 506751, t := 252972, hrt := by decide, hc1 := Block66304.hc1837797, hpExp := Block66304.hpExp837797, ht := by decide },
  { original := ⟨66551, by norm_num⟩, p := 837797, hp := Block66304.hp837797, r := 552092, t := 360571, hrt := by decide, hc1 := Block66304.hc1837797, hpExp := Block66304.hpExp837797, ht := by decide },
  { original := ⟨66552, by norm_num⟩, p := 837797, hp := Block66304.hp837797, r := 809823, t := 224254, hrt := by decide, hc1 := Block66304.hc1837797, hpExp := Block66304.hpExp837797, ht := by decide },
  { original := ⟨66553, by norm_num⟩, p := 837817, hp := Block66304.hp837817, r := 418032, t := 172060, hrt := by decide, hc1 := Block66304.hc1837817, hpExp := Block66304.hpExp837817, ht := by decide },
  { original := ⟨66554, by norm_num⟩, p := 837833, hp := Block66304.hp837833, r := 333736, t := 687415, hrt := by decide, hc1 := Block66304.hc1837833, hpExp := Block66304.hpExp837833, ht := by decide },
  { original := ⟨66555, by norm_num⟩, p := 837833, hp := Block66304.hp837833, r := 420645, t := 87653, hrt := by decide, hc1 := Block66304.hc1837833, hpExp := Block66304.hpExp837833, ht := by decide },
  { original := ⟨66556, by norm_num⟩, p := 837833, hp := Block66304.hp837833, r := 804203, t := 62765, hrt := by decide, hc1 := Block66304.hc1837833, hpExp := Block66304.hpExp837833, ht := by decide },
  { original := ⟨66557, by norm_num⟩, p := 837847, hp := Block66304.hp837847, r := 467255, t := 81355, hrt := by decide, hc1 := Block66304.hc1837847, hpExp := Block66304.hpExp837847, ht := by decide },
  { original := ⟨66558, by norm_num⟩, p := 837853, hp := Block66304.hp837853, r := 596774, t := 243493, hrt := by decide, hc1 := Block66304.hc1837853, hpExp := Block66304.hpExp837853, ht := by decide },
  { original := ⟨66559, by norm_num⟩, p := 837923, hp := Block66304.hp837923, r := 429413, t := 342523, hrt := by decide, hc1 := Block66304.hc1837923, hpExp := Block66304.hpExp837923, ht := by decide },
  { original := ⟨66560, by norm_num⟩, p := 837929, hp := Block66304.hp837929, r := 447189, t := 498430, hrt := by decide, hc1 := Block66304.hc1837929, hpExp := Block66304.hpExp837929, ht := by decide },
  { original := ⟨66561, by norm_num⟩, p := 837931, hp := Block66304.hp837931, r := 394316, t := 392555, hrt := by decide, hc1 := Block66304.hc1837931, hpExp := Block66304.hpExp837931, ht := by decide },
  { original := ⟨66562, by norm_num⟩, p := 837937, hp := Block66304.hp837937, r := 525511, t := 446313, hrt := by decide, hc1 := Block66304.hc1837937, hpExp := Block66304.hpExp837937, ht := by decide },
  { original := ⟨66563, by norm_num⟩, p := 837979, hp := Block66304.hp837979, r := 788315, t := 322647, hrt := by decide, hc1 := Block66304.hc1837979, hpExp := Block66304.hpExp837979, ht := by decide },
  { original := ⟨66564, by norm_num⟩, p := 838003, hp := Block66304.hp838003, r := 23367, t := 91028, hrt := by decide, hc1 := Block66304.hc1838003, hpExp := Block66304.hpExp838003, ht := by decide },
  { original := ⟨66565, by norm_num⟩, p := 838037, hp := Block66304.hp838037, r := 392813, t := 357577, hrt := by decide, hc1 := Block66304.hc1838037, hpExp := Block66304.hpExp838037, ht := by decide },
  { original := ⟨66566, by norm_num⟩, p := 838037, hp := Block66304.hp838037, r := 631634, t := 140299, hrt := by decide, hc1 := Block66304.hc1838037, hpExp := Block66304.hpExp838037, ht := by decide },
  { original := ⟨66567, by norm_num⟩, p := 838037, hp := Block66304.hp838037, r := 797083, t := 340161, hrt := by decide, hc1 := Block66304.hc1838037, hpExp := Block66304.hpExp838037, ht := by decide },
  { original := ⟨66568, by norm_num⟩, p := 838039, hp := Block66304.hp838039, r := 64956, t := 301974, hrt := by decide, hc1 := Block66304.hc1838039, hpExp := Block66304.hpExp838039, ht := by decide },
  { original := ⟨66569, by norm_num⟩, p := 838043, hp := Block66304.hp838043, r := 515338, t := 422540, hrt := by decide, hc1 := Block66304.hc1838043, hpExp := Block66304.hpExp838043, ht := by decide },
  { original := ⟨66570, by norm_num⟩, p := 838063, hp := Block66304.hp838063, r := 9868, t := 657960, hrt := by decide, hc1 := Block66304.hc1838063, hpExp := Block66304.hpExp838063, ht := by decide },
  { original := ⟨66571, by norm_num⟩, p := 838069, hp := Block66304.hp838069, r := 788944, t := 452042, hrt := by decide, hc1 := Block66304.hc1838069, hpExp := Block66304.hpExp838069, ht := by decide },
  { original := ⟨66572, by norm_num⟩, p := 838093, hp := Block66304.hp838093, r := 419746, t := 35947, hrt := by decide, hc1 := Block66304.hc1838093, hpExp := Block66304.hpExp838093, ht := by decide },
  { original := ⟨66573, by norm_num⟩, p := 838099, hp := Block66304.hp838099, r := 404203, t := 56707, hrt := by decide, hc1 := Block66304.hc1838099, hpExp := Block66304.hpExp838099, ht := by decide },
  { original := ⟨66574, by norm_num⟩, p := 838099, hp := Block66304.hp838099, r := 474281, t := 69177, hrt := by decide, hc1 := Block66304.hc1838099, hpExp := Block66304.hpExp838099, ht := by decide },
  { original := ⟨66575, by norm_num⟩, p := 838099, hp := Block66304.hp838099, r := 560436, t := 712215, hrt := by decide, hc1 := Block66304.hc1838099, hpExp := Block66304.hpExp838099, ht := by decide },
  { original := ⟨66576, by norm_num⟩, p := 838133, hp := Block66304.hp838133, r := 83609, t := 775609, hrt := by decide, hc1 := Block66304.hc1838133, hpExp := Block66304.hpExp838133, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime66304 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert66304 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert66304_original : CertSeq 66304 cert66304 := by intro i; fin_cases i <;> rfl

theorem cert66304_rawRoot (i : Fin 256) : rawEval (cert66304 i).p (cert66304 i).r = 0 := by
  exact cert_rawRoot (cert66304 i)

@[simp] theorem prime66304_absNorm (i : Fin 256) :
    (prime66304 i).asIdeal.absNorm = (cert66304 i).p := by
  simp [prime66304]

@[simp] theorem prime66304_inertiaDeg (i : Fin 256) :
    (prime66304 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime66304]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert66304_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert66304_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime66304_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime66304_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
