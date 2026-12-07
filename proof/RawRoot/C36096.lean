import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block36096
theorem hp429853 : Nat.Prime 429853 := by norm_num
theorem hc1429853 : (K28Cubic.c1 : ZMod 429853) ≠ 0 := by decide
theorem hpExp429853 : ¬ 429853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 429853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp429889 : Nat.Prime 429889 := by norm_num
theorem hc1429889 : (K28Cubic.c1 : ZMod 429889) ≠ 0 := by decide
theorem hpExp429889 : ¬ 429889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 429889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp429899 : Nat.Prime 429899 := by norm_num
theorem hc1429899 : (K28Cubic.c1 : ZMod 429899) ≠ 0 := by decide
theorem hpExp429899 : ¬ 429899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 429899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp429901 : Nat.Prime 429901 := by norm_num
theorem hc1429901 : (K28Cubic.c1 : ZMod 429901) ≠ 0 := by decide
theorem hpExp429901 : ¬ 429901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 429901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp429911 : Nat.Prime 429911 := by norm_num
theorem hc1429911 : (K28Cubic.c1 : ZMod 429911) ≠ 0 := by decide
theorem hpExp429911 : ¬ 429911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 429911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp429917 : Nat.Prime 429917 := by norm_num
theorem hc1429917 : (K28Cubic.c1 : ZMod 429917) ≠ 0 := by decide
theorem hpExp429917 : ¬ 429917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 429917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp429929 : Nat.Prime 429929 := by norm_num
theorem hc1429929 : (K28Cubic.c1 : ZMod 429929) ≠ 0 := by decide
theorem hpExp429929 : ¬ 429929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 429929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp429931 : Nat.Prime 429931 := by norm_num
theorem hc1429931 : (K28Cubic.c1 : ZMod 429931) ≠ 0 := by decide
theorem hpExp429931 : ¬ 429931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 429931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp429937 : Nat.Prime 429937 := by norm_num
theorem hc1429937 : (K28Cubic.c1 : ZMod 429937) ≠ 0 := by decide
theorem hpExp429937 : ¬ 429937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 429937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp429943 : Nat.Prime 429943 := by norm_num
theorem hc1429943 : (K28Cubic.c1 : ZMod 429943) ≠ 0 := by decide
theorem hpExp429943 : ¬ 429943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 429943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp429953 : Nat.Prime 429953 := by norm_num
theorem hc1429953 : (K28Cubic.c1 : ZMod 429953) ≠ 0 := by decide
theorem hpExp429953 : ¬ 429953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 429953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp429971 : Nat.Prime 429971 := by norm_num
theorem hc1429971 : (K28Cubic.c1 : ZMod 429971) ≠ 0 := by decide
theorem hpExp429971 : ¬ 429971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 429971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp430007 : Nat.Prime 430007 := by norm_num
theorem hc1430007 : (K28Cubic.c1 : ZMod 430007) ≠ 0 := by decide
theorem hpExp430007 : ¬ 430007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 430007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp430061 : Nat.Prime 430061 := by norm_num
theorem hc1430061 : (K28Cubic.c1 : ZMod 430061) ≠ 0 := by decide
theorem hpExp430061 : ¬ 430061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 430061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp430091 : Nat.Prime 430091 := by norm_num
theorem hc1430091 : (K28Cubic.c1 : ZMod 430091) ≠ 0 := by decide
theorem hpExp430091 : ¬ 430091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 430091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp430139 : Nat.Prime 430139 := by norm_num
theorem hc1430139 : (K28Cubic.c1 : ZMod 430139) ≠ 0 := by decide
theorem hpExp430139 : ¬ 430139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 430139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp430259 : Nat.Prime 430259 := by norm_num
theorem hc1430259 : (K28Cubic.c1 : ZMod 430259) ≠ 0 := by decide
theorem hpExp430259 : ¬ 430259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 430259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp430267 : Nat.Prime 430267 := by norm_num
theorem hc1430267 : (K28Cubic.c1 : ZMod 430267) ≠ 0 := by decide
theorem hpExp430267 : ¬ 430267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 430267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp430277 : Nat.Prime 430277 := by norm_num
theorem hc1430277 : (K28Cubic.c1 : ZMod 430277) ≠ 0 := by decide
theorem hpExp430277 : ¬ 430277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 430277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp430279 : Nat.Prime 430279 := by norm_num
theorem hc1430279 : (K28Cubic.c1 : ZMod 430279) ≠ 0 := by decide
theorem hpExp430279 : ¬ 430279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 430279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp430289 : Nat.Prime 430289 := by norm_num
theorem hc1430289 : (K28Cubic.c1 : ZMod 430289) ≠ 0 := by decide
theorem hpExp430289 : ¬ 430289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 430289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp430303 : Nat.Prime 430303 := by norm_num
theorem hc1430303 : (K28Cubic.c1 : ZMod 430303) ≠ 0 := by decide
theorem hpExp430303 : ¬ 430303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 430303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp430319 : Nat.Prime 430319 := by norm_num
theorem hc1430319 : (K28Cubic.c1 : ZMod 430319) ≠ 0 := by decide
theorem hpExp430319 : ¬ 430319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 430319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp430333 : Nat.Prime 430333 := by norm_num
theorem hc1430333 : (K28Cubic.c1 : ZMod 430333) ≠ 0 := by decide
theorem hpExp430333 : ¬ 430333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 430333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp430357 : Nat.Prime 430357 := by norm_num
theorem hc1430357 : (K28Cubic.c1 : ZMod 430357) ≠ 0 := by decide
theorem hpExp430357 : ¬ 430357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 430357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp430411 : Nat.Prime 430411 := by norm_num
theorem hc1430411 : (K28Cubic.c1 : ZMod 430411) ≠ 0 := by decide
theorem hpExp430411 : ¬ 430411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 430411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp430427 : Nat.Prime 430427 := by norm_num
theorem hc1430427 : (K28Cubic.c1 : ZMod 430427) ≠ 0 := by decide
theorem hpExp430427 : ¬ 430427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 430427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp430433 : Nat.Prime 430433 := by norm_num
theorem hc1430433 : (K28Cubic.c1 : ZMod 430433) ≠ 0 := by decide
theorem hpExp430433 : ¬ 430433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 430433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp430453 : Nat.Prime 430453 := by norm_num
theorem hc1430453 : (K28Cubic.c1 : ZMod 430453) ≠ 0 := by decide
theorem hpExp430453 : ¬ 430453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 430453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp430499 : Nat.Prime 430499 := by norm_num
theorem hc1430499 : (K28Cubic.c1 : ZMod 430499) ≠ 0 := by decide
theorem hpExp430499 : ¬ 430499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 430499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp430511 : Nat.Prime 430511 := by norm_num
theorem hc1430511 : (K28Cubic.c1 : ZMod 430511) ≠ 0 := by decide
theorem hpExp430511 : ¬ 430511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 430511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp430517 : Nat.Prime 430517 := by norm_num
theorem hc1430517 : (K28Cubic.c1 : ZMod 430517) ≠ 0 := by decide
theorem hpExp430517 : ¬ 430517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 430517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp430571 : Nat.Prime 430571 := by norm_num
theorem hc1430571 : (K28Cubic.c1 : ZMod 430571) ≠ 0 := by decide
theorem hpExp430571 : ¬ 430571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 430571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp430579 : Nat.Prime 430579 := by norm_num
theorem hc1430579 : (K28Cubic.c1 : ZMod 430579) ≠ 0 := by decide
theorem hpExp430579 : ¬ 430579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 430579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp430589 : Nat.Prime 430589 := by norm_num
theorem hc1430589 : (K28Cubic.c1 : ZMod 430589) ≠ 0 := by decide
theorem hpExp430589 : ¬ 430589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 430589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp430601 : Nat.Prime 430601 := by norm_num
theorem hc1430601 : (K28Cubic.c1 : ZMod 430601) ≠ 0 := by decide
theorem hpExp430601 : ¬ 430601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 430601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp430649 : Nat.Prime 430649 := by norm_num
theorem hc1430649 : (K28Cubic.c1 : ZMod 430649) ≠ 0 := by decide
theorem hpExp430649 : ¬ 430649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 430649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp430663 : Nat.Prime 430663 := by norm_num
theorem hc1430663 : (K28Cubic.c1 : ZMod 430663) ≠ 0 := by decide
theorem hpExp430663 : ¬ 430663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 430663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp430691 : Nat.Prime 430691 := by norm_num
theorem hc1430691 : (K28Cubic.c1 : ZMod 430691) ≠ 0 := by decide
theorem hpExp430691 : ¬ 430691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 430691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp430697 : Nat.Prime 430697 := by norm_num
theorem hc1430697 : (K28Cubic.c1 : ZMod 430697) ≠ 0 := by decide
theorem hpExp430697 : ¬ 430697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 430697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp430699 : Nat.Prime 430699 := by norm_num
theorem hc1430699 : (K28Cubic.c1 : ZMod 430699) ≠ 0 := by decide
theorem hpExp430699 : ¬ 430699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 430699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp430723 : Nat.Prime 430723 := by norm_num
theorem hc1430723 : (K28Cubic.c1 : ZMod 430723) ≠ 0 := by decide
theorem hpExp430723 : ¬ 430723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 430723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp430739 : Nat.Prime 430739 := by norm_num
theorem hc1430739 : (K28Cubic.c1 : ZMod 430739) ≠ 0 := by decide
theorem hpExp430739 : ¬ 430739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 430739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp430741 : Nat.Prime 430741 := by norm_num
theorem hc1430741 : (K28Cubic.c1 : ZMod 430741) ≠ 0 := by decide
theorem hpExp430741 : ¬ 430741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 430741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp430747 : Nat.Prime 430747 := by norm_num
theorem hc1430747 : (K28Cubic.c1 : ZMod 430747) ≠ 0 := by decide
theorem hpExp430747 : ¬ 430747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 430747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp430751 : Nat.Prime 430751 := by norm_num
theorem hc1430751 : (K28Cubic.c1 : ZMod 430751) ≠ 0 := by decide
theorem hpExp430751 : ¬ 430751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 430751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp430753 : Nat.Prime 430753 := by norm_num
theorem hc1430753 : (K28Cubic.c1 : ZMod 430753) ≠ 0 := by decide
theorem hpExp430753 : ¬ 430753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 430753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp430769 : Nat.Prime 430769 := by norm_num
theorem hc1430769 : (K28Cubic.c1 : ZMod 430769) ≠ 0 := by decide
theorem hpExp430769 : ¬ 430769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 430769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp430783 : Nat.Prime 430783 := by norm_num
theorem hc1430783 : (K28Cubic.c1 : ZMod 430783) ≠ 0 := by decide
theorem hpExp430783 : ¬ 430783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 430783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp430789 : Nat.Prime 430789 := by norm_num
theorem hc1430789 : (K28Cubic.c1 : ZMod 430789) ≠ 0 := by decide
theorem hpExp430789 : ¬ 430789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 430789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp430811 : Nat.Prime 430811 := by norm_num
theorem hc1430811 : (K28Cubic.c1 : ZMod 430811) ≠ 0 := by decide
theorem hpExp430811 : ¬ 430811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 430811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp430819 : Nat.Prime 430819 := by norm_num
theorem hc1430819 : (K28Cubic.c1 : ZMod 430819) ≠ 0 := by decide
theorem hpExp430819 : ¬ 430819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 430819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp430823 : Nat.Prime 430823 := by norm_num
theorem hc1430823 : (K28Cubic.c1 : ZMod 430823) ≠ 0 := by decide
theorem hpExp430823 : ¬ 430823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 430823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp430847 : Nat.Prime 430847 := by norm_num
theorem hc1430847 : (K28Cubic.c1 : ZMod 430847) ≠ 0 := by decide
theorem hpExp430847 : ¬ 430847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 430847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp430861 : Nat.Prime 430861 := by norm_num
theorem hc1430861 : (K28Cubic.c1 : ZMod 430861) ≠ 0 := by decide
theorem hpExp430861 : ¬ 430861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 430861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp430873 : Nat.Prime 430873 := by norm_num
theorem hc1430873 : (K28Cubic.c1 : ZMod 430873) ≠ 0 := by decide
theorem hpExp430873 : ¬ 430873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 430873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp430883 : Nat.Prime 430883 := by norm_num
theorem hc1430883 : (K28Cubic.c1 : ZMod 430883) ≠ 0 := by decide
theorem hpExp430883 : ¬ 430883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 430883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp430891 : Nat.Prime 430891 := by norm_num
theorem hc1430891 : (K28Cubic.c1 : ZMod 430891) ≠ 0 := by decide
theorem hpExp430891 : ¬ 430891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 430891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp430897 : Nat.Prime 430897 := by norm_num
theorem hc1430897 : (K28Cubic.c1 : ZMod 430897) ≠ 0 := by decide
theorem hpExp430897 : ¬ 430897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 430897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp430907 : Nat.Prime 430907 := by norm_num
theorem hc1430907 : (K28Cubic.c1 : ZMod 430907) ≠ 0 := by decide
theorem hpExp430907 : ¬ 430907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 430907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp430921 : Nat.Prime 430921 := by norm_num
theorem hc1430921 : (K28Cubic.c1 : ZMod 430921) ≠ 0 := by decide
theorem hpExp430921 : ¬ 430921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 430921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp430949 : Nat.Prime 430949 := by norm_num
theorem hc1430949 : (K28Cubic.c1 : ZMod 430949) ≠ 0 := by decide
theorem hpExp430949 : ¬ 430949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 430949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp430979 : Nat.Prime 430979 := by norm_num
theorem hc1430979 : (K28Cubic.c1 : ZMod 430979) ≠ 0 := by decide
theorem hpExp430979 : ¬ 430979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 430979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp430981 : Nat.Prime 430981 := by norm_num
theorem hc1430981 : (K28Cubic.c1 : ZMod 430981) ≠ 0 := by decide
theorem hpExp430981 : ¬ 430981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 430981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp430999 : Nat.Prime 430999 := by norm_num
theorem hc1430999 : (K28Cubic.c1 : ZMod 430999) ≠ 0 := by decide
theorem hpExp430999 : ¬ 430999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 430999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp431029 : Nat.Prime 431029 := by norm_num
theorem hc1431029 : (K28Cubic.c1 : ZMod 431029) ≠ 0 := by decide
theorem hpExp431029 : ¬ 431029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 431029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp431063 : Nat.Prime 431063 := by norm_num
theorem hc1431063 : (K28Cubic.c1 : ZMod 431063) ≠ 0 := by decide
theorem hpExp431063 : ¬ 431063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 431063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp431107 : Nat.Prime 431107 := by norm_num
theorem hc1431107 : (K28Cubic.c1 : ZMod 431107) ≠ 0 := by decide
theorem hpExp431107 : ¬ 431107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 431107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp431141 : Nat.Prime 431141 := by norm_num
theorem hc1431141 : (K28Cubic.c1 : ZMod 431141) ≠ 0 := by decide
theorem hpExp431141 : ¬ 431141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 431141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp431191 : Nat.Prime 431191 := by norm_num
theorem hc1431191 : (K28Cubic.c1 : ZMod 431191) ≠ 0 := by decide
theorem hpExp431191 : ¬ 431191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 431191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp431203 : Nat.Prime 431203 := by norm_num
theorem hc1431203 : (K28Cubic.c1 : ZMod 431203) ≠ 0 := by decide
theorem hpExp431203 : ¬ 431203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 431203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp431213 : Nat.Prime 431213 := by norm_num
theorem hc1431213 : (K28Cubic.c1 : ZMod 431213) ≠ 0 := by decide
theorem hpExp431213 : ¬ 431213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 431213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp431219 : Nat.Prime 431219 := by norm_num
theorem hc1431219 : (K28Cubic.c1 : ZMod 431219) ≠ 0 := by decide
theorem hpExp431219 : ¬ 431219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 431219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp431237 : Nat.Prime 431237 := by norm_num
theorem hc1431237 : (K28Cubic.c1 : ZMod 431237) ≠ 0 := by decide
theorem hpExp431237 : ¬ 431237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 431237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp431269 : Nat.Prime 431269 := by norm_num
theorem hc1431269 : (K28Cubic.c1 : ZMod 431269) ≠ 0 := by decide
theorem hpExp431269 : ¬ 431269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 431269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp431297 : Nat.Prime 431297 := by norm_num
theorem hc1431297 : (K28Cubic.c1 : ZMod 431297) ≠ 0 := by decide
theorem hpExp431297 : ¬ 431297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 431297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp431329 : Nat.Prime 431329 := by norm_num
theorem hc1431329 : (K28Cubic.c1 : ZMod 431329) ≠ 0 := by decide
theorem hpExp431329 : ¬ 431329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 431329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp431339 : Nat.Prime 431339 := by norm_num
theorem hc1431339 : (K28Cubic.c1 : ZMod 431339) ≠ 0 := by decide
theorem hpExp431339 : ¬ 431339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 431339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp431369 : Nat.Prime 431369 := by norm_num
theorem hc1431369 : (K28Cubic.c1 : ZMod 431369) ≠ 0 := by decide
theorem hpExp431369 : ¬ 431369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 431369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp431377 : Nat.Prime 431377 := by norm_num
theorem hc1431377 : (K28Cubic.c1 : ZMod 431377) ≠ 0 := by decide
theorem hpExp431377 : ¬ 431377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 431377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp431423 : Nat.Prime 431423 := by norm_num
theorem hc1431423 : (K28Cubic.c1 : ZMod 431423) ≠ 0 := by decide
theorem hpExp431423 : ¬ 431423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 431423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp431429 : Nat.Prime 431429 := by norm_num
theorem hc1431429 : (K28Cubic.c1 : ZMod 431429) ≠ 0 := by decide
theorem hpExp431429 : ¬ 431429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 431429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp431441 : Nat.Prime 431441 := by norm_num
theorem hc1431441 : (K28Cubic.c1 : ZMod 431441) ≠ 0 := by decide
theorem hpExp431441 : ¬ 431441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 431441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp431447 : Nat.Prime 431447 := by norm_num
theorem hc1431447 : (K28Cubic.c1 : ZMod 431447) ≠ 0 := by decide
theorem hpExp431447 : ¬ 431447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 431447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp431449 : Nat.Prime 431449 := by norm_num
theorem hc1431449 : (K28Cubic.c1 : ZMod 431449) ≠ 0 := by decide
theorem hpExp431449 : ¬ 431449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 431449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp431521 : Nat.Prime 431521 := by norm_num
theorem hc1431521 : (K28Cubic.c1 : ZMod 431521) ≠ 0 := by decide
theorem hpExp431521 : ¬ 431521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 431521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp431533 : Nat.Prime 431533 := by norm_num
theorem hc1431533 : (K28Cubic.c1 : ZMod 431533) ≠ 0 := by decide
theorem hpExp431533 : ¬ 431533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 431533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp431567 : Nat.Prime 431567 := by norm_num
theorem hc1431567 : (K28Cubic.c1 : ZMod 431567) ≠ 0 := by decide
theorem hpExp431567 : ¬ 431567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 431567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp431581 : Nat.Prime 431581 := by norm_num
theorem hc1431581 : (K28Cubic.c1 : ZMod 431581) ≠ 0 := by decide
theorem hpExp431581 : ¬ 431581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 431581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp431597 : Nat.Prime 431597 := by norm_num
theorem hc1431597 : (K28Cubic.c1 : ZMod 431597) ≠ 0 := by decide
theorem hpExp431597 : ¬ 431597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 431597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp431603 : Nat.Prime 431603 := by norm_num
theorem hc1431603 : (K28Cubic.c1 : ZMod 431603) ≠ 0 := by decide
theorem hpExp431603 : ¬ 431603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 431603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp431617 : Nat.Prime 431617 := by norm_num
theorem hc1431617 : (K28Cubic.c1 : ZMod 431617) ≠ 0 := by decide
theorem hpExp431617 : ¬ 431617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 431617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp431621 : Nat.Prime 431621 := by norm_num
theorem hc1431621 : (K28Cubic.c1 : ZMod 431621) ≠ 0 := by decide
theorem hpExp431621 : ¬ 431621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 431621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp431659 : Nat.Prime 431659 := by norm_num
theorem hc1431659 : (K28Cubic.c1 : ZMod 431659) ≠ 0 := by decide
theorem hpExp431659 : ¬ 431659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 431659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp431671 : Nat.Prime 431671 := by norm_num
theorem hc1431671 : (K28Cubic.c1 : ZMod 431671) ≠ 0 := by decide
theorem hpExp431671 : ¬ 431671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 431671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp431707 : Nat.Prime 431707 := by norm_num
theorem hc1431707 : (K28Cubic.c1 : ZMod 431707) ≠ 0 := by decide
theorem hpExp431707 : ¬ 431707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 431707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp431729 : Nat.Prime 431729 := by norm_num
theorem hc1431729 : (K28Cubic.c1 : ZMod 431729) ≠ 0 := by decide
theorem hpExp431729 : ¬ 431729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 431729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp431759 : Nat.Prime 431759 := by norm_num
theorem hc1431759 : (K28Cubic.c1 : ZMod 431759) ≠ 0 := by decide
theorem hpExp431759 : ¬ 431759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 431759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp431777 : Nat.Prime 431777 := by norm_num
theorem hc1431777 : (K28Cubic.c1 : ZMod 431777) ≠ 0 := by decide
theorem hpExp431777 : ¬ 431777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 431777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp431797 : Nat.Prime 431797 := by norm_num
theorem hc1431797 : (K28Cubic.c1 : ZMod 431797) ≠ 0 := by decide
theorem hpExp431797 : ¬ 431797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 431797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp431803 : Nat.Prime 431803 := by norm_num
theorem hc1431803 : (K28Cubic.c1 : ZMod 431803) ≠ 0 := by decide
theorem hpExp431803 : ¬ 431803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 431803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp431807 : Nat.Prime 431807 := by norm_num
theorem hc1431807 : (K28Cubic.c1 : ZMod 431807) ≠ 0 := by decide
theorem hpExp431807 : ¬ 431807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 431807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp431833 : Nat.Prime 431833 := by norm_num
theorem hc1431833 : (K28Cubic.c1 : ZMod 431833) ≠ 0 := by decide
theorem hpExp431833 : ¬ 431833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 431833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp431857 : Nat.Prime 431857 := by norm_num
theorem hc1431857 : (K28Cubic.c1 : ZMod 431857) ≠ 0 := by decide
theorem hpExp431857 : ¬ 431857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 431857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp431867 : Nat.Prime 431867 := by norm_num
theorem hc1431867 : (K28Cubic.c1 : ZMod 431867) ≠ 0 := by decide
theorem hpExp431867 : ¬ 431867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 431867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp431869 : Nat.Prime 431869 := by norm_num
theorem hc1431869 : (K28Cubic.c1 : ZMod 431869) ≠ 0 := by decide
theorem hpExp431869 : ¬ 431869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 431869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp431881 : Nat.Prime 431881 := by norm_num
theorem hc1431881 : (K28Cubic.c1 : ZMod 431881) ≠ 0 := by decide
theorem hpExp431881 : ¬ 431881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 431881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp431887 : Nat.Prime 431887 := by norm_num
theorem hc1431887 : (K28Cubic.c1 : ZMod 431887) ≠ 0 := by decide
theorem hpExp431887 : ¬ 431887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 431887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp431891 : Nat.Prime 431891 := by norm_num
theorem hc1431891 : (K28Cubic.c1 : ZMod 431891) ≠ 0 := by decide
theorem hpExp431891 : ¬ 431891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 431891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp431911 : Nat.Prime 431911 := by norm_num
theorem hc1431911 : (K28Cubic.c1 : ZMod 431911) ≠ 0 := by decide
theorem hpExp431911 : ¬ 431911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 431911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp431929 : Nat.Prime 431929 := by norm_num
theorem hc1431929 : (K28Cubic.c1 : ZMod 431929) ≠ 0 := by decide
theorem hpExp431929 : ¬ 431929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 431929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp431933 : Nat.Prime 431933 := by norm_num
theorem hc1431933 : (K28Cubic.c1 : ZMod 431933) ≠ 0 := by decide
theorem hpExp431933 : ¬ 431933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 431933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp431993 : Nat.Prime 431993 := by norm_num
theorem hc1431993 : (K28Cubic.c1 : ZMod 431993) ≠ 0 := by decide
theorem hpExp431993 : ¬ 431993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 431993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp432007 : Nat.Prime 432007 := by norm_num
theorem hc1432007 : (K28Cubic.c1 : ZMod 432007) ≠ 0 := by decide
theorem hpExp432007 : ¬ 432007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 432007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp432023 : Nat.Prime 432023 := by norm_num
theorem hc1432023 : (K28Cubic.c1 : ZMod 432023) ≠ 0 := by decide
theorem hpExp432023 : ¬ 432023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 432023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp432037 : Nat.Prime 432037 := by norm_num
theorem hc1432037 : (K28Cubic.c1 : ZMod 432037) ≠ 0 := by decide
theorem hpExp432037 : ¬ 432037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 432037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp432059 : Nat.Prime 432059 := by norm_num
theorem hc1432059 : (K28Cubic.c1 : ZMod 432059) ≠ 0 := by decide
theorem hpExp432059 : ¬ 432059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 432059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp432067 : Nat.Prime 432067 := by norm_num
theorem hc1432067 : (K28Cubic.c1 : ZMod 432067) ≠ 0 := by decide
theorem hpExp432067 : ¬ 432067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 432067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp432073 : Nat.Prime 432073 := by norm_num
theorem hc1432073 : (K28Cubic.c1 : ZMod 432073) ≠ 0 := by decide
theorem hpExp432073 : ¬ 432073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 432073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp432097 : Nat.Prime 432097 := by norm_num
theorem hc1432097 : (K28Cubic.c1 : ZMod 432097) ≠ 0 := by decide
theorem hpExp432097 : ¬ 432097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 432097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp432121 : Nat.Prime 432121 := by norm_num
theorem hc1432121 : (K28Cubic.c1 : ZMod 432121) ≠ 0 := by decide
theorem hpExp432121 : ¬ 432121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 432121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp432137 : Nat.Prime 432137 := by norm_num
theorem hc1432137 : (K28Cubic.c1 : ZMod 432137) ≠ 0 := by decide
theorem hpExp432137 : ¬ 432137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 432137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp432139 : Nat.Prime 432139 := by norm_num
theorem hc1432139 : (K28Cubic.c1 : ZMod 432139) ≠ 0 := by decide
theorem hpExp432139 : ¬ 432139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 432139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp432143 : Nat.Prime 432143 := by norm_num
theorem hc1432143 : (K28Cubic.c1 : ZMod 432143) ≠ 0 := by decide
theorem hpExp432143 : ¬ 432143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 432143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp432161 : Nat.Prime 432161 := by norm_num
theorem hc1432161 : (K28Cubic.c1 : ZMod 432161) ≠ 0 := by decide
theorem hpExp432161 : ¬ 432161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 432161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp432199 : Nat.Prime 432199 := by norm_num
theorem hc1432199 : (K28Cubic.c1 : ZMod 432199) ≠ 0 := by decide
theorem hpExp432199 : ¬ 432199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 432199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp432203 : Nat.Prime 432203 := by norm_num
theorem hc1432203 : (K28Cubic.c1 : ZMod 432203) ≠ 0 := by decide
theorem hpExp432203 : ¬ 432203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 432203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp432227 : Nat.Prime 432227 := by norm_num
theorem hc1432227 : (K28Cubic.c1 : ZMod 432227) ≠ 0 := by decide
theorem hpExp432227 : ¬ 432227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 432227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp432241 : Nat.Prime 432241 := by norm_num
theorem hc1432241 : (K28Cubic.c1 : ZMod 432241) ≠ 0 := by decide
theorem hpExp432241 : ¬ 432241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 432241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp432251 : Nat.Prime 432251 := by norm_num
theorem hc1432251 : (K28Cubic.c1 : ZMod 432251) ≠ 0 := by decide
theorem hpExp432251 : ¬ 432251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 432251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp432287 : Nat.Prime 432287 := by norm_num
theorem hc1432287 : (K28Cubic.c1 : ZMod 432287) ≠ 0 := by decide
theorem hpExp432287 : ¬ 432287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 432287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp432301 : Nat.Prime 432301 := by norm_num
theorem hc1432301 : (K28Cubic.c1 : ZMod 432301) ≠ 0 := by decide
theorem hpExp432301 : ¬ 432301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 432301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp432317 : Nat.Prime 432317 := by norm_num
theorem hc1432317 : (K28Cubic.c1 : ZMod 432317) ≠ 0 := by decide
theorem hpExp432317 : ¬ 432317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 432317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp432323 : Nat.Prime 432323 := by norm_num
theorem hc1432323 : (K28Cubic.c1 : ZMod 432323) ≠ 0 := by decide
theorem hpExp432323 : ¬ 432323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 432323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp432337 : Nat.Prime 432337 := by norm_num
theorem hc1432337 : (K28Cubic.c1 : ZMod 432337) ≠ 0 := by decide
theorem hpExp432337 : ¬ 432337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 432337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp432349 : Nat.Prime 432349 := by norm_num
theorem hc1432349 : (K28Cubic.c1 : ZMod 432349) ≠ 0 := by decide
theorem hpExp432349 : ¬ 432349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 432349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp432359 : Nat.Prime 432359 := by norm_num
theorem hc1432359 : (K28Cubic.c1 : ZMod 432359) ≠ 0 := by decide
theorem hpExp432359 : ¬ 432359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 432359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp432373 : Nat.Prime 432373 := by norm_num
theorem hc1432373 : (K28Cubic.c1 : ZMod 432373) ≠ 0 := by decide
theorem hpExp432373 : ¬ 432373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 432373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp432389 : Nat.Prime 432389 := by norm_num
theorem hc1432389 : (K28Cubic.c1 : ZMod 432389) ≠ 0 := by decide
theorem hpExp432389 : ¬ 432389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 432389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp432401 : Nat.Prime 432401 := by norm_num
theorem hc1432401 : (K28Cubic.c1 : ZMod 432401) ≠ 0 := by decide
theorem hpExp432401 : ¬ 432401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 432401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp432413 : Nat.Prime 432413 := by norm_num
theorem hc1432413 : (K28Cubic.c1 : ZMod 432413) ≠ 0 := by decide
theorem hpExp432413 : ¬ 432413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 432413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp432433 : Nat.Prime 432433 := by norm_num
theorem hc1432433 : (K28Cubic.c1 : ZMod 432433) ≠ 0 := by decide
theorem hpExp432433 : ¬ 432433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 432433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp432437 : Nat.Prime 432437 := by norm_num
theorem hc1432437 : (K28Cubic.c1 : ZMod 432437) ≠ 0 := by decide
theorem hpExp432437 : ¬ 432437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 432437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp432479 : Nat.Prime 432479 := by norm_num
theorem hc1432479 : (K28Cubic.c1 : ZMod 432479) ≠ 0 := by decide
theorem hpExp432479 : ¬ 432479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 432479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp432499 : Nat.Prime 432499 := by norm_num
theorem hc1432499 : (K28Cubic.c1 : ZMod 432499) ≠ 0 := by decide
theorem hpExp432499 : ¬ 432499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 432499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp432503 : Nat.Prime 432503 := by norm_num
theorem hc1432503 : (K28Cubic.c1 : ZMod 432503) ≠ 0 := by decide
theorem hpExp432503 : ¬ 432503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 432503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp432511 : Nat.Prime 432511 := by norm_num
theorem hc1432511 : (K28Cubic.c1 : ZMod 432511) ≠ 0 := by decide
theorem hpExp432511 : ¬ 432511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 432511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp432527 : Nat.Prime 432527 := by norm_num
theorem hc1432527 : (K28Cubic.c1 : ZMod 432527) ≠ 0 := by decide
theorem hpExp432527 : ¬ 432527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 432527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp432539 : Nat.Prime 432539 := by norm_num
theorem hc1432539 : (K28Cubic.c1 : ZMod 432539) ≠ 0 := by decide
theorem hpExp432539 : ¬ 432539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 432539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp432557 : Nat.Prime 432557 := by norm_num
theorem hc1432557 : (K28Cubic.c1 : ZMod 432557) ≠ 0 := by decide
theorem hpExp432557 : ¬ 432557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 432557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp432559 : Nat.Prime 432559 := by norm_num
theorem hc1432559 : (K28Cubic.c1 : ZMod 432559) ≠ 0 := by decide
theorem hpExp432559 : ¬ 432559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 432559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp432569 : Nat.Prime 432569 := by norm_num
theorem hc1432569 : (K28Cubic.c1 : ZMod 432569) ≠ 0 := by decide
theorem hpExp432569 : ¬ 432569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 432569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp432577 : Nat.Prime 432577 := by norm_num
theorem hc1432577 : (K28Cubic.c1 : ZMod 432577) ≠ 0 := by decide
theorem hpExp432577 : ¬ 432577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 432577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp432587 : Nat.Prime 432587 := by norm_num
theorem hc1432587 : (K28Cubic.c1 : ZMod 432587) ≠ 0 := by decide
theorem hpExp432587 : ¬ 432587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 432587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp432589 : Nat.Prime 432589 := by norm_num
theorem hc1432589 : (K28Cubic.c1 : ZMod 432589) ≠ 0 := by decide
theorem hpExp432589 : ¬ 432589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 432589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp432661 : Nat.Prime 432661 := by norm_num
theorem hc1432661 : (K28Cubic.c1 : ZMod 432661) ≠ 0 := by decide
theorem hpExp432661 : ¬ 432661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 432661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp432713 : Nat.Prime 432713 := by norm_num
theorem hc1432713 : (K28Cubic.c1 : ZMod 432713) ≠ 0 := by decide
theorem hpExp432713 : ¬ 432713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 432713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp432721 : Nat.Prime 432721 := by norm_num
theorem hc1432721 : (K28Cubic.c1 : ZMod 432721) ≠ 0 := by decide
theorem hpExp432721 : ¬ 432721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 432721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp432743 : Nat.Prime 432743 := by norm_num
theorem hc1432743 : (K28Cubic.c1 : ZMod 432743) ≠ 0 := by decide
theorem hpExp432743 : ¬ 432743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 432743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp432749 : Nat.Prime 432749 := by norm_num
theorem hc1432749 : (K28Cubic.c1 : ZMod 432749) ≠ 0 := by decide
theorem hpExp432749 : ¬ 432749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 432749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp432781 : Nat.Prime 432781 := by norm_num
theorem hc1432781 : (K28Cubic.c1 : ZMod 432781) ≠ 0 := by decide
theorem hpExp432781 : ¬ 432781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 432781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp432793 : Nat.Prime 432793 := by norm_num
theorem hc1432793 : (K28Cubic.c1 : ZMod 432793) ≠ 0 := by decide
theorem hpExp432793 : ¬ 432793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 432793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp432833 : Nat.Prime 432833 := by norm_num
theorem hc1432833 : (K28Cubic.c1 : ZMod 432833) ≠ 0 := by decide
theorem hpExp432833 : ¬ 432833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 432833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp432857 : Nat.Prime 432857 := by norm_num
theorem hc1432857 : (K28Cubic.c1 : ZMod 432857) ≠ 0 := by decide
theorem hpExp432857 : ¬ 432857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 432857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp432893 : Nat.Prime 432893 := by norm_num
theorem hc1432893 : (K28Cubic.c1 : ZMod 432893) ≠ 0 := by decide
theorem hpExp432893 : ¬ 432893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 432893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp432983 : Nat.Prime 432983 := by norm_num
theorem hc1432983 : (K28Cubic.c1 : ZMod 432983) ≠ 0 := by decide
theorem hpExp432983 : ¬ 432983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 432983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp432989 : Nat.Prime 432989 := by norm_num
theorem hc1432989 : (K28Cubic.c1 : ZMod 432989) ≠ 0 := by decide
theorem hpExp432989 : ¬ 432989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 432989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp433051 : Nat.Prime 433051 := by norm_num
theorem hc1433051 : (K28Cubic.c1 : ZMod 433051) ≠ 0 := by decide
theorem hpExp433051 : ¬ 433051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 433051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp433061 : Nat.Prime 433061 := by norm_num
theorem hc1433061 : (K28Cubic.c1 : ZMod 433061) ≠ 0 := by decide
theorem hpExp433061 : ¬ 433061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 433061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp433073 : Nat.Prime 433073 := by norm_num
theorem hc1433073 : (K28Cubic.c1 : ZMod 433073) ≠ 0 := by decide
theorem hpExp433073 : ¬ 433073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 433073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp433079 : Nat.Prime 433079 := by norm_num
theorem hc1433079 : (K28Cubic.c1 : ZMod 433079) ≠ 0 := by decide
theorem hpExp433079 : ¬ 433079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 433079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp433117 : Nat.Prime 433117 := by norm_num
theorem hc1433117 : (K28Cubic.c1 : ZMod 433117) ≠ 0 := by decide
theorem hpExp433117 : ¬ 433117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 433117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp433123 : Nat.Prime 433123 := by norm_num
theorem hc1433123 : (K28Cubic.c1 : ZMod 433123) ≠ 0 := by decide
theorem hpExp433123 : ¬ 433123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 433123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp433141 : Nat.Prime 433141 := by norm_num
theorem hc1433141 : (K28Cubic.c1 : ZMod 433141) ≠ 0 := by decide
theorem hpExp433141 : ¬ 433141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 433141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp433207 : Nat.Prime 433207 := by norm_num
theorem hc1433207 : (K28Cubic.c1 : ZMod 433207) ≠ 0 := by decide
theorem hpExp433207 : ¬ 433207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 433207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp433229 : Nat.Prime 433229 := by norm_num
theorem hc1433229 : (K28Cubic.c1 : ZMod 433229) ≠ 0 := by decide
theorem hpExp433229 : ¬ 433229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 433229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp433241 : Nat.Prime 433241 := by norm_num
theorem hc1433241 : (K28Cubic.c1 : ZMod 433241) ≠ 0 := by decide
theorem hpExp433241 : ¬ 433241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 433241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp433261 : Nat.Prime 433261 := by norm_num
theorem hc1433261 : (K28Cubic.c1 : ZMod 433261) ≠ 0 := by decide
theorem hpExp433261 : ¬ 433261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 433261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp433267 : Nat.Prime 433267 := by norm_num
theorem hc1433267 : (K28Cubic.c1 : ZMod 433267) ≠ 0 := by decide
theorem hpExp433267 : ¬ 433267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 433267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp433271 : Nat.Prime 433271 := by norm_num
theorem hc1433271 : (K28Cubic.c1 : ZMod 433271) ≠ 0 := by decide
theorem hpExp433271 : ¬ 433271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 433271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp433291 : Nat.Prime 433291 := by norm_num
theorem hc1433291 : (K28Cubic.c1 : ZMod 433291) ≠ 0 := by decide
theorem hpExp433291 : ¬ 433291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 433291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp433319 : Nat.Prime 433319 := by norm_num
theorem hc1433319 : (K28Cubic.c1 : ZMod 433319) ≠ 0 := by decide
theorem hpExp433319 : ¬ 433319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 433319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block36096

/-- Raw-root certificates 36096 through 36351; original columns are stored explicitly. -/
def cert36096 : Fin 256 → RootCert := ![
  { original := ⟨36113, by norm_num⟩, p := 429853, hp := Block36096.hp429853, r := 171089, t := 268390, hrt := by decide, hc1 := Block36096.hc1429853, hpExp := Block36096.hpExp429853, ht := by decide },
  { original := ⟨36114, by norm_num⟩, p := 429853, hp := Block36096.hp429853, r := 189647, t := 288212, hrt := by decide, hc1 := Block36096.hc1429853, hpExp := Block36096.hpExp429853, ht := by decide },
  { original := ⟨36115, by norm_num⟩, p := 429853, hp := Block36096.hp429853, r := 344416, t := 303104, hrt := by decide, hc1 := Block36096.hc1429853, hpExp := Block36096.hpExp429853, ht := by decide },
  { original := ⟨36116, by norm_num⟩, p := 429889, hp := Block36096.hp429889, r := 353211, t := 194898, hrt := by decide, hc1 := Block36096.hc1429889, hpExp := Block36096.hpExp429889, ht := by decide },
  { original := ⟨36117, by norm_num⟩, p := 429899, hp := Block36096.hp429899, r := 18990, t := 316895, hrt := by decide, hc1 := Block36096.hc1429899, hpExp := Block36096.hpExp429899, ht := by decide },
  { original := ⟨36118, by norm_num⟩, p := 429901, hp := Block36096.hp429901, r := 226063, t := 141568, hrt := by decide, hc1 := Block36096.hc1429901, hpExp := Block36096.hpExp429901, ht := by decide },
  { original := ⟨36119, by norm_num⟩, p := 429911, hp := Block36096.hp429911, r := 274419, t := 304157, hrt := by decide, hc1 := Block36096.hc1429911, hpExp := Block36096.hpExp429911, ht := by decide },
  { original := ⟨36120, by norm_num⟩, p := 429911, hp := Block36096.hp429911, r := 339313, t := 336017, hrt := by decide, hc1 := Block36096.hc1429911, hpExp := Block36096.hpExp429911, ht := by decide },
  { original := ⟨36121, by norm_num⟩, p := 429911, hp := Block36096.hp429911, r := 395992, t := 219648, hrt := by decide, hc1 := Block36096.hc1429911, hpExp := Block36096.hpExp429911, ht := by decide },
  { original := ⟨36122, by norm_num⟩, p := 429917, hp := Block36096.hp429917, r := 302543, t := 377180, hrt := by decide, hc1 := Block36096.hc1429917, hpExp := Block36096.hpExp429917, ht := by decide },
  { original := ⟨36123, by norm_num⟩, p := 429917, hp := Block36096.hp429917, r := 311405, t := 359791, hrt := by decide, hc1 := Block36096.hc1429917, hpExp := Block36096.hpExp429917, ht := by decide },
  { original := ⟨36124, by norm_num⟩, p := 429917, hp := Block36096.hp429917, r := 357239, t := 122863, hrt := by decide, hc1 := Block36096.hc1429917, hpExp := Block36096.hpExp429917, ht := by decide },
  { original := ⟨36125, by norm_num⟩, p := 429929, hp := Block36096.hp429929, r := 220703, t := 260800, hrt := by decide, hc1 := Block36096.hc1429929, hpExp := Block36096.hpExp429929, ht := by decide },
  { original := ⟨36126, by norm_num⟩, p := 429931, hp := Block36096.hp429931, r := 85840, t := 246498, hrt := by decide, hc1 := Block36096.hc1429931, hpExp := Block36096.hpExp429931, ht := by decide },
  { original := ⟨36127, by norm_num⟩, p := 429937, hp := Block36096.hp429937, r := 4650, t := 296942, hrt := by decide, hc1 := Block36096.hc1429937, hpExp := Block36096.hpExp429937, ht := by decide },
  { original := ⟨36128, by norm_num⟩, p := 429943, hp := Block36096.hp429943, r := 161434, t := 134429, hrt := by decide, hc1 := Block36096.hc1429943, hpExp := Block36096.hpExp429943, ht := by decide },
  { original := ⟨36129, by norm_num⟩, p := 429953, hp := Block36096.hp429953, r := 286900, t := 119961, hrt := by decide, hc1 := Block36096.hc1429953, hpExp := Block36096.hpExp429953, ht := by decide },
  { original := ⟨36130, by norm_num⟩, p := 429971, hp := Block36096.hp429971, r := 140917, t := 111666, hrt := by decide, hc1 := Block36096.hc1429971, hpExp := Block36096.hpExp429971, ht := by decide },
  { original := ⟨36131, by norm_num⟩, p := 430007, hp := Block36096.hp430007, r := 314524, t := 421140, hrt := by decide, hc1 := Block36096.hc1430007, hpExp := Block36096.hpExp430007, ht := by decide },
  { original := ⟨36132, by norm_num⟩, p := 430061, hp := Block36096.hp430061, r := 188701, t := 137906, hrt := by decide, hc1 := Block36096.hc1430061, hpExp := Block36096.hpExp430061, ht := by decide },
  { original := ⟨36133, by norm_num⟩, p := 430091, hp := Block36096.hp430091, r := 184321, t := 56697, hrt := by decide, hc1 := Block36096.hc1430091, hpExp := Block36096.hpExp430091, ht := by decide },
  { original := ⟨36134, by norm_num⟩, p := 430139, hp := Block36096.hp430139, r := 70649, t := 37184, hrt := by decide, hc1 := Block36096.hc1430139, hpExp := Block36096.hpExp430139, ht := by decide },
  { original := ⟨36135, by norm_num⟩, p := 430139, hp := Block36096.hp430139, r := 172174, t := 314062, hrt := by decide, hc1 := Block36096.hc1430139, hpExp := Block36096.hpExp430139, ht := by decide },
  { original := ⟨36136, by norm_num⟩, p := 430139, hp := Block36096.hp430139, r := 302920, t := 78893, hrt := by decide, hc1 := Block36096.hc1430139, hpExp := Block36096.hpExp430139, ht := by decide },
  { original := ⟨36137, by norm_num⟩, p := 430259, hp := Block36096.hp430259, r := 345452, t := 428715, hrt := by decide, hc1 := Block36096.hc1430259, hpExp := Block36096.hpExp430259, ht := by decide },
  { original := ⟨36138, by norm_num⟩, p := 430267, hp := Block36096.hp430267, r := 281055, t := 390764, hrt := by decide, hc1 := Block36096.hc1430267, hpExp := Block36096.hpExp430267, ht := by decide },
  { original := ⟨36139, by norm_num⟩, p := 430277, hp := Block36096.hp430277, r := 119600, t := 290164, hrt := by decide, hc1 := Block36096.hc1430277, hpExp := Block36096.hpExp430277, ht := by decide },
  { original := ⟨36140, by norm_num⟩, p := 430279, hp := Block36096.hp430279, r := 173176, t := 379527, hrt := by decide, hc1 := Block36096.hc1430279, hpExp := Block36096.hpExp430279, ht := by decide },
  { original := ⟨36141, by norm_num⟩, p := 430289, hp := Block36096.hp430289, r := 268119, t := 100559, hrt := by decide, hc1 := Block36096.hc1430289, hpExp := Block36096.hpExp430289, ht := by decide },
  { original := ⟨36142, by norm_num⟩, p := 430303, hp := Block36096.hp430303, r := 262811, t := 98380, hrt := by decide, hc1 := Block36096.hc1430303, hpExp := Block36096.hpExp430303, ht := by decide },
  { original := ⟨36143, by norm_num⟩, p := 430303, hp := Block36096.hp430303, r := 273452, t := 142694, hrt := by decide, hc1 := Block36096.hc1430303, hpExp := Block36096.hpExp430303, ht := by decide },
  { original := ⟨36144, by norm_num⟩, p := 430303, hp := Block36096.hp430303, r := 352181, t := 189229, hrt := by decide, hc1 := Block36096.hc1430303, hpExp := Block36096.hpExp430303, ht := by decide },
  { original := ⟨36145, by norm_num⟩, p := 430319, hp := Block36096.hp430319, r := 267875, t := 411960, hrt := by decide, hc1 := Block36096.hc1430319, hpExp := Block36096.hpExp430319, ht := by decide },
  { original := ⟨36146, by norm_num⟩, p := 430333, hp := Block36096.hp430333, r := 13634, t := 152836, hrt := by decide, hc1 := Block36096.hc1430333, hpExp := Block36096.hpExp430333, ht := by decide },
  { original := ⟨36147, by norm_num⟩, p := 430333, hp := Block36096.hp430333, r := 75449, t := 206739, hrt := by decide, hc1 := Block36096.hc1430333, hpExp := Block36096.hpExp430333, ht := by decide },
  { original := ⟨36148, by norm_num⟩, p := 430333, hp := Block36096.hp430333, r := 251030, t := 70758, hrt := by decide, hc1 := Block36096.hc1430333, hpExp := Block36096.hpExp430333, ht := by decide },
  { original := ⟨36149, by norm_num⟩, p := 430357, hp := Block36096.hp430357, r := 216501, t := 111461, hrt := by decide, hc1 := Block36096.hc1430357, hpExp := Block36096.hpExp430357, ht := by decide },
  { original := ⟨36150, by norm_num⟩, p := 430411, hp := Block36096.hp430411, r := 193847, t := 266237, hrt := by decide, hc1 := Block36096.hc1430411, hpExp := Block36096.hpExp430411, ht := by decide },
  { original := ⟨36151, by norm_num⟩, p := 430427, hp := Block36096.hp430427, r := 121944, t := 116441, hrt := by decide, hc1 := Block36096.hc1430427, hpExp := Block36096.hpExp430427, ht := by decide },
  { original := ⟨36152, by norm_num⟩, p := 430433, hp := Block36096.hp430433, r := 219095, t := 107560, hrt := by decide, hc1 := Block36096.hc1430433, hpExp := Block36096.hpExp430433, ht := by decide },
  { original := ⟨36153, by norm_num⟩, p := 430453, hp := Block36096.hp430453, r := 427018, t := 25363, hrt := by decide, hc1 := Block36096.hc1430453, hpExp := Block36096.hpExp430453, ht := by decide },
  { original := ⟨36154, by norm_num⟩, p := 430499, hp := Block36096.hp430499, r := 204890, t := 198493, hrt := by decide, hc1 := Block36096.hc1430499, hpExp := Block36096.hpExp430499, ht := by decide },
  { original := ⟨36155, by norm_num⟩, p := 430511, hp := Block36096.hp430511, r := 164890, t := 218010, hrt := by decide, hc1 := Block36096.hc1430511, hpExp := Block36096.hpExp430511, ht := by decide },
  { original := ⟨36156, by norm_num⟩, p := 430517, hp := Block36096.hp430517, r := 424122, t := 415880, hrt := by decide, hc1 := Block36096.hc1430517, hpExp := Block36096.hpExp430517, ht := by decide },
  { original := ⟨36157, by norm_num⟩, p := 430571, hp := Block36096.hp430571, r := 134419, t := 331976, hrt := by decide, hc1 := Block36096.hc1430571, hpExp := Block36096.hpExp430571, ht := by decide },
  { original := ⟨36158, by norm_num⟩, p := 430579, hp := Block36096.hp430579, r := 329382, t := 342928, hrt := by decide, hc1 := Block36096.hc1430579, hpExp := Block36096.hpExp430579, ht := by decide },
  { original := ⟨36159, by norm_num⟩, p := 430589, hp := Block36096.hp430589, r := 90844, t := 143619, hrt := by decide, hc1 := Block36096.hc1430589, hpExp := Block36096.hpExp430589, ht := by decide },
  { original := ⟨36160, by norm_num⟩, p := 430601, hp := Block36096.hp430601, r := 208170, t := 353511, hrt := by decide, hc1 := Block36096.hc1430601, hpExp := Block36096.hpExp430601, ht := by decide },
  { original := ⟨36161, by norm_num⟩, p := 430649, hp := Block36096.hp430649, r := 203048, t := 213620, hrt := by decide, hc1 := Block36096.hc1430649, hpExp := Block36096.hpExp430649, ht := by decide },
  { original := ⟨36162, by norm_num⟩, p := 430663, hp := Block36096.hp430663, r := 251196, t := 28272, hrt := by decide, hc1 := Block36096.hc1430663, hpExp := Block36096.hpExp430663, ht := by decide },
  { original := ⟨36163, by norm_num⟩, p := 430663, hp := Block36096.hp430663, r := 277643, t := 150251, hrt := by decide, hc1 := Block36096.hc1430663, hpExp := Block36096.hpExp430663, ht := by decide },
  { original := ⟨36164, by norm_num⟩, p := 430663, hp := Block36096.hp430663, r := 392498, t := 252140, hrt := by decide, hc1 := Block36096.hc1430663, hpExp := Block36096.hpExp430663, ht := by decide },
  { original := ⟨36165, by norm_num⟩, p := 430691, hp := Block36096.hp430691, r := 89636, t := 356474, hrt := by decide, hc1 := Block36096.hc1430691, hpExp := Block36096.hpExp430691, ht := by decide },
  { original := ⟨36166, by norm_num⟩, p := 430691, hp := Block36096.hp430691, r := 236281, t := 299525, hrt := by decide, hc1 := Block36096.hc1430691, hpExp := Block36096.hpExp430691, ht := by decide },
  { original := ⟨36167, by norm_num⟩, p := 430691, hp := Block36096.hp430691, r := 373501, t := 205383, hrt := by decide, hc1 := Block36096.hc1430691, hpExp := Block36096.hpExp430691, ht := by decide },
  { original := ⟨36168, by norm_num⟩, p := 430697, hp := Block36096.hp430697, r := 260683, t := 286247, hrt := by decide, hc1 := Block36096.hc1430697, hpExp := Block36096.hpExp430697, ht := by decide },
  { original := ⟨36169, by norm_num⟩, p := 430699, hp := Block36096.hp430699, r := 321227, t := 77264, hrt := by decide, hc1 := Block36096.hc1430699, hpExp := Block36096.hpExp430699, ht := by decide },
  { original := ⟨36170, by norm_num⟩, p := 430723, hp := Block36096.hp430723, r := 147964, t := 230592, hrt := by decide, hc1 := Block36096.hc1430723, hpExp := Block36096.hpExp430723, ht := by decide },
  { original := ⟨36171, by norm_num⟩, p := 430739, hp := Block36096.hp430739, r := 38408, t := 178328, hrt := by decide, hc1 := Block36096.hc1430739, hpExp := Block36096.hpExp430739, ht := by decide },
  { original := ⟨36172, by norm_num⟩, p := 430741, hp := Block36096.hp430741, r := 2921, t := 57283, hrt := by decide, hc1 := Block36096.hc1430741, hpExp := Block36096.hpExp430741, ht := by decide },
  { original := ⟨36173, by norm_num⟩, p := 430741, hp := Block36096.hp430741, r := 45486, t := 193054, hrt := by decide, hc1 := Block36096.hc1430741, hpExp := Block36096.hpExp430741, ht := by decide },
  { original := ⟨36174, by norm_num⟩, p := 430741, hp := Block36096.hp430741, r := 219859, t := 180404, hrt := by decide, hc1 := Block36096.hc1430741, hpExp := Block36096.hpExp430741, ht := by decide },
  { original := ⟨36175, by norm_num⟩, p := 430747, hp := Block36096.hp430747, r := 54171, t := 29219, hrt := by decide, hc1 := Block36096.hc1430747, hpExp := Block36096.hpExp430747, ht := by decide },
  { original := ⟨36176, by norm_num⟩, p := 430751, hp := Block36096.hp430751, r := 271261, t := 407765, hrt := by decide, hc1 := Block36096.hc1430751, hpExp := Block36096.hpExp430751, ht := by decide },
  { original := ⟨36177, by norm_num⟩, p := 430753, hp := Block36096.hp430753, r := 308105, t := 401751, hrt := by decide, hc1 := Block36096.hc1430753, hpExp := Block36096.hpExp430753, ht := by decide },
  { original := ⟨36178, by norm_num⟩, p := 430769, hp := Block36096.hp430769, r := 192194, t := 314759, hrt := by decide, hc1 := Block36096.hc1430769, hpExp := Block36096.hpExp430769, ht := by decide },
  { original := ⟨36179, by norm_num⟩, p := 430783, hp := Block36096.hp430783, r := 160791, t := 341594, hrt := by decide, hc1 := Block36096.hc1430783, hpExp := Block36096.hpExp430783, ht := by decide },
  { original := ⟨36180, by norm_num⟩, p := 430789, hp := Block36096.hp430789, r := 426838, t := 337040, hrt := by decide, hc1 := Block36096.hc1430789, hpExp := Block36096.hpExp430789, ht := by decide },
  { original := ⟨36181, by norm_num⟩, p := 430811, hp := Block36096.hp430811, r := 371468, t := 243730, hrt := by decide, hc1 := Block36096.hc1430811, hpExp := Block36096.hpExp430811, ht := by decide },
  { original := ⟨36182, by norm_num⟩, p := 430819, hp := Block36096.hp430819, r := 15536, t := 86332, hrt := by decide, hc1 := Block36096.hc1430819, hpExp := Block36096.hpExp430819, ht := by decide },
  { original := ⟨36183, by norm_num⟩, p := 430823, hp := Block36096.hp430823, r := 392743, t := 3130, hrt := by decide, hc1 := Block36096.hc1430823, hpExp := Block36096.hpExp430823, ht := by decide },
  { original := ⟨36184, by norm_num⟩, p := 430847, hp := Block36096.hp430847, r := 321748, t := 92811, hrt := by decide, hc1 := Block36096.hc1430847, hpExp := Block36096.hpExp430847, ht := by decide },
  { original := ⟨36185, by norm_num⟩, p := 430861, hp := Block36096.hp430861, r := 421377, t := 333948, hrt := by decide, hc1 := Block36096.hc1430861, hpExp := Block36096.hpExp430861, ht := by decide },
  { original := ⟨36186, by norm_num⟩, p := 430873, hp := Block36096.hp430873, r := 418252, t := 53364, hrt := by decide, hc1 := Block36096.hc1430873, hpExp := Block36096.hpExp430873, ht := by decide },
  { original := ⟨36187, by norm_num⟩, p := 430883, hp := Block36096.hp430883, r := 341046, t := 215579, hrt := by decide, hc1 := Block36096.hc1430883, hpExp := Block36096.hpExp430883, ht := by decide },
  { original := ⟨36188, by norm_num⟩, p := 430891, hp := Block36096.hp430891, r := 404365, t := 223919, hrt := by decide, hc1 := Block36096.hc1430891, hpExp := Block36096.hpExp430891, ht := by decide },
  { original := ⟨36189, by norm_num⟩, p := 430897, hp := Block36096.hp430897, r := 312010, t := 421954, hrt := by decide, hc1 := Block36096.hc1430897, hpExp := Block36096.hpExp430897, ht := by decide },
  { original := ⟨36190, by norm_num⟩, p := 430907, hp := Block36096.hp430907, r := 36723, t := 360165, hrt := by decide, hc1 := Block36096.hc1430907, hpExp := Block36096.hpExp430907, ht := by decide },
  { original := ⟨36191, by norm_num⟩, p := 430907, hp := Block36096.hp430907, r := 253310, t := 72391, hrt := by decide, hc1 := Block36096.hc1430907, hpExp := Block36096.hpExp430907, ht := by decide },
  { original := ⟨36192, by norm_num⟩, p := 430907, hp := Block36096.hp430907, r := 337973, t := 429258, hrt := by decide, hc1 := Block36096.hc1430907, hpExp := Block36096.hpExp430907, ht := by decide },
  { original := ⟨36193, by norm_num⟩, p := 430921, hp := Block36096.hp430921, r := 31514, t := 334831, hrt := by decide, hc1 := Block36096.hc1430921, hpExp := Block36096.hpExp430921, ht := by decide },
  { original := ⟨36194, by norm_num⟩, p := 430949, hp := Block36096.hp430949, r := 382809, t := 218546, hrt := by decide, hc1 := Block36096.hc1430949, hpExp := Block36096.hpExp430949, ht := by decide },
  { original := ⟨36195, by norm_num⟩, p := 430979, hp := Block36096.hp430979, r := 131715, t := 114137, hrt := by decide, hc1 := Block36096.hc1430979, hpExp := Block36096.hpExp430979, ht := by decide },
  { original := ⟨36196, by norm_num⟩, p := 430979, hp := Block36096.hp430979, r := 266695, t := 218442, hrt := by decide, hc1 := Block36096.hc1430979, hpExp := Block36096.hpExp430979, ht := by decide },
  { original := ⟨36197, by norm_num⟩, p := 430979, hp := Block36096.hp430979, r := 421987, t := 98400, hrt := by decide, hc1 := Block36096.hc1430979, hpExp := Block36096.hpExp430979, ht := by decide },
  { original := ⟨36198, by norm_num⟩, p := 430981, hp := Block36096.hp430981, r := 110019, t := 288054, hrt := by decide, hc1 := Block36096.hc1430981, hpExp := Block36096.hpExp430981, ht := by decide },
  { original := ⟨36199, by norm_num⟩, p := 430999, hp := Block36096.hp430999, r := 272351, t := 283321, hrt := by decide, hc1 := Block36096.hc1430999, hpExp := Block36096.hpExp430999, ht := by decide },
  { original := ⟨36200, by norm_num⟩, p := 431029, hp := Block36096.hp431029, r := 43398, t := 115170, hrt := by decide, hc1 := Block36096.hc1431029, hpExp := Block36096.hpExp431029, ht := by decide },
  { original := ⟨36201, by norm_num⟩, p := 431063, hp := Block36096.hp431063, r := 16995, t := 273526, hrt := by decide, hc1 := Block36096.hc1431063, hpExp := Block36096.hpExp431063, ht := by decide },
  { original := ⟨36202, by norm_num⟩, p := 431107, hp := Block36096.hp431107, r := 95303, t := 243047, hrt := by decide, hc1 := Block36096.hc1431107, hpExp := Block36096.hpExp431107, ht := by decide },
  { original := ⟨36203, by norm_num⟩, p := 431141, hp := Block36096.hp431141, r := 157573, t := 347753, hrt := by decide, hc1 := Block36096.hc1431141, hpExp := Block36096.hpExp431141, ht := by decide },
  { original := ⟨36204, by norm_num⟩, p := 431141, hp := Block36096.hp431141, r := 170239, t := 389705, hrt := by decide, hc1 := Block36096.hc1431141, hpExp := Block36096.hpExp431141, ht := by decide },
  { original := ⟨36205, by norm_num⟩, p := 431141, hp := Block36096.hp431141, r := 393336, t := 124824, hrt := by decide, hc1 := Block36096.hc1431141, hpExp := Block36096.hpExp431141, ht := by decide },
  { original := ⟨36206, by norm_num⟩, p := 431191, hp := Block36096.hp431191, r := 19510, t := 109940, hrt := by decide, hc1 := Block36096.hc1431191, hpExp := Block36096.hpExp431191, ht := by decide },
  { original := ⟨36207, by norm_num⟩, p := 431203, hp := Block36096.hp431203, r := 269736, t := 272420, hrt := by decide, hc1 := Block36096.hc1431203, hpExp := Block36096.hpExp431203, ht := by decide },
  { original := ⟨36208, by norm_num⟩, p := 431213, hp := Block36096.hp431213, r := 95497, t := 231697, hrt := by decide, hc1 := Block36096.hc1431213, hpExp := Block36096.hpExp431213, ht := by decide },
  { original := ⟨36209, by norm_num⟩, p := 431219, hp := Block36096.hp431219, r := 372522, t := 261975, hrt := by decide, hc1 := Block36096.hc1431219, hpExp := Block36096.hpExp431219, ht := by decide },
  { original := ⟨36210, by norm_num⟩, p := 431237, hp := Block36096.hp431237, r := 273, t := 99880, hrt := by decide, hc1 := Block36096.hc1431237, hpExp := Block36096.hpExp431237, ht := by decide },
  { original := ⟨36211, by norm_num⟩, p := 431269, hp := Block36096.hp431269, r := 23926, t := 47233, hrt := by decide, hc1 := Block36096.hc1431269, hpExp := Block36096.hpExp431269, ht := by decide },
  { original := ⟨36212, by norm_num⟩, p := 431269, hp := Block36096.hp431269, r := 169436, t := 88783, hrt := by decide, hc1 := Block36096.hc1431269, hpExp := Block36096.hpExp431269, ht := by decide },
  { original := ⟨36213, by norm_num⟩, p := 431269, hp := Block36096.hp431269, r := 318516, t := 295253, hrt := by decide, hc1 := Block36096.hc1431269, hpExp := Block36096.hpExp431269, ht := by decide },
  { original := ⟨36214, by norm_num⟩, p := 431297, hp := Block36096.hp431297, r := 428308, t := 300295, hrt := by decide, hc1 := Block36096.hc1431297, hpExp := Block36096.hpExp431297, ht := by decide },
  { original := ⟨36215, by norm_num⟩, p := 431329, hp := Block36096.hp431329, r := 297938, t := 314765, hrt := by decide, hc1 := Block36096.hc1431329, hpExp := Block36096.hpExp431329, ht := by decide },
  { original := ⟨36216, by norm_num⟩, p := 431339, hp := Block36096.hp431339, r := 413245, t := 370465, hrt := by decide, hc1 := Block36096.hc1431339, hpExp := Block36096.hpExp431339, ht := by decide },
  { original := ⟨36217, by norm_num⟩, p := 431369, hp := Block36096.hp431369, r := 306064, t := 266111, hrt := by decide, hc1 := Block36096.hc1431369, hpExp := Block36096.hpExp431369, ht := by decide },
  { original := ⟨36218, by norm_num⟩, p := 431377, hp := Block36096.hp431377, r := 57914, t := 140168, hrt := by decide, hc1 := Block36096.hc1431377, hpExp := Block36096.hpExp431377, ht := by decide },
  { original := ⟨36219, by norm_num⟩, p := 431423, hp := Block36096.hp431423, r := 131550, t := 21527, hrt := by decide, hc1 := Block36096.hc1431423, hpExp := Block36096.hpExp431423, ht := by decide },
  { original := ⟨36220, by norm_num⟩, p := 431429, hp := Block36096.hp431429, r := 290021, t := 173533, hrt := by decide, hc1 := Block36096.hc1431429, hpExp := Block36096.hpExp431429, ht := by decide },
  { original := ⟨36221, by norm_num⟩, p := 431441, hp := Block36096.hp431441, r := 38276, t := 306768, hrt := by decide, hc1 := Block36096.hc1431441, hpExp := Block36096.hpExp431441, ht := by decide },
  { original := ⟨36222, by norm_num⟩, p := 431441, hp := Block36096.hp431441, r := 349167, t := 212821, hrt := by decide, hc1 := Block36096.hc1431441, hpExp := Block36096.hpExp431441, ht := by decide },
  { original := ⟨36223, by norm_num⟩, p := 431441, hp := Block36096.hp431441, r := 378680, t := 343293, hrt := by decide, hc1 := Block36096.hc1431441, hpExp := Block36096.hpExp431441, ht := by decide },
  { original := ⟨36224, by norm_num⟩, p := 431447, hp := Block36096.hp431447, r := 301414, t := 301718, hrt := by decide, hc1 := Block36096.hc1431447, hpExp := Block36096.hpExp431447, ht := by decide },
  { original := ⟨36225, by norm_num⟩, p := 431449, hp := Block36096.hp431449, r := 390079, t := 212125, hrt := by decide, hc1 := Block36096.hc1431449, hpExp := Block36096.hpExp431449, ht := by decide },
  { original := ⟨36226, by norm_num⟩, p := 431521, hp := Block36096.hp431521, r := 194492, t := 285181, hrt := by decide, hc1 := Block36096.hc1431521, hpExp := Block36096.hpExp431521, ht := by decide },
  { original := ⟨36227, by norm_num⟩, p := 431521, hp := Block36096.hp431521, r := 200163, t := 250030, hrt := by decide, hc1 := Block36096.hc1431521, hpExp := Block36096.hpExp431521, ht := by decide },
  { original := ⟨36228, by norm_num⟩, p := 431521, hp := Block36096.hp431521, r := 262361, t := 327831, hrt := by decide, hc1 := Block36096.hc1431521, hpExp := Block36096.hpExp431521, ht := by decide },
  { original := ⟨36229, by norm_num⟩, p := 431533, hp := Block36096.hp431533, r := 138259, t := 219641, hrt := by decide, hc1 := Block36096.hc1431533, hpExp := Block36096.hpExp431533, ht := by decide },
  { original := ⟨36230, by norm_num⟩, p := 431567, hp := Block36096.hp431567, r := 196014, t := 229682, hrt := by decide, hc1 := Block36096.hc1431567, hpExp := Block36096.hpExp431567, ht := by decide },
  { original := ⟨36231, by norm_num⟩, p := 431581, hp := Block36096.hp431581, r := 6919, t := 8200, hrt := by decide, hc1 := Block36096.hc1431581, hpExp := Block36096.hpExp431581, ht := by decide },
  { original := ⟨36232, by norm_num⟩, p := 431581, hp := Block36096.hp431581, r := 273608, t := 418770, hrt := by decide, hc1 := Block36096.hc1431581, hpExp := Block36096.hpExp431581, ht := by decide },
  { original := ⟨36233, by norm_num⟩, p := 431581, hp := Block36096.hp431581, r := 333943, t := 4611, hrt := by decide, hc1 := Block36096.hc1431581, hpExp := Block36096.hpExp431581, ht := by decide },
  { original := ⟨36234, by norm_num⟩, p := 431597, hp := Block36096.hp431597, r := 11671, t := 146784, hrt := by decide, hc1 := Block36096.hc1431597, hpExp := Block36096.hpExp431597, ht := by decide },
  { original := ⟨36235, by norm_num⟩, p := 431603, hp := Block36096.hp431603, r := 133086, t := 128995, hrt := by decide, hc1 := Block36096.hc1431603, hpExp := Block36096.hpExp431603, ht := by decide },
  { original := ⟨36236, by norm_num⟩, p := 431603, hp := Block36096.hp431603, r := 258396, t := 2340, hrt := by decide, hc1 := Block36096.hc1431603, hpExp := Block36096.hpExp431603, ht := by decide },
  { original := ⟨36237, by norm_num⟩, p := 431603, hp := Block36096.hp431603, r := 421849, t := 300268, hrt := by decide, hc1 := Block36096.hc1431603, hpExp := Block36096.hpExp431603, ht := by decide },
  { original := ⟨36238, by norm_num⟩, p := 431617, hp := Block36096.hp431617, r := 380307, t := 379062, hrt := by decide, hc1 := Block36096.hc1431617, hpExp := Block36096.hpExp431617, ht := by decide },
  { original := ⟨36239, by norm_num⟩, p := 431621, hp := Block36096.hp431621, r := 364906, t := 67560, hrt := by decide, hc1 := Block36096.hc1431621, hpExp := Block36096.hpExp431621, ht := by decide },
  { original := ⟨36240, by norm_num⟩, p := 431659, hp := Block36096.hp431659, r := 92254, t := 150943, hrt := by decide, hc1 := Block36096.hc1431659, hpExp := Block36096.hpExp431659, ht := by decide },
  { original := ⟨36241, by norm_num⟩, p := 431659, hp := Block36096.hp431659, r := 103922, t := 408317, hrt := by decide, hc1 := Block36096.hc1431659, hpExp := Block36096.hpExp431659, ht := by decide },
  { original := ⟨36242, by norm_num⟩, p := 431659, hp := Block36096.hp431659, r := 131179, t := 304058, hrt := by decide, hc1 := Block36096.hc1431659, hpExp := Block36096.hpExp431659, ht := by decide },
  { original := ⟨36243, by norm_num⟩, p := 431671, hp := Block36096.hp431671, r := 185540, t := 334587, hrt := by decide, hc1 := Block36096.hc1431671, hpExp := Block36096.hpExp431671, ht := by decide },
  { original := ⟨36244, by norm_num⟩, p := 431707, hp := Block36096.hp431707, r := 413692, t := 30809, hrt := by decide, hc1 := Block36096.hc1431707, hpExp := Block36096.hpExp431707, ht := by decide },
  { original := ⟨36245, by norm_num⟩, p := 431729, hp := Block36096.hp431729, r := 413341, t := 149534, hrt := by decide, hc1 := Block36096.hc1431729, hpExp := Block36096.hpExp431729, ht := by decide },
  { original := ⟨36246, by norm_num⟩, p := 431759, hp := Block36096.hp431759, r := 168225, t := 23964, hrt := by decide, hc1 := Block36096.hc1431759, hpExp := Block36096.hpExp431759, ht := by decide },
  { original := ⟨36247, by norm_num⟩, p := 431777, hp := Block36096.hp431777, r := 56862, t := 157022, hrt := by decide, hc1 := Block36096.hc1431777, hpExp := Block36096.hpExp431777, ht := by decide },
  { original := ⟨36248, by norm_num⟩, p := 431777, hp := Block36096.hp431777, r := 60519, t := 106078, hrt := by decide, hc1 := Block36096.hc1431777, hpExp := Block36096.hpExp431777, ht := by decide },
  { original := ⟨36249, by norm_num⟩, p := 431777, hp := Block36096.hp431777, r := 334014, t := 168677, hrt := by decide, hc1 := Block36096.hc1431777, hpExp := Block36096.hpExp431777, ht := by decide },
  { original := ⟨36250, by norm_num⟩, p := 431797, hp := Block36096.hp431797, r := 120092, t := 20661, hrt := by decide, hc1 := Block36096.hc1431797, hpExp := Block36096.hpExp431797, ht := by decide },
  { original := ⟨36251, by norm_num⟩, p := 431803, hp := Block36096.hp431803, r := 19279, t := 159148, hrt := by decide, hc1 := Block36096.hc1431803, hpExp := Block36096.hpExp431803, ht := by decide },
  { original := ⟨36252, by norm_num⟩, p := 431807, hp := Block36096.hp431807, r := 381826, t := 296815, hrt := by decide, hc1 := Block36096.hc1431807, hpExp := Block36096.hpExp431807, ht := by decide },
  { original := ⟨36253, by norm_num⟩, p := 431833, hp := Block36096.hp431833, r := 35050, t := 74196, hrt := by decide, hc1 := Block36096.hc1431833, hpExp := Block36096.hpExp431833, ht := by decide },
  { original := ⟨36254, by norm_num⟩, p := 431833, hp := Block36096.hp431833, r := 187197, t := 261638, hrt := by decide, hc1 := Block36096.hc1431833, hpExp := Block36096.hpExp431833, ht := by decide },
  { original := ⟨36255, by norm_num⟩, p := 431833, hp := Block36096.hp431833, r := 276239, t := 95999, hrt := by decide, hc1 := Block36096.hc1431833, hpExp := Block36096.hpExp431833, ht := by decide },
  { original := ⟨36256, by norm_num⟩, p := 431857, hp := Block36096.hp431857, r := 130102, t := 121770, hrt := by decide, hc1 := Block36096.hc1431857, hpExp := Block36096.hpExp431857, ht := by decide },
  { original := ⟨36257, by norm_num⟩, p := 431867, hp := Block36096.hp431867, r := 333305, t := 295045, hrt := by decide, hc1 := Block36096.hc1431867, hpExp := Block36096.hpExp431867, ht := by decide },
  { original := ⟨36258, by norm_num⟩, p := 431869, hp := Block36096.hp431869, r := 86428, t := 314399, hrt := by decide, hc1 := Block36096.hc1431869, hpExp := Block36096.hpExp431869, ht := by decide },
  { original := ⟨36259, by norm_num⟩, p := 431869, hp := Block36096.hp431869, r := 262251, t := 108210, hrt := by decide, hc1 := Block36096.hc1431869, hpExp := Block36096.hpExp431869, ht := by decide },
  { original := ⟨36260, by norm_num⟩, p := 431869, hp := Block36096.hp431869, r := 339419, t := 9260, hrt := by decide, hc1 := Block36096.hc1431869, hpExp := Block36096.hpExp431869, ht := by decide },
  { original := ⟨36261, by norm_num⟩, p := 431881, hp := Block36096.hp431881, r := 166152, t := 73260, hrt := by decide, hc1 := Block36096.hc1431881, hpExp := Block36096.hpExp431881, ht := by decide },
  { original := ⟨36262, by norm_num⟩, p := 431887, hp := Block36096.hp431887, r := 194824, t := 417809, hrt := by decide, hc1 := Block36096.hc1431887, hpExp := Block36096.hpExp431887, ht := by decide },
  { original := ⟨36263, by norm_num⟩, p := 431887, hp := Block36096.hp431887, r := 296470, t := 389336, hrt := by decide, hc1 := Block36096.hc1431887, hpExp := Block36096.hpExp431887, ht := by decide },
  { original := ⟨36264, by norm_num⟩, p := 431887, hp := Block36096.hp431887, r := 309358, t := 56629, hrt := by decide, hc1 := Block36096.hc1431887, hpExp := Block36096.hpExp431887, ht := by decide },
  { original := ⟨36265, by norm_num⟩, p := 431891, hp := Block36096.hp431891, r := 56232, t := 217449, hrt := by decide, hc1 := Block36096.hc1431891, hpExp := Block36096.hpExp431891, ht := by decide },
  { original := ⟨36266, by norm_num⟩, p := 431911, hp := Block36096.hp431911, r := 307819, t := 338463, hrt := by decide, hc1 := Block36096.hc1431911, hpExp := Block36096.hpExp431911, ht := by decide },
  { original := ⟨36267, by norm_num⟩, p := 431929, hp := Block36096.hp431929, r := 351759, t := 219738, hrt := by decide, hc1 := Block36096.hc1431929, hpExp := Block36096.hpExp431929, ht := by decide },
  { original := ⟨36268, by norm_num⟩, p := 431933, hp := Block36096.hp431933, r := 317446, t := 401171, hrt := by decide, hc1 := Block36096.hc1431933, hpExp := Block36096.hpExp431933, ht := by decide },
  { original := ⟨36269, by norm_num⟩, p := 431993, hp := Block36096.hp431993, r := 289790, t := 245293, hrt := by decide, hc1 := Block36096.hc1431993, hpExp := Block36096.hpExp431993, ht := by decide },
  { original := ⟨36270, by norm_num⟩, p := 432007, hp := Block36096.hp432007, r := 304864, t := 288194, hrt := by decide, hc1 := Block36096.hc1432007, hpExp := Block36096.hpExp432007, ht := by decide },
  { original := ⟨36271, by norm_num⟩, p := 432023, hp := Block36096.hp432023, r := 214760, t := 210450, hrt := by decide, hc1 := Block36096.hc1432023, hpExp := Block36096.hpExp432023, ht := by decide },
  { original := ⟨36272, by norm_num⟩, p := 432037, hp := Block36096.hp432037, r := 167470, t := 295669, hrt := by decide, hc1 := Block36096.hc1432037, hpExp := Block36096.hpExp432037, ht := by decide },
  { original := ⟨36273, by norm_num⟩, p := 432059, hp := Block36096.hp432059, r := 336027, t := 174622, hrt := by decide, hc1 := Block36096.hc1432059, hpExp := Block36096.hpExp432059, ht := by decide },
  { original := ⟨36274, by norm_num⟩, p := 432067, hp := Block36096.hp432067, r := 66542, t := 396660, hrt := by decide, hc1 := Block36096.hc1432067, hpExp := Block36096.hpExp432067, ht := by decide },
  { original := ⟨36275, by norm_num⟩, p := 432067, hp := Block36096.hp432067, r := 163080, t := 167477, hrt := by decide, hc1 := Block36096.hc1432067, hpExp := Block36096.hpExp432067, ht := by decide },
  { original := ⟨36276, by norm_num⟩, p := 432067, hp := Block36096.hp432067, r := 258916, t := 299997, hrt := by decide, hc1 := Block36096.hc1432067, hpExp := Block36096.hpExp432067, ht := by decide },
  { original := ⟨36277, by norm_num⟩, p := 432073, hp := Block36096.hp432073, r := 377561, t := 133012, hrt := by decide, hc1 := Block36096.hc1432073, hpExp := Block36096.hpExp432073, ht := by decide },
  { original := ⟨36278, by norm_num⟩, p := 432097, hp := Block36096.hp432097, r := 116419, t := 408700, hrt := by decide, hc1 := Block36096.hc1432097, hpExp := Block36096.hpExp432097, ht := by decide },
  { original := ⟨36279, by norm_num⟩, p := 432121, hp := Block36096.hp432121, r := 232244, t := 132727, hrt := by decide, hc1 := Block36096.hc1432121, hpExp := Block36096.hpExp432121, ht := by decide },
  { original := ⟨36280, by norm_num⟩, p := 432137, hp := Block36096.hp432137, r := 44106, t := 330293, hrt := by decide, hc1 := Block36096.hc1432137, hpExp := Block36096.hpExp432137, ht := by decide },
  { original := ⟨36281, by norm_num⟩, p := 432139, hp := Block36096.hp432139, r := 239792, t := 75508, hrt := by decide, hc1 := Block36096.hc1432139, hpExp := Block36096.hpExp432139, ht := by decide },
  { original := ⟨36282, by norm_num⟩, p := 432143, hp := Block36096.hp432143, r := 229467, t := 363042, hrt := by decide, hc1 := Block36096.hc1432143, hpExp := Block36096.hpExp432143, ht := by decide },
  { original := ⟨36283, by norm_num⟩, p := 432143, hp := Block36096.hp432143, r := 234286, t := 122007, hrt := by decide, hc1 := Block36096.hc1432143, hpExp := Block36096.hpExp432143, ht := by decide },
  { original := ⟨36284, by norm_num⟩, p := 432143, hp := Block36096.hp432143, r := 339494, t := 379237, hrt := by decide, hc1 := Block36096.hc1432143, hpExp := Block36096.hpExp432143, ht := by decide },
  { original := ⟨36285, by norm_num⟩, p := 432161, hp := Block36096.hp432161, r := 100829, t := 30136, hrt := by decide, hc1 := Block36096.hc1432161, hpExp := Block36096.hpExp432161, ht := by decide },
  { original := ⟨36286, by norm_num⟩, p := 432161, hp := Block36096.hp432161, r := 287367, t := 67294, hrt := by decide, hc1 := Block36096.hc1432161, hpExp := Block36096.hpExp432161, ht := by decide },
  { original := ⟨36287, by norm_num⟩, p := 432161, hp := Block36096.hp432161, r := 390767, t := 334731, hrt := by decide, hc1 := Block36096.hc1432161, hpExp := Block36096.hpExp432161, ht := by decide },
  { original := ⟨36288, by norm_num⟩, p := 432199, hp := Block36096.hp432199, r := 63033, t := 391092, hrt := by decide, hc1 := Block36096.hc1432199, hpExp := Block36096.hpExp432199, ht := by decide },
  { original := ⟨36289, by norm_num⟩, p := 432203, hp := Block36096.hp432203, r := 76408, t := 148998, hrt := by decide, hc1 := Block36096.hc1432203, hpExp := Block36096.hpExp432203, ht := by decide },
  { original := ⟨36290, by norm_num⟩, p := 432227, hp := Block36096.hp432227, r := 138162, t := 11794, hrt := by decide, hc1 := Block36096.hc1432227, hpExp := Block36096.hpExp432227, ht := by decide },
  { original := ⟨36291, by norm_num⟩, p := 432241, hp := Block36096.hp432241, r := 21187, t := 159264, hrt := by decide, hc1 := Block36096.hc1432241, hpExp := Block36096.hpExp432241, ht := by decide },
  { original := ⟨36292, by norm_num⟩, p := 432251, hp := Block36096.hp432251, r := 39327, t := 291198, hrt := by decide, hc1 := Block36096.hc1432251, hpExp := Block36096.hpExp432251, ht := by decide },
  { original := ⟨36293, by norm_num⟩, p := 432287, hp := Block36096.hp432287, r := 103238, t := 105863, hrt := by decide, hc1 := Block36096.hc1432287, hpExp := Block36096.hpExp432287, ht := by decide },
  { original := ⟨36294, by norm_num⟩, p := 432287, hp := Block36096.hp432287, r := 182405, t := 154814, hrt := by decide, hc1 := Block36096.hc1432287, hpExp := Block36096.hpExp432287, ht := by decide },
  { original := ⟨36295, by norm_num⟩, p := 432287, hp := Block36096.hp432287, r := 431130, t := 171610, hrt := by decide, hc1 := Block36096.hc1432287, hpExp := Block36096.hpExp432287, ht := by decide },
  { original := ⟨36296, by norm_num⟩, p := 432301, hp := Block36096.hp432301, r := 95525, t := 133107, hrt := by decide, hc1 := Block36096.hc1432301, hpExp := Block36096.hpExp432301, ht := by decide },
  { original := ⟨36297, by norm_num⟩, p := 432301, hp := Block36096.hp432301, r := 347137, t := 370183, hrt := by decide, hc1 := Block36096.hc1432301, hpExp := Block36096.hpExp432301, ht := by decide },
  { original := ⟨36298, by norm_num⟩, p := 432301, hp := Block36096.hp432301, r := 387408, t := 361312, hrt := by decide, hc1 := Block36096.hc1432301, hpExp := Block36096.hpExp432301, ht := by decide },
  { original := ⟨36299, by norm_num⟩, p := 432317, hp := Block36096.hp432317, r := 52270, t := 359401, hrt := by decide, hc1 := Block36096.hc1432317, hpExp := Block36096.hpExp432317, ht := by decide },
  { original := ⟨36300, by norm_num⟩, p := 432323, hp := Block36096.hp432323, r := 424846, t := 221506, hrt := by decide, hc1 := Block36096.hc1432323, hpExp := Block36096.hpExp432323, ht := by decide },
  { original := ⟨36301, by norm_num⟩, p := 432337, hp := Block36096.hp432337, r := 215374, t := 131113, hrt := by decide, hc1 := Block36096.hc1432337, hpExp := Block36096.hpExp432337, ht := by decide },
  { original := ⟨36302, by norm_num⟩, p := 432349, hp := Block36096.hp432349, r := 92972, t := 18425, hrt := by decide, hc1 := Block36096.hc1432349, hpExp := Block36096.hpExp432349, ht := by decide },
  { original := ⟨36303, by norm_num⟩, p := 432349, hp := Block36096.hp432349, r := 93507, t := 34921, hrt := by decide, hc1 := Block36096.hc1432349, hpExp := Block36096.hpExp432349, ht := by decide },
  { original := ⟨36304, by norm_num⟩, p := 432349, hp := Block36096.hp432349, r := 103251, t := 379003, hrt := by decide, hc1 := Block36096.hc1432349, hpExp := Block36096.hpExp432349, ht := by decide },
  { original := ⟨36305, by norm_num⟩, p := 432359, hp := Block36096.hp432359, r := 229868, t := 41976, hrt := by decide, hc1 := Block36096.hc1432359, hpExp := Block36096.hpExp432359, ht := by decide },
  { original := ⟨36306, by norm_num⟩, p := 432373, hp := Block36096.hp432373, r := 70800, t := 3104, hrt := by decide, hc1 := Block36096.hc1432373, hpExp := Block36096.hpExp432373, ht := by decide },
  { original := ⟨36307, by norm_num⟩, p := 432389, hp := Block36096.hp432389, r := 188717, t := 142704, hrt := by decide, hc1 := Block36096.hc1432389, hpExp := Block36096.hpExp432389, ht := by decide },
  { original := ⟨36308, by norm_num⟩, p := 432401, hp := Block36096.hp432401, r := 262688, t := 276814, hrt := by decide, hc1 := Block36096.hc1432401, hpExp := Block36096.hpExp432401, ht := by decide },
  { original := ⟨36309, by norm_num⟩, p := 432401, hp := Block36096.hp432401, r := 311425, t := 208434, hrt := by decide, hc1 := Block36096.hc1432401, hpExp := Block36096.hpExp432401, ht := by decide },
  { original := ⟨36310, by norm_num⟩, p := 432401, hp := Block36096.hp432401, r := 408128, t := 379554, hrt := by decide, hc1 := Block36096.hc1432401, hpExp := Block36096.hpExp432401, ht := by decide },
  { original := ⟨36311, by norm_num⟩, p := 432413, hp := Block36096.hp432413, r := 11992, t := 282858, hrt := by decide, hc1 := Block36096.hc1432413, hpExp := Block36096.hpExp432413, ht := by decide },
  { original := ⟨36312, by norm_num⟩, p := 432433, hp := Block36096.hp432433, r := 116470, t := 242470, hrt := by decide, hc1 := Block36096.hc1432433, hpExp := Block36096.hpExp432433, ht := by decide },
  { original := ⟨36313, by norm_num⟩, p := 432433, hp := Block36096.hp432433, r := 268098, t := 269316, hrt := by decide, hc1 := Block36096.hc1432433, hpExp := Block36096.hpExp432433, ht := by decide },
  { original := ⟨36314, by norm_num⟩, p := 432433, hp := Block36096.hp432433, r := 383156, t := 353080, hrt := by decide, hc1 := Block36096.hc1432433, hpExp := Block36096.hpExp432433, ht := by decide },
  { original := ⟨36315, by norm_num⟩, p := 432437, hp := Block36096.hp432437, r := 308012, t := 196635, hrt := by decide, hc1 := Block36096.hc1432437, hpExp := Block36096.hpExp432437, ht := by decide },
  { original := ⟨36316, by norm_num⟩, p := 432479, hp := Block36096.hp432479, r := 9431, t := 313785, hrt := by decide, hc1 := Block36096.hc1432479, hpExp := Block36096.hpExp432479, ht := by decide },
  { original := ⟨36317, by norm_num⟩, p := 432479, hp := Block36096.hp432479, r := 34827, t := 268645, hrt := by decide, hc1 := Block36096.hc1432479, hpExp := Block36096.hpExp432479, ht := by decide },
  { original := ⟨36318, by norm_num⟩, p := 432479, hp := Block36096.hp432479, r := 133287, t := 282528, hrt := by decide, hc1 := Block36096.hc1432479, hpExp := Block36096.hpExp432479, ht := by decide },
  { original := ⟨36319, by norm_num⟩, p := 432499, hp := Block36096.hp432499, r := 16670, t := 12457, hrt := by decide, hc1 := Block36096.hc1432499, hpExp := Block36096.hpExp432499, ht := by decide },
  { original := ⟨36320, by norm_num⟩, p := 432499, hp := Block36096.hp432499, r := 260536, t := 9316, hrt := by decide, hc1 := Block36096.hc1432499, hpExp := Block36096.hpExp432499, ht := by decide },
  { original := ⟨36321, by norm_num⟩, p := 432499, hp := Block36096.hp432499, r := 356046, t := 410726, hrt := by decide, hc1 := Block36096.hc1432499, hpExp := Block36096.hpExp432499, ht := by decide },
  { original := ⟨36322, by norm_num⟩, p := 432503, hp := Block36096.hp432503, r := 80091, t := 117740, hrt := by decide, hc1 := Block36096.hc1432503, hpExp := Block36096.hpExp432503, ht := by decide },
  { original := ⟨36323, by norm_num⟩, p := 432503, hp := Block36096.hp432503, r := 125191, t := 355724, hrt := by decide, hc1 := Block36096.hc1432503, hpExp := Block36096.hpExp432503, ht := by decide },
  { original := ⟨36324, by norm_num⟩, p := 432503, hp := Block36096.hp432503, r := 311665, t := 391542, hrt := by decide, hc1 := Block36096.hc1432503, hpExp := Block36096.hpExp432503, ht := by decide },
  { original := ⟨36325, by norm_num⟩, p := 432511, hp := Block36096.hp432511, r := 116028, t := 131371, hrt := by decide, hc1 := Block36096.hc1432511, hpExp := Block36096.hpExp432511, ht := by decide },
  { original := ⟨36326, by norm_num⟩, p := 432527, hp := Block36096.hp432527, r := 428358, t := 126479, hrt := by decide, hc1 := Block36096.hc1432527, hpExp := Block36096.hpExp432527, ht := by decide },
  { original := ⟨36327, by norm_num⟩, p := 432539, hp := Block36096.hp432539, r := 172487, t := 411580, hrt := by decide, hc1 := Block36096.hc1432539, hpExp := Block36096.hpExp432539, ht := by decide },
  { original := ⟨36328, by norm_num⟩, p := 432557, hp := Block36096.hp432557, r := 192938, t := 351135, hrt := by decide, hc1 := Block36096.hc1432557, hpExp := Block36096.hpExp432557, ht := by decide },
  { original := ⟨36329, by norm_num⟩, p := 432559, hp := Block36096.hp432559, r := 263253, t := 165620, hrt := by decide, hc1 := Block36096.hc1432559, hpExp := Block36096.hpExp432559, ht := by decide },
  { original := ⟨36330, by norm_num⟩, p := 432569, hp := Block36096.hp432569, r := 289457, t := 115385, hrt := by decide, hc1 := Block36096.hc1432569, hpExp := Block36096.hpExp432569, ht := by decide },
  { original := ⟨36331, by norm_num⟩, p := 432577, hp := Block36096.hp432577, r := 422733, t := 209332, hrt := by decide, hc1 := Block36096.hc1432577, hpExp := Block36096.hpExp432577, ht := by decide },
  { original := ⟨36332, by norm_num⟩, p := 432587, hp := Block36096.hp432587, r := 63293, t := 13475, hrt := by decide, hc1 := Block36096.hc1432587, hpExp := Block36096.hpExp432587, ht := by decide },
  { original := ⟨36333, by norm_num⟩, p := 432589, hp := Block36096.hp432589, r := 151894, t := 316174, hrt := by decide, hc1 := Block36096.hc1432589, hpExp := Block36096.hpExp432589, ht := by decide },
  { original := ⟨36334, by norm_num⟩, p := 432661, hp := Block36096.hp432661, r := 209571, t := 118945, hrt := by decide, hc1 := Block36096.hc1432661, hpExp := Block36096.hpExp432661, ht := by decide },
  { original := ⟨36335, by norm_num⟩, p := 432713, hp := Block36096.hp432713, r := 249027, t := 84675, hrt := by decide, hc1 := Block36096.hc1432713, hpExp := Block36096.hpExp432713, ht := by decide },
  { original := ⟨36336, by norm_num⟩, p := 432721, hp := Block36096.hp432721, r := 267369, t := 320362, hrt := by decide, hc1 := Block36096.hc1432721, hpExp := Block36096.hpExp432721, ht := by decide },
  { original := ⟨36337, by norm_num⟩, p := 432743, hp := Block36096.hp432743, r := 188114, t := 209265, hrt := by decide, hc1 := Block36096.hc1432743, hpExp := Block36096.hpExp432743, ht := by decide },
  { original := ⟨36338, by norm_num⟩, p := 432749, hp := Block36096.hp432749, r := 351054, t := 242753, hrt := by decide, hc1 := Block36096.hc1432749, hpExp := Block36096.hpExp432749, ht := by decide },
  { original := ⟨36339, by norm_num⟩, p := 432781, hp := Block36096.hp432781, r := 304688, t := 66145, hrt := by decide, hc1 := Block36096.hc1432781, hpExp := Block36096.hpExp432781, ht := by decide },
  { original := ⟨36340, by norm_num⟩, p := 432793, hp := Block36096.hp432793, r := 120090, t := 353536, hrt := by decide, hc1 := Block36096.hc1432793, hpExp := Block36096.hpExp432793, ht := by decide },
  { original := ⟨36341, by norm_num⟩, p := 432793, hp := Block36096.hp432793, r := 125418, t := 216153, hrt := by decide, hc1 := Block36096.hc1432793, hpExp := Block36096.hpExp432793, ht := by decide },
  { original := ⟨36342, by norm_num⟩, p := 432793, hp := Block36096.hp432793, r := 197979, t := 295897, hrt := by decide, hc1 := Block36096.hc1432793, hpExp := Block36096.hpExp432793, ht := by decide },
  { original := ⟨36343, by norm_num⟩, p := 432833, hp := Block36096.hp432833, r := 107035, t := 332161, hrt := by decide, hc1 := Block36096.hc1432833, hpExp := Block36096.hpExp432833, ht := by decide },
  { original := ⟨36344, by norm_num⟩, p := 432857, hp := Block36096.hp432857, r := 45640, t := 332113, hrt := by decide, hc1 := Block36096.hc1432857, hpExp := Block36096.hpExp432857, ht := by decide },
  { original := ⟨36345, by norm_num⟩, p := 432857, hp := Block36096.hp432857, r := 64315, t := 36558, hrt := by decide, hc1 := Block36096.hc1432857, hpExp := Block36096.hpExp432857, ht := by decide },
  { original := ⟨36346, by norm_num⟩, p := 432857, hp := Block36096.hp432857, r := 269599, t := 64186, hrt := by decide, hc1 := Block36096.hc1432857, hpExp := Block36096.hpExp432857, ht := by decide },
  { original := ⟨36347, by norm_num⟩, p := 432893, hp := Block36096.hp432893, r := 420784, t := 378731, hrt := by decide, hc1 := Block36096.hc1432893, hpExp := Block36096.hpExp432893, ht := by decide },
  { original := ⟨36348, by norm_num⟩, p := 432983, hp := Block36096.hp432983, r := 147025, t := 201086, hrt := by decide, hc1 := Block36096.hc1432983, hpExp := Block36096.hpExp432983, ht := by decide },
  { original := ⟨36349, by norm_num⟩, p := 432989, hp := Block36096.hp432989, r := 5815, t := 66933, hrt := by decide, hc1 := Block36096.hc1432989, hpExp := Block36096.hpExp432989, ht := by decide },
  { original := ⟨36350, by norm_num⟩, p := 433051, hp := Block36096.hp433051, r := 123059, t := 54771, hrt := by decide, hc1 := Block36096.hc1433051, hpExp := Block36096.hpExp433051, ht := by decide },
  { original := ⟨36351, by norm_num⟩, p := 433051, hp := Block36096.hp433051, r := 302013, t := 378054, hrt := by decide, hc1 := Block36096.hc1433051, hpExp := Block36096.hpExp433051, ht := by decide },
  { original := ⟨36352, by norm_num⟩, p := 433051, hp := Block36096.hp433051, r := 374626, t := 226, hrt := by decide, hc1 := Block36096.hc1433051, hpExp := Block36096.hpExp433051, ht := by decide },
  { original := ⟨36353, by norm_num⟩, p := 433061, hp := Block36096.hp433061, r := 373491, t := 61161, hrt := by decide, hc1 := Block36096.hc1433061, hpExp := Block36096.hpExp433061, ht := by decide },
  { original := ⟨36354, by norm_num⟩, p := 433073, hp := Block36096.hp433073, r := 58686, t := 19898, hrt := by decide, hc1 := Block36096.hc1433073, hpExp := Block36096.hpExp433073, ht := by decide },
  { original := ⟨36355, by norm_num⟩, p := 433079, hp := Block36096.hp433079, r := 415157, t := 348089, hrt := by decide, hc1 := Block36096.hc1433079, hpExp := Block36096.hpExp433079, ht := by decide },
  { original := ⟨36356, by norm_num⟩, p := 433117, hp := Block36096.hp433117, r := 366480, t := 448, hrt := by decide, hc1 := Block36096.hc1433117, hpExp := Block36096.hpExp433117, ht := by decide },
  { original := ⟨36357, by norm_num⟩, p := 433123, hp := Block36096.hp433123, r := 59080, t := 216323, hrt := by decide, hc1 := Block36096.hc1433123, hpExp := Block36096.hpExp433123, ht := by decide },
  { original := ⟨36358, by norm_num⟩, p := 433141, hp := Block36096.hp433141, r := 254635, t := 41751, hrt := by decide, hc1 := Block36096.hc1433141, hpExp := Block36096.hpExp433141, ht := by decide },
  { original := ⟨36359, by norm_num⟩, p := 433207, hp := Block36096.hp433207, r := 7199, t := 97807, hrt := by decide, hc1 := Block36096.hc1433207, hpExp := Block36096.hpExp433207, ht := by decide },
  { original := ⟨36360, by norm_num⟩, p := 433229, hp := Block36096.hp433229, r := 431553, t := 320184, hrt := by decide, hc1 := Block36096.hc1433229, hpExp := Block36096.hpExp433229, ht := by decide },
  { original := ⟨36361, by norm_num⟩, p := 433241, hp := Block36096.hp433241, r := 23577, t := 88653, hrt := by decide, hc1 := Block36096.hc1433241, hpExp := Block36096.hpExp433241, ht := by decide },
  { original := ⟨36362, by norm_num⟩, p := 433261, hp := Block36096.hp433261, r := 221768, t := 204741, hrt := by decide, hc1 := Block36096.hc1433261, hpExp := Block36096.hpExp433261, ht := by decide },
  { original := ⟨36363, by norm_num⟩, p := 433267, hp := Block36096.hp433267, r := 36218, t := 356511, hrt := by decide, hc1 := Block36096.hc1433267, hpExp := Block36096.hpExp433267, ht := by decide },
  { original := ⟨36364, by norm_num⟩, p := 433267, hp := Block36096.hp433267, r := 70737, t := 254890, hrt := by decide, hc1 := Block36096.hc1433267, hpExp := Block36096.hpExp433267, ht := by decide },
  { original := ⟨36365, by norm_num⟩, p := 433267, hp := Block36096.hp433267, r := 123028, t := 255133, hrt := by decide, hc1 := Block36096.hc1433267, hpExp := Block36096.hpExp433267, ht := by decide },
  { original := ⟨36366, by norm_num⟩, p := 433271, hp := Block36096.hp433271, r := 221241, t := 336440, hrt := by decide, hc1 := Block36096.hc1433271, hpExp := Block36096.hpExp433271, ht := by decide },
  { original := ⟨36367, by norm_num⟩, p := 433291, hp := Block36096.hp433291, r := 173791, t := 348675, hrt := by decide, hc1 := Block36096.hc1433291, hpExp := Block36096.hpExp433291, ht := by decide },
  { original := ⟨36368, by norm_num⟩, p := 433319, hp := Block36096.hp433319, r := 76672, t := 284476, hrt := by decide, hc1 := Block36096.hc1433319, hpExp := Block36096.hpExp433319, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime36096 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert36096 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert36096_original : CertSeq 36096 cert36096 := by intro i; fin_cases i <;> rfl

theorem cert36096_rawRoot (i : Fin 256) : rawEval (cert36096 i).p (cert36096 i).r = 0 := by
  exact cert_rawRoot (cert36096 i)

@[simp] theorem prime36096_absNorm (i : Fin 256) :
    (prime36096 i).asIdeal.absNorm = (cert36096 i).p := by
  simp [prime36096]

@[simp] theorem prime36096_inertiaDeg (i : Fin 256) :
    (prime36096 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime36096]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert36096_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert36096_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime36096_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime36096_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
