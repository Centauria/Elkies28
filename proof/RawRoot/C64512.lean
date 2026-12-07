import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block64512
theorem hp810697 : Nat.Prime 810697 := by norm_num
theorem hc1810697 : (K28Cubic.c1 : ZMod 810697) ≠ 0 := by decide
theorem hpExp810697 : ¬ 810697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 810697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp810737 : Nat.Prime 810737 := by norm_num
theorem hc1810737 : (K28Cubic.c1 : ZMod 810737) ≠ 0 := by decide
theorem hpExp810737 : ¬ 810737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 810737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp810757 : Nat.Prime 810757 := by norm_num
theorem hc1810757 : (K28Cubic.c1 : ZMod 810757) ≠ 0 := by decide
theorem hpExp810757 : ¬ 810757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 810757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp810763 : Nat.Prime 810763 := by norm_num
theorem hc1810763 : (K28Cubic.c1 : ZMod 810763) ≠ 0 := by decide
theorem hpExp810763 : ¬ 810763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 810763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp810809 : Nat.Prime 810809 := by norm_num
theorem hc1810809 : (K28Cubic.c1 : ZMod 810809) ≠ 0 := by decide
theorem hpExp810809 : ¬ 810809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 810809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp810853 : Nat.Prime 810853 := by norm_num
theorem hc1810853 : (K28Cubic.c1 : ZMod 810853) ≠ 0 := by decide
theorem hpExp810853 : ¬ 810853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 810853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp810871 : Nat.Prime 810871 := by norm_num
theorem hc1810871 : (K28Cubic.c1 : ZMod 810871) ≠ 0 := by decide
theorem hpExp810871 : ¬ 810871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 810871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp810881 : Nat.Prime 810881 := by norm_num
theorem hc1810881 : (K28Cubic.c1 : ZMod 810881) ≠ 0 := by decide
theorem hpExp810881 : ¬ 810881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 810881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp810907 : Nat.Prime 810907 := by norm_num
theorem hc1810907 : (K28Cubic.c1 : ZMod 810907) ≠ 0 := by decide
theorem hpExp810907 : ¬ 810907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 810907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp810941 : Nat.Prime 810941 := by norm_num
theorem hc1810941 : (K28Cubic.c1 : ZMod 810941) ≠ 0 := by decide
theorem hpExp810941 : ¬ 810941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 810941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp810949 : Nat.Prime 810949 := by norm_num
theorem hc1810949 : (K28Cubic.c1 : ZMod 810949) ≠ 0 := by decide
theorem hpExp810949 : ¬ 810949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 810949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp810961 : Nat.Prime 810961 := by norm_num
theorem hc1810961 : (K28Cubic.c1 : ZMod 810961) ≠ 0 := by decide
theorem hpExp810961 : ¬ 810961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 810961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp810967 : Nat.Prime 810967 := by norm_num
theorem hc1810967 : (K28Cubic.c1 : ZMod 810967) ≠ 0 := by decide
theorem hpExp810967 : ¬ 810967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 810967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp810973 : Nat.Prime 810973 := by norm_num
theorem hc1810973 : (K28Cubic.c1 : ZMod 810973) ≠ 0 := by decide
theorem hpExp810973 : ¬ 810973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 810973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp811037 : Nat.Prime 811037 := by norm_num
theorem hc1811037 : (K28Cubic.c1 : ZMod 811037) ≠ 0 := by decide
theorem hpExp811037 : ¬ 811037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 811037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp811067 : Nat.Prime 811067 := by norm_num
theorem hc1811067 : (K28Cubic.c1 : ZMod 811067) ≠ 0 := by decide
theorem hpExp811067 : ¬ 811067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 811067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp811081 : Nat.Prime 811081 := by norm_num
theorem hc1811081 : (K28Cubic.c1 : ZMod 811081) ≠ 0 := by decide
theorem hpExp811081 : ¬ 811081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 811081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp811099 : Nat.Prime 811099 := by norm_num
theorem hc1811099 : (K28Cubic.c1 : ZMod 811099) ≠ 0 := by decide
theorem hpExp811099 : ¬ 811099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 811099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp811123 : Nat.Prime 811123 := by norm_num
theorem hc1811123 : (K28Cubic.c1 : ZMod 811123) ≠ 0 := by decide
theorem hpExp811123 : ¬ 811123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 811123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp811127 : Nat.Prime 811127 := by norm_num
theorem hc1811127 : (K28Cubic.c1 : ZMod 811127) ≠ 0 := by decide
theorem hpExp811127 : ¬ 811127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 811127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp811147 : Nat.Prime 811147 := by norm_num
theorem hc1811147 : (K28Cubic.c1 : ZMod 811147) ≠ 0 := by decide
theorem hpExp811147 : ¬ 811147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 811147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp811163 : Nat.Prime 811163 := by norm_num
theorem hc1811163 : (K28Cubic.c1 : ZMod 811163) ≠ 0 := by decide
theorem hpExp811163 : ¬ 811163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 811163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp811183 : Nat.Prime 811183 := by norm_num
theorem hc1811183 : (K28Cubic.c1 : ZMod 811183) ≠ 0 := by decide
theorem hpExp811183 : ¬ 811183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 811183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp811193 : Nat.Prime 811193 := by norm_num
theorem hc1811193 : (K28Cubic.c1 : ZMod 811193) ≠ 0 := by decide
theorem hpExp811193 : ¬ 811193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 811193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp811199 : Nat.Prime 811199 := by norm_num
theorem hc1811199 : (K28Cubic.c1 : ZMod 811199) ≠ 0 := by decide
theorem hpExp811199 : ¬ 811199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 811199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp811241 : Nat.Prime 811241 := by norm_num
theorem hc1811241 : (K28Cubic.c1 : ZMod 811241) ≠ 0 := by decide
theorem hpExp811241 : ¬ 811241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 811241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp811253 : Nat.Prime 811253 := by norm_num
theorem hc1811253 : (K28Cubic.c1 : ZMod 811253) ≠ 0 := by decide
theorem hpExp811253 : ¬ 811253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 811253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp811273 : Nat.Prime 811273 := by norm_num
theorem hc1811273 : (K28Cubic.c1 : ZMod 811273) ≠ 0 := by decide
theorem hpExp811273 : ¬ 811273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 811273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp811277 : Nat.Prime 811277 := by norm_num
theorem hc1811277 : (K28Cubic.c1 : ZMod 811277) ≠ 0 := by decide
theorem hpExp811277 : ¬ 811277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 811277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp811289 : Nat.Prime 811289 := by norm_num
theorem hc1811289 : (K28Cubic.c1 : ZMod 811289) ≠ 0 := by decide
theorem hpExp811289 : ¬ 811289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 811289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp811297 : Nat.Prime 811297 := by norm_num
theorem hc1811297 : (K28Cubic.c1 : ZMod 811297) ≠ 0 := by decide
theorem hpExp811297 : ¬ 811297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 811297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp811351 : Nat.Prime 811351 := by norm_num
theorem hc1811351 : (K28Cubic.c1 : ZMod 811351) ≠ 0 := by decide
theorem hpExp811351 : ¬ 811351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 811351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp811411 : Nat.Prime 811411 := by norm_num
theorem hc1811411 : (K28Cubic.c1 : ZMod 811411) ≠ 0 := by decide
theorem hpExp811411 : ¬ 811411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 811411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp811429 : Nat.Prime 811429 := by norm_num
theorem hc1811429 : (K28Cubic.c1 : ZMod 811429) ≠ 0 := by decide
theorem hpExp811429 : ¬ 811429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 811429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp811441 : Nat.Prime 811441 := by norm_num
theorem hc1811441 : (K28Cubic.c1 : ZMod 811441) ≠ 0 := by decide
theorem hpExp811441 : ¬ 811441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 811441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp811469 : Nat.Prime 811469 := by norm_num
theorem hc1811469 : (K28Cubic.c1 : ZMod 811469) ≠ 0 := by decide
theorem hpExp811469 : ¬ 811469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 811469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp811493 : Nat.Prime 811493 := by norm_num
theorem hc1811493 : (K28Cubic.c1 : ZMod 811493) ≠ 0 := by decide
theorem hpExp811493 : ¬ 811493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 811493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp811501 : Nat.Prime 811501 := by norm_num
theorem hc1811501 : (K28Cubic.c1 : ZMod 811501) ≠ 0 := by decide
theorem hpExp811501 : ¬ 811501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 811501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp811519 : Nat.Prime 811519 := by norm_num
theorem hc1811519 : (K28Cubic.c1 : ZMod 811519) ≠ 0 := by decide
theorem hpExp811519 : ¬ 811519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 811519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp811553 : Nat.Prime 811553 := by norm_num
theorem hc1811553 : (K28Cubic.c1 : ZMod 811553) ≠ 0 := by decide
theorem hpExp811553 : ¬ 811553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 811553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp811607 : Nat.Prime 811607 := by norm_num
theorem hc1811607 : (K28Cubic.c1 : ZMod 811607) ≠ 0 := by decide
theorem hpExp811607 : ¬ 811607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 811607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp811619 : Nat.Prime 811619 := by norm_num
theorem hc1811619 : (K28Cubic.c1 : ZMod 811619) ≠ 0 := by decide
theorem hpExp811619 : ¬ 811619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 811619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp811627 : Nat.Prime 811627 := by norm_num
theorem hc1811627 : (K28Cubic.c1 : ZMod 811627) ≠ 0 := by decide
theorem hpExp811627 : ¬ 811627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 811627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp811667 : Nat.Prime 811667 := by norm_num
theorem hc1811667 : (K28Cubic.c1 : ZMod 811667) ≠ 0 := by decide
theorem hpExp811667 : ¬ 811667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 811667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp811691 : Nat.Prime 811691 := by norm_num
theorem hc1811691 : (K28Cubic.c1 : ZMod 811691) ≠ 0 := by decide
theorem hpExp811691 : ¬ 811691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 811691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp811697 : Nat.Prime 811697 := by norm_num
theorem hc1811697 : (K28Cubic.c1 : ZMod 811697) ≠ 0 := by decide
theorem hpExp811697 : ¬ 811697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 811697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp811703 : Nat.Prime 811703 := by norm_num
theorem hc1811703 : (K28Cubic.c1 : ZMod 811703) ≠ 0 := by decide
theorem hpExp811703 : ¬ 811703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 811703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp811747 : Nat.Prime 811747 := by norm_num
theorem hc1811747 : (K28Cubic.c1 : ZMod 811747) ≠ 0 := by decide
theorem hpExp811747 : ¬ 811747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 811747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp811753 : Nat.Prime 811753 := by norm_num
theorem hc1811753 : (K28Cubic.c1 : ZMod 811753) ≠ 0 := by decide
theorem hpExp811753 : ¬ 811753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 811753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp811763 : Nat.Prime 811763 := by norm_num
theorem hc1811763 : (K28Cubic.c1 : ZMod 811763) ≠ 0 := by decide
theorem hpExp811763 : ¬ 811763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 811763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp811799 : Nat.Prime 811799 := by norm_num
theorem hc1811799 : (K28Cubic.c1 : ZMod 811799) ≠ 0 := by decide
theorem hpExp811799 : ¬ 811799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 811799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp811819 : Nat.Prime 811819 := by norm_num
theorem hc1811819 : (K28Cubic.c1 : ZMod 811819) ≠ 0 := by decide
theorem hpExp811819 : ¬ 811819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 811819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp811861 : Nat.Prime 811861 := by norm_num
theorem hc1811861 : (K28Cubic.c1 : ZMod 811861) ≠ 0 := by decide
theorem hpExp811861 : ¬ 811861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 811861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp811931 : Nat.Prime 811931 := by norm_num
theorem hc1811931 : (K28Cubic.c1 : ZMod 811931) ≠ 0 := by decide
theorem hpExp811931 : ¬ 811931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 811931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp811957 : Nat.Prime 811957 := by norm_num
theorem hc1811957 : (K28Cubic.c1 : ZMod 811957) ≠ 0 := by decide
theorem hpExp811957 : ¬ 811957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 811957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp811961 : Nat.Prime 811961 := by norm_num
theorem hc1811961 : (K28Cubic.c1 : ZMod 811961) ≠ 0 := by decide
theorem hpExp811961 : ¬ 811961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 811961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp811981 : Nat.Prime 811981 := by norm_num
theorem hc1811981 : (K28Cubic.c1 : ZMod 811981) ≠ 0 := by decide
theorem hpExp811981 : ¬ 811981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 811981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp811997 : Nat.Prime 811997 := by norm_num
theorem hc1811997 : (K28Cubic.c1 : ZMod 811997) ≠ 0 := by decide
theorem hpExp811997 : ¬ 811997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 811997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp812011 : Nat.Prime 812011 := by norm_num
theorem hc1812011 : (K28Cubic.c1 : ZMod 812011) ≠ 0 := by decide
theorem hpExp812011 : ¬ 812011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 812011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp812033 : Nat.Prime 812033 := by norm_num
theorem hc1812033 : (K28Cubic.c1 : ZMod 812033) ≠ 0 := by decide
theorem hpExp812033 : ¬ 812033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 812033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp812051 : Nat.Prime 812051 := by norm_num
theorem hc1812051 : (K28Cubic.c1 : ZMod 812051) ≠ 0 := by decide
theorem hpExp812051 : ¬ 812051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 812051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp812057 : Nat.Prime 812057 := by norm_num
theorem hc1812057 : (K28Cubic.c1 : ZMod 812057) ≠ 0 := by decide
theorem hpExp812057 : ¬ 812057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 812057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp812129 : Nat.Prime 812129 := by norm_num
theorem hc1812129 : (K28Cubic.c1 : ZMod 812129) ≠ 0 := by decide
theorem hpExp812129 : ¬ 812129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 812129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp812167 : Nat.Prime 812167 := by norm_num
theorem hc1812167 : (K28Cubic.c1 : ZMod 812167) ≠ 0 := by decide
theorem hpExp812167 : ¬ 812167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 812167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp812173 : Nat.Prime 812173 := by norm_num
theorem hc1812173 : (K28Cubic.c1 : ZMod 812173) ≠ 0 := by decide
theorem hpExp812173 : ¬ 812173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 812173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp812179 : Nat.Prime 812179 := by norm_num
theorem hc1812179 : (K28Cubic.c1 : ZMod 812179) ≠ 0 := by decide
theorem hpExp812179 : ¬ 812179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 812179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp812183 : Nat.Prime 812183 := by norm_num
theorem hc1812183 : (K28Cubic.c1 : ZMod 812183) ≠ 0 := by decide
theorem hpExp812183 : ¬ 812183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 812183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp812233 : Nat.Prime 812233 := by norm_num
theorem hc1812233 : (K28Cubic.c1 : ZMod 812233) ≠ 0 := by decide
theorem hpExp812233 : ¬ 812233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 812233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp812257 : Nat.Prime 812257 := by norm_num
theorem hc1812257 : (K28Cubic.c1 : ZMod 812257) ≠ 0 := by decide
theorem hpExp812257 : ¬ 812257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 812257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp812267 : Nat.Prime 812267 := by norm_num
theorem hc1812267 : (K28Cubic.c1 : ZMod 812267) ≠ 0 := by decide
theorem hpExp812267 : ¬ 812267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 812267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp812281 : Nat.Prime 812281 := by norm_num
theorem hc1812281 : (K28Cubic.c1 : ZMod 812281) ≠ 0 := by decide
theorem hpExp812281 : ¬ 812281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 812281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp812297 : Nat.Prime 812297 := by norm_num
theorem hc1812297 : (K28Cubic.c1 : ZMod 812297) ≠ 0 := by decide
theorem hpExp812297 : ¬ 812297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 812297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp812299 : Nat.Prime 812299 := by norm_num
theorem hc1812299 : (K28Cubic.c1 : ZMod 812299) ≠ 0 := by decide
theorem hpExp812299 : ¬ 812299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 812299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp812309 : Nat.Prime 812309 := by norm_num
theorem hc1812309 : (K28Cubic.c1 : ZMod 812309) ≠ 0 := by decide
theorem hpExp812309 : ¬ 812309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 812309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp812341 : Nat.Prime 812341 := by norm_num
theorem hc1812341 : (K28Cubic.c1 : ZMod 812341) ≠ 0 := by decide
theorem hpExp812341 : ¬ 812341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 812341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp812351 : Nat.Prime 812351 := by norm_num
theorem hc1812351 : (K28Cubic.c1 : ZMod 812351) ≠ 0 := by decide
theorem hpExp812351 : ¬ 812351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 812351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp812353 : Nat.Prime 812353 := by norm_num
theorem hc1812353 : (K28Cubic.c1 : ZMod 812353) ≠ 0 := by decide
theorem hpExp812353 : ¬ 812353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 812353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp812359 : Nat.Prime 812359 := by norm_num
theorem hc1812359 : (K28Cubic.c1 : ZMod 812359) ≠ 0 := by decide
theorem hpExp812359 : ¬ 812359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 812359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp812363 : Nat.Prime 812363 := by norm_num
theorem hc1812363 : (K28Cubic.c1 : ZMod 812363) ≠ 0 := by decide
theorem hpExp812363 : ¬ 812363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 812363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp812387 : Nat.Prime 812387 := by norm_num
theorem hc1812387 : (K28Cubic.c1 : ZMod 812387) ≠ 0 := by decide
theorem hpExp812387 : ¬ 812387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 812387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp812401 : Nat.Prime 812401 := by norm_num
theorem hc1812401 : (K28Cubic.c1 : ZMod 812401) ≠ 0 := by decide
theorem hpExp812401 : ¬ 812401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 812401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp812431 : Nat.Prime 812431 := by norm_num
theorem hc1812431 : (K28Cubic.c1 : ZMod 812431) ≠ 0 := by decide
theorem hpExp812431 : ¬ 812431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 812431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp812467 : Nat.Prime 812467 := by norm_num
theorem hc1812467 : (K28Cubic.c1 : ZMod 812467) ≠ 0 := by decide
theorem hpExp812467 : ¬ 812467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 812467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp812473 : Nat.Prime 812473 := by norm_num
theorem hc1812473 : (K28Cubic.c1 : ZMod 812473) ≠ 0 := by decide
theorem hpExp812473 : ¬ 812473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 812473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp812501 : Nat.Prime 812501 := by norm_num
theorem hc1812501 : (K28Cubic.c1 : ZMod 812501) ≠ 0 := by decide
theorem hpExp812501 : ¬ 812501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 812501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp812503 : Nat.Prime 812503 := by norm_num
theorem hc1812503 : (K28Cubic.c1 : ZMod 812503) ≠ 0 := by decide
theorem hpExp812503 : ¬ 812503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 812503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp812519 : Nat.Prime 812519 := by norm_num
theorem hc1812519 : (K28Cubic.c1 : ZMod 812519) ≠ 0 := by decide
theorem hpExp812519 : ¬ 812519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 812519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp812599 : Nat.Prime 812599 := by norm_num
theorem hc1812599 : (K28Cubic.c1 : ZMod 812599) ≠ 0 := by decide
theorem hpExp812599 : ¬ 812599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 812599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp812633 : Nat.Prime 812633 := by norm_num
theorem hc1812633 : (K28Cubic.c1 : ZMod 812633) ≠ 0 := by decide
theorem hpExp812633 : ¬ 812633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 812633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp812671 : Nat.Prime 812671 := by norm_num
theorem hc1812671 : (K28Cubic.c1 : ZMod 812671) ≠ 0 := by decide
theorem hpExp812671 : ¬ 812671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 812671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp812681 : Nat.Prime 812681 := by norm_num
theorem hc1812681 : (K28Cubic.c1 : ZMod 812681) ≠ 0 := by decide
theorem hpExp812681 : ¬ 812681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 812681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp812689 : Nat.Prime 812689 := by norm_num
theorem hc1812689 : (K28Cubic.c1 : ZMod 812689) ≠ 0 := by decide
theorem hpExp812689 : ¬ 812689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 812689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp812699 : Nat.Prime 812699 := by norm_num
theorem hc1812699 : (K28Cubic.c1 : ZMod 812699) ≠ 0 := by decide
theorem hpExp812699 : ¬ 812699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 812699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp812701 : Nat.Prime 812701 := by norm_num
theorem hc1812701 : (K28Cubic.c1 : ZMod 812701) ≠ 0 := by decide
theorem hpExp812701 : ¬ 812701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 812701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp812711 : Nat.Prime 812711 := by norm_num
theorem hc1812711 : (K28Cubic.c1 : ZMod 812711) ≠ 0 := by decide
theorem hpExp812711 : ¬ 812711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 812711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp812717 : Nat.Prime 812717 := by norm_num
theorem hc1812717 : (K28Cubic.c1 : ZMod 812717) ≠ 0 := by decide
theorem hpExp812717 : ¬ 812717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 812717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp812731 : Nat.Prime 812731 := by norm_num
theorem hc1812731 : (K28Cubic.c1 : ZMod 812731) ≠ 0 := by decide
theorem hpExp812731 : ¬ 812731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 812731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp812759 : Nat.Prime 812759 := by norm_num
theorem hc1812759 : (K28Cubic.c1 : ZMod 812759) ≠ 0 := by decide
theorem hpExp812759 : ¬ 812759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 812759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp812807 : Nat.Prime 812807 := by norm_num
theorem hc1812807 : (K28Cubic.c1 : ZMod 812807) ≠ 0 := by decide
theorem hpExp812807 : ¬ 812807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 812807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp812869 : Nat.Prime 812869 := by norm_num
theorem hc1812869 : (K28Cubic.c1 : ZMod 812869) ≠ 0 := by decide
theorem hpExp812869 : ¬ 812869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 812869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp812921 : Nat.Prime 812921 := by norm_num
theorem hc1812921 : (K28Cubic.c1 : ZMod 812921) ≠ 0 := by decide
theorem hpExp812921 : ¬ 812921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 812921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp812939 : Nat.Prime 812939 := by norm_num
theorem hc1812939 : (K28Cubic.c1 : ZMod 812939) ≠ 0 := by decide
theorem hpExp812939 : ¬ 812939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 812939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp812963 : Nat.Prime 812963 := by norm_num
theorem hc1812963 : (K28Cubic.c1 : ZMod 812963) ≠ 0 := by decide
theorem hpExp812963 : ¬ 812963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 812963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp812969 : Nat.Prime 812969 := by norm_num
theorem hc1812969 : (K28Cubic.c1 : ZMod 812969) ≠ 0 := by decide
theorem hpExp812969 : ¬ 812969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 812969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp813023 : Nat.Prime 813023 := by norm_num
theorem hc1813023 : (K28Cubic.c1 : ZMod 813023) ≠ 0 := by decide
theorem hpExp813023 : ¬ 813023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 813023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp813041 : Nat.Prime 813041 := by norm_num
theorem hc1813041 : (K28Cubic.c1 : ZMod 813041) ≠ 0 := by decide
theorem hpExp813041 : ¬ 813041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 813041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp813049 : Nat.Prime 813049 := by norm_num
theorem hc1813049 : (K28Cubic.c1 : ZMod 813049) ≠ 0 := by decide
theorem hpExp813049 : ¬ 813049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 813049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp813083 : Nat.Prime 813083 := by norm_num
theorem hc1813083 : (K28Cubic.c1 : ZMod 813083) ≠ 0 := by decide
theorem hpExp813083 : ¬ 813083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 813083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp813091 : Nat.Prime 813091 := by norm_num
theorem hc1813091 : (K28Cubic.c1 : ZMod 813091) ≠ 0 := by decide
theorem hpExp813091 : ¬ 813091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 813091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp813097 : Nat.Prime 813097 := by norm_num
theorem hc1813097 : (K28Cubic.c1 : ZMod 813097) ≠ 0 := by decide
theorem hpExp813097 : ¬ 813097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 813097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp813107 : Nat.Prime 813107 := by norm_num
theorem hc1813107 : (K28Cubic.c1 : ZMod 813107) ≠ 0 := by decide
theorem hpExp813107 : ¬ 813107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 813107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp813157 : Nat.Prime 813157 := by norm_num
theorem hc1813157 : (K28Cubic.c1 : ZMod 813157) ≠ 0 := by decide
theorem hpExp813157 : ¬ 813157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 813157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp813199 : Nat.Prime 813199 := by norm_num
theorem hc1813199 : (K28Cubic.c1 : ZMod 813199) ≠ 0 := by decide
theorem hpExp813199 : ¬ 813199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 813199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp813203 : Nat.Prime 813203 := by norm_num
theorem hc1813203 : (K28Cubic.c1 : ZMod 813203) ≠ 0 := by decide
theorem hpExp813203 : ¬ 813203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 813203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp813209 : Nat.Prime 813209 := by norm_num
theorem hc1813209 : (K28Cubic.c1 : ZMod 813209) ≠ 0 := by decide
theorem hpExp813209 : ¬ 813209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 813209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp813221 : Nat.Prime 813221 := by norm_num
theorem hc1813221 : (K28Cubic.c1 : ZMod 813221) ≠ 0 := by decide
theorem hpExp813221 : ¬ 813221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 813221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp813251 : Nat.Prime 813251 := by norm_num
theorem hc1813251 : (K28Cubic.c1 : ZMod 813251) ≠ 0 := by decide
theorem hpExp813251 : ¬ 813251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 813251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp813269 : Nat.Prime 813269 := by norm_num
theorem hc1813269 : (K28Cubic.c1 : ZMod 813269) ≠ 0 := by decide
theorem hpExp813269 : ¬ 813269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 813269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp813277 : Nat.Prime 813277 := by norm_num
theorem hc1813277 : (K28Cubic.c1 : ZMod 813277) ≠ 0 := by decide
theorem hpExp813277 : ¬ 813277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 813277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp813283 : Nat.Prime 813283 := by norm_num
theorem hc1813283 : (K28Cubic.c1 : ZMod 813283) ≠ 0 := by decide
theorem hpExp813283 : ¬ 813283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 813283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp813287 : Nat.Prime 813287 := by norm_num
theorem hc1813287 : (K28Cubic.c1 : ZMod 813287) ≠ 0 := by decide
theorem hpExp813287 : ¬ 813287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 813287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp813367 : Nat.Prime 813367 := by norm_num
theorem hc1813367 : (K28Cubic.c1 : ZMod 813367) ≠ 0 := by decide
theorem hpExp813367 : ¬ 813367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 813367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp813383 : Nat.Prime 813383 := by norm_num
theorem hc1813383 : (K28Cubic.c1 : ZMod 813383) ≠ 0 := by decide
theorem hpExp813383 : ¬ 813383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 813383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp813401 : Nat.Prime 813401 := by norm_num
theorem hc1813401 : (K28Cubic.c1 : ZMod 813401) ≠ 0 := by decide
theorem hpExp813401 : ¬ 813401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 813401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp813419 : Nat.Prime 813419 := by norm_num
theorem hc1813419 : (K28Cubic.c1 : ZMod 813419) ≠ 0 := by decide
theorem hpExp813419 : ¬ 813419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 813419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp813443 : Nat.Prime 813443 := by norm_num
theorem hc1813443 : (K28Cubic.c1 : ZMod 813443) ≠ 0 := by decide
theorem hpExp813443 : ¬ 813443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 813443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp813493 : Nat.Prime 813493 := by norm_num
theorem hc1813493 : (K28Cubic.c1 : ZMod 813493) ≠ 0 := by decide
theorem hpExp813493 : ¬ 813493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 813493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp813503 : Nat.Prime 813503 := by norm_num
theorem hc1813503 : (K28Cubic.c1 : ZMod 813503) ≠ 0 := by decide
theorem hpExp813503 : ¬ 813503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 813503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp813541 : Nat.Prime 813541 := by norm_num
theorem hc1813541 : (K28Cubic.c1 : ZMod 813541) ≠ 0 := by decide
theorem hpExp813541 : ¬ 813541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 813541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp813583 : Nat.Prime 813583 := by norm_num
theorem hc1813583 : (K28Cubic.c1 : ZMod 813583) ≠ 0 := by decide
theorem hpExp813583 : ¬ 813583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 813583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp813601 : Nat.Prime 813601 := by norm_num
theorem hc1813601 : (K28Cubic.c1 : ZMod 813601) ≠ 0 := by decide
theorem hpExp813601 : ¬ 813601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 813601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp813623 : Nat.Prime 813623 := by norm_num
theorem hc1813623 : (K28Cubic.c1 : ZMod 813623) ≠ 0 := by decide
theorem hpExp813623 : ¬ 813623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 813623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp813647 : Nat.Prime 813647 := by norm_num
theorem hc1813647 : (K28Cubic.c1 : ZMod 813647) ≠ 0 := by decide
theorem hpExp813647 : ¬ 813647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 813647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp813677 : Nat.Prime 813677 := by norm_num
theorem hc1813677 : (K28Cubic.c1 : ZMod 813677) ≠ 0 := by decide
theorem hpExp813677 : ¬ 813677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 813677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp813697 : Nat.Prime 813697 := by norm_num
theorem hc1813697 : (K28Cubic.c1 : ZMod 813697) ≠ 0 := by decide
theorem hpExp813697 : ¬ 813697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 813697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp813707 : Nat.Prime 813707 := by norm_num
theorem hc1813707 : (K28Cubic.c1 : ZMod 813707) ≠ 0 := by decide
theorem hpExp813707 : ¬ 813707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 813707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp813721 : Nat.Prime 813721 := by norm_num
theorem hc1813721 : (K28Cubic.c1 : ZMod 813721) ≠ 0 := by decide
theorem hpExp813721 : ¬ 813721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 813721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp813797 : Nat.Prime 813797 := by norm_num
theorem hc1813797 : (K28Cubic.c1 : ZMod 813797) ≠ 0 := by decide
theorem hpExp813797 : ¬ 813797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 813797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp813811 : Nat.Prime 813811 := by norm_num
theorem hc1813811 : (K28Cubic.c1 : ZMod 813811) ≠ 0 := by decide
theorem hpExp813811 : ¬ 813811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 813811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp813817 : Nat.Prime 813817 := by norm_num
theorem hc1813817 : (K28Cubic.c1 : ZMod 813817) ≠ 0 := by decide
theorem hpExp813817 : ¬ 813817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 813817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp813829 : Nat.Prime 813829 := by norm_num
theorem hc1813829 : (K28Cubic.c1 : ZMod 813829) ≠ 0 := by decide
theorem hpExp813829 : ¬ 813829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 813829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp813833 : Nat.Prime 813833 := by norm_num
theorem hc1813833 : (K28Cubic.c1 : ZMod 813833) ≠ 0 := by decide
theorem hpExp813833 : ¬ 813833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 813833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp813847 : Nat.Prime 813847 := by norm_num
theorem hc1813847 : (K28Cubic.c1 : ZMod 813847) ≠ 0 := by decide
theorem hpExp813847 : ¬ 813847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 813847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp813863 : Nat.Prime 813863 := by norm_num
theorem hc1813863 : (K28Cubic.c1 : ZMod 813863) ≠ 0 := by decide
theorem hpExp813863 : ¬ 813863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 813863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp813871 : Nat.Prime 813871 := by norm_num
theorem hc1813871 : (K28Cubic.c1 : ZMod 813871) ≠ 0 := by decide
theorem hpExp813871 : ¬ 813871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 813871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp813907 : Nat.Prime 813907 := by norm_num
theorem hc1813907 : (K28Cubic.c1 : ZMod 813907) ≠ 0 := by decide
theorem hpExp813907 : ¬ 813907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 813907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp813931 : Nat.Prime 813931 := by norm_num
theorem hc1813931 : (K28Cubic.c1 : ZMod 813931) ≠ 0 := by decide
theorem hpExp813931 : ¬ 813931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 813931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp813991 : Nat.Prime 813991 := by norm_num
theorem hc1813991 : (K28Cubic.c1 : ZMod 813991) ≠ 0 := by decide
theorem hpExp813991 : ¬ 813991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 813991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp813997 : Nat.Prime 813997 := by norm_num
theorem hc1813997 : (K28Cubic.c1 : ZMod 813997) ≠ 0 := by decide
theorem hpExp813997 : ¬ 813997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 813997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp814007 : Nat.Prime 814007 := by norm_num
theorem hc1814007 : (K28Cubic.c1 : ZMod 814007) ≠ 0 := by decide
theorem hpExp814007 : ¬ 814007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 814007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp814013 : Nat.Prime 814013 := by norm_num
theorem hc1814013 : (K28Cubic.c1 : ZMod 814013) ≠ 0 := by decide
theorem hpExp814013 : ¬ 814013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 814013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp814019 : Nat.Prime 814019 := by norm_num
theorem hc1814019 : (K28Cubic.c1 : ZMod 814019) ≠ 0 := by decide
theorem hpExp814019 : ¬ 814019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 814019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp814031 : Nat.Prime 814031 := by norm_num
theorem hc1814031 : (K28Cubic.c1 : ZMod 814031) ≠ 0 := by decide
theorem hpExp814031 : ¬ 814031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 814031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp814043 : Nat.Prime 814043 := by norm_num
theorem hc1814043 : (K28Cubic.c1 : ZMod 814043) ≠ 0 := by decide
theorem hpExp814043 : ¬ 814043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 814043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp814049 : Nat.Prime 814049 := by norm_num
theorem hc1814049 : (K28Cubic.c1 : ZMod 814049) ≠ 0 := by decide
theorem hpExp814049 : ¬ 814049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 814049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp814061 : Nat.Prime 814061 := by norm_num
theorem hc1814061 : (K28Cubic.c1 : ZMod 814061) ≠ 0 := by decide
theorem hpExp814061 : ¬ 814061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 814061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp814067 : Nat.Prime 814067 := by norm_num
theorem hc1814067 : (K28Cubic.c1 : ZMod 814067) ≠ 0 := by decide
theorem hpExp814067 : ¬ 814067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 814067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp814069 : Nat.Prime 814069 := by norm_num
theorem hc1814069 : (K28Cubic.c1 : ZMod 814069) ≠ 0 := by decide
theorem hpExp814069 : ¬ 814069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 814069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp814097 : Nat.Prime 814097 := by norm_num
theorem hc1814097 : (K28Cubic.c1 : ZMod 814097) ≠ 0 := by decide
theorem hpExp814097 : ¬ 814097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 814097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp814127 : Nat.Prime 814127 := by norm_num
theorem hc1814127 : (K28Cubic.c1 : ZMod 814127) ≠ 0 := by decide
theorem hpExp814127 : ¬ 814127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 814127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp814199 : Nat.Prime 814199 := by norm_num
theorem hc1814199 : (K28Cubic.c1 : ZMod 814199) ≠ 0 := by decide
theorem hpExp814199 : ¬ 814199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 814199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp814211 : Nat.Prime 814211 := by norm_num
theorem hc1814211 : (K28Cubic.c1 : ZMod 814211) ≠ 0 := by decide
theorem hpExp814211 : ¬ 814211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 814211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp814213 : Nat.Prime 814213 := by norm_num
theorem hc1814213 : (K28Cubic.c1 : ZMod 814213) ≠ 0 := by decide
theorem hpExp814213 : ¬ 814213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 814213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp814237 : Nat.Prime 814237 := by norm_num
theorem hc1814237 : (K28Cubic.c1 : ZMod 814237) ≠ 0 := by decide
theorem hpExp814237 : ¬ 814237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 814237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp814241 : Nat.Prime 814241 := by norm_num
theorem hc1814241 : (K28Cubic.c1 : ZMod 814241) ≠ 0 := by decide
theorem hpExp814241 : ¬ 814241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 814241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp814279 : Nat.Prime 814279 := by norm_num
theorem hc1814279 : (K28Cubic.c1 : ZMod 814279) ≠ 0 := by decide
theorem hpExp814279 : ¬ 814279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 814279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp814309 : Nat.Prime 814309 := by norm_num
theorem hc1814309 : (K28Cubic.c1 : ZMod 814309) ≠ 0 := by decide
theorem hpExp814309 : ¬ 814309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 814309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp814337 : Nat.Prime 814337 := by norm_num
theorem hc1814337 : (K28Cubic.c1 : ZMod 814337) ≠ 0 := by decide
theorem hpExp814337 : ¬ 814337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 814337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp814367 : Nat.Prime 814367 := by norm_num
theorem hc1814367 : (K28Cubic.c1 : ZMod 814367) ≠ 0 := by decide
theorem hpExp814367 : ¬ 814367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 814367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp814399 : Nat.Prime 814399 := by norm_num
theorem hc1814399 : (K28Cubic.c1 : ZMod 814399) ≠ 0 := by decide
theorem hpExp814399 : ¬ 814399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 814399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp814403 : Nat.Prime 814403 := by norm_num
theorem hc1814403 : (K28Cubic.c1 : ZMod 814403) ≠ 0 := by decide
theorem hpExp814403 : ¬ 814403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 814403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp814423 : Nat.Prime 814423 := by norm_num
theorem hc1814423 : (K28Cubic.c1 : ZMod 814423) ≠ 0 := by decide
theorem hpExp814423 : ¬ 814423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 814423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp814447 : Nat.Prime 814447 := by norm_num
theorem hc1814447 : (K28Cubic.c1 : ZMod 814447) ≠ 0 := by decide
theorem hpExp814447 : ¬ 814447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 814447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp814477 : Nat.Prime 814477 := by norm_num
theorem hc1814477 : (K28Cubic.c1 : ZMod 814477) ≠ 0 := by decide
theorem hpExp814477 : ¬ 814477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 814477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp814493 : Nat.Prime 814493 := by norm_num
theorem hc1814493 : (K28Cubic.c1 : ZMod 814493) ≠ 0 := by decide
theorem hpExp814493 : ¬ 814493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 814493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp814531 : Nat.Prime 814531 := by norm_num
theorem hc1814531 : (K28Cubic.c1 : ZMod 814531) ≠ 0 := by decide
theorem hpExp814531 : ¬ 814531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 814531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp814537 : Nat.Prime 814537 := by norm_num
theorem hc1814537 : (K28Cubic.c1 : ZMod 814537) ≠ 0 := by decide
theorem hpExp814537 : ¬ 814537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 814537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp814559 : Nat.Prime 814559 := by norm_num
theorem hc1814559 : (K28Cubic.c1 : ZMod 814559) ≠ 0 := by decide
theorem hpExp814559 : ¬ 814559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 814559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp814577 : Nat.Prime 814577 := by norm_num
theorem hc1814577 : (K28Cubic.c1 : ZMod 814577) ≠ 0 := by decide
theorem hpExp814577 : ¬ 814577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 814577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp814579 : Nat.Prime 814579 := by norm_num
theorem hc1814579 : (K28Cubic.c1 : ZMod 814579) ≠ 0 := by decide
theorem hpExp814579 : ¬ 814579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 814579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp814601 : Nat.Prime 814601 := by norm_num
theorem hc1814601 : (K28Cubic.c1 : ZMod 814601) ≠ 0 := by decide
theorem hpExp814601 : ¬ 814601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 814601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp814603 : Nat.Prime 814603 := by norm_num
theorem hc1814603 : (K28Cubic.c1 : ZMod 814603) ≠ 0 := by decide
theorem hpExp814603 : ¬ 814603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 814603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp814609 : Nat.Prime 814609 := by norm_num
theorem hc1814609 : (K28Cubic.c1 : ZMod 814609) ≠ 0 := by decide
theorem hpExp814609 : ¬ 814609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 814609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp814631 : Nat.Prime 814631 := by norm_num
theorem hc1814631 : (K28Cubic.c1 : ZMod 814631) ≠ 0 := by decide
theorem hpExp814631 : ¬ 814631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 814631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp814633 : Nat.Prime 814633 := by norm_num
theorem hc1814633 : (K28Cubic.c1 : ZMod 814633) ≠ 0 := by decide
theorem hpExp814633 : ¬ 814633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 814633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp814643 : Nat.Prime 814643 := by norm_num
theorem hc1814643 : (K28Cubic.c1 : ZMod 814643) ≠ 0 := by decide
theorem hpExp814643 : ¬ 814643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 814643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block64512

/-- Raw-root certificates 64512 through 64767; original columns are stored explicitly. -/
def cert64512 : Fin 256 → RootCert := ![
  { original := ⟨64529, by norm_num⟩, p := 810697, hp := Block64512.hp810697, r := 695003, t := 99411, hrt := by decide, hc1 := Block64512.hc1810697, hpExp := Block64512.hpExp810697, ht := by decide },
  { original := ⟨64530, by norm_num⟩, p := 810737, hp := Block64512.hp810737, r := 197289, t := 754287, hrt := by decide, hc1 := Block64512.hc1810737, hpExp := Block64512.hpExp810737, ht := by decide },
  { original := ⟨64531, by norm_num⟩, p := 810737, hp := Block64512.hp810737, r := 436367, t := 211341, hrt := by decide, hc1 := Block64512.hc1810737, hpExp := Block64512.hpExp810737, ht := by decide },
  { original := ⟨64532, by norm_num⟩, p := 810737, hp := Block64512.hp810737, r := 628168, t := 655846, hrt := by decide, hc1 := Block64512.hc1810737, hpExp := Block64512.hpExp810737, ht := by decide },
  { original := ⟨64533, by norm_num⟩, p := 810757, hp := Block64512.hp810757, r := 60611, t := 104512, hrt := by decide, hc1 := Block64512.hc1810757, hpExp := Block64512.hpExp810757, ht := by decide },
  { original := ⟨64534, by norm_num⟩, p := 810763, hp := Block64512.hp810763, r := 579315, t := 508075, hrt := by decide, hc1 := Block64512.hc1810763, hpExp := Block64512.hpExp810763, ht := by decide },
  { original := ⟨64535, by norm_num⟩, p := 810809, hp := Block64512.hp810809, r := 589375, t := 506016, hrt := by decide, hc1 := Block64512.hc1810809, hpExp := Block64512.hpExp810809, ht := by decide },
  { original := ⟨64536, by norm_num⟩, p := 810809, hp := Block64512.hp810809, r := 625825, t := 707294, hrt := by decide, hc1 := Block64512.hc1810809, hpExp := Block64512.hpExp810809, ht := by decide },
  { original := ⟨64537, by norm_num⟩, p := 810809, hp := Block64512.hp810809, r := 757442, t := 408308, hrt := by decide, hc1 := Block64512.hc1810809, hpExp := Block64512.hpExp810809, ht := by decide },
  { original := ⟨64538, by norm_num⟩, p := 810853, hp := Block64512.hp810853, r := 58905, t := 328906, hrt := by decide, hc1 := Block64512.hc1810853, hpExp := Block64512.hpExp810853, ht := by decide },
  { original := ⟨64539, by norm_num⟩, p := 810871, hp := Block64512.hp810871, r := 11503, t := 183528, hrt := by decide, hc1 := Block64512.hc1810871, hpExp := Block64512.hpExp810871, ht := by decide },
  { original := ⟨64540, by norm_num⟩, p := 810871, hp := Block64512.hp810871, r := 165923, t := 739365, hrt := by decide, hc1 := Block64512.hc1810871, hpExp := Block64512.hpExp810871, ht := by decide },
  { original := ⟨64541, by norm_num⟩, p := 810871, hp := Block64512.hp810871, r := 587538, t := 698849, hrt := by decide, hc1 := Block64512.hc1810871, hpExp := Block64512.hpExp810871, ht := by decide },
  { original := ⟨64542, by norm_num⟩, p := 810881, hp := Block64512.hp810881, r := 724325, t := 589408, hrt := by decide, hc1 := Block64512.hc1810881, hpExp := Block64512.hpExp810881, ht := by decide },
  { original := ⟨64543, by norm_num⟩, p := 810907, hp := Block64512.hp810907, r := 212189, t := 65629, hrt := by decide, hc1 := Block64512.hc1810907, hpExp := Block64512.hpExp810907, ht := by decide },
  { original := ⟨64544, by norm_num⟩, p := 810907, hp := Block64512.hp810907, r := 320842, t := 394772, hrt := by decide, hc1 := Block64512.hc1810907, hpExp := Block64512.hpExp810907, ht := by decide },
  { original := ⟨64545, by norm_num⟩, p := 810907, hp := Block64512.hp810907, r := 447973, t := 350506, hrt := by decide, hc1 := Block64512.hc1810907, hpExp := Block64512.hpExp810907, ht := by decide },
  { original := ⟨64546, by norm_num⟩, p := 810941, hp := Block64512.hp810941, r := 270569, t := 62816, hrt := by decide, hc1 := Block64512.hc1810941, hpExp := Block64512.hpExp810941, ht := by decide },
  { original := ⟨64547, by norm_num⟩, p := 810941, hp := Block64512.hp810941, r := 303729, t := 300130, hrt := by decide, hc1 := Block64512.hc1810941, hpExp := Block64512.hpExp810941, ht := by decide },
  { original := ⟨64548, by norm_num⟩, p := 810941, hp := Block64512.hp810941, r := 613209, t := 447995, hrt := by decide, hc1 := Block64512.hc1810941, hpExp := Block64512.hpExp810941, ht := by decide },
  { original := ⟨64549, by norm_num⟩, p := 810949, hp := Block64512.hp810949, r := 616425, t := 597703, hrt := by decide, hc1 := Block64512.hc1810949, hpExp := Block64512.hpExp810949, ht := by decide },
  { original := ⟨64550, by norm_num⟩, p := 810961, hp := Block64512.hp810961, r := 798597, t := 615860, hrt := by decide, hc1 := Block64512.hc1810961, hpExp := Block64512.hpExp810961, ht := by decide },
  { original := ⟨64551, by norm_num⟩, p := 810967, hp := Block64512.hp810967, r := 765656, t := 351689, hrt := by decide, hc1 := Block64512.hc1810967, hpExp := Block64512.hpExp810967, ht := by decide },
  { original := ⟨64552, by norm_num⟩, p := 810973, hp := Block64512.hp810973, r := 799609, t := 311972, hrt := by decide, hc1 := Block64512.hc1810973, hpExp := Block64512.hpExp810973, ht := by decide },
  { original := ⟨64553, by norm_num⟩, p := 811037, hp := Block64512.hp811037, r := 262016, t := 790012, hrt := by decide, hc1 := Block64512.hc1811037, hpExp := Block64512.hpExp811037, ht := by decide },
  { original := ⟨64554, by norm_num⟩, p := 811067, hp := Block64512.hp811067, r := 32702, t := 492329, hrt := by decide, hc1 := Block64512.hc1811067, hpExp := Block64512.hpExp811067, ht := by decide },
  { original := ⟨64555, by norm_num⟩, p := 811081, hp := Block64512.hp811081, r := 166297, t := 186752, hrt := by decide, hc1 := Block64512.hc1811081, hpExp := Block64512.hpExp811081, ht := by decide },
  { original := ⟨64556, by norm_num⟩, p := 811081, hp := Block64512.hp811081, r := 538566, t := 169921, hrt := by decide, hc1 := Block64512.hc1811081, hpExp := Block64512.hpExp811081, ht := by decide },
  { original := ⟨64557, by norm_num⟩, p := 811081, hp := Block64512.hp811081, r := 635692, t := 454408, hrt := by decide, hc1 := Block64512.hc1811081, hpExp := Block64512.hpExp811081, ht := by decide },
  { original := ⟨64558, by norm_num⟩, p := 811099, hp := Block64512.hp811099, r := 87176, t := 21777, hrt := by decide, hc1 := Block64512.hc1811099, hpExp := Block64512.hpExp811099, ht := by decide },
  { original := ⟨64559, by norm_num⟩, p := 811123, hp := Block64512.hp811123, r := 84139, t := 590210, hrt := by decide, hc1 := Block64512.hc1811123, hpExp := Block64512.hpExp811123, ht := by decide },
  { original := ⟨64560, by norm_num⟩, p := 811127, hp := Block64512.hp811127, r := 365496, t := 552199, hrt := by decide, hc1 := Block64512.hc1811127, hpExp := Block64512.hpExp811127, ht := by decide },
  { original := ⟨64561, by norm_num⟩, p := 811147, hp := Block64512.hp811147, r := 480196, t := 328877, hrt := by decide, hc1 := Block64512.hc1811147, hpExp := Block64512.hpExp811147, ht := by decide },
  { original := ⟨64562, by norm_num⟩, p := 811163, hp := Block64512.hp811163, r := 63437, t := 690470, hrt := by decide, hc1 := Block64512.hc1811163, hpExp := Block64512.hpExp811163, ht := by decide },
  { original := ⟨64563, by norm_num⟩, p := 811163, hp := Block64512.hp811163, r := 473177, t := 73711, hrt := by decide, hc1 := Block64512.hc1811163, hpExp := Block64512.hpExp811163, ht := by decide },
  { original := ⟨64564, by norm_num⟩, p := 811163, hp := Block64512.hp811163, r := 512593, t := 46982, hrt := by decide, hc1 := Block64512.hc1811163, hpExp := Block64512.hpExp811163, ht := by decide },
  { original := ⟨64565, by norm_num⟩, p := 811183, hp := Block64512.hp811183, r := 388653, t := 463037, hrt := by decide, hc1 := Block64512.hc1811183, hpExp := Block64512.hpExp811183, ht := by decide },
  { original := ⟨64566, by norm_num⟩, p := 811193, hp := Block64512.hp811193, r := 482400, t := 236167, hrt := by decide, hc1 := Block64512.hc1811193, hpExp := Block64512.hpExp811193, ht := by decide },
  { original := ⟨64567, by norm_num⟩, p := 811199, hp := Block64512.hp811199, r := 57793, t := 749253, hrt := by decide, hc1 := Block64512.hc1811199, hpExp := Block64512.hpExp811199, ht := by decide },
  { original := ⟨64568, by norm_num⟩, p := 811241, hp := Block64512.hp811241, r := 604426, t := 55151, hrt := by decide, hc1 := Block64512.hc1811241, hpExp := Block64512.hpExp811241, ht := by decide },
  { original := ⟨64569, by norm_num⟩, p := 811253, hp := Block64512.hp811253, r := 604240, t := 742483, hrt := by decide, hc1 := Block64512.hc1811253, hpExp := Block64512.hpExp811253, ht := by decide },
  { original := ⟨64570, by norm_num⟩, p := 811273, hp := Block64512.hp811273, r := 179050, t := 180549, hrt := by decide, hc1 := Block64512.hc1811273, hpExp := Block64512.hpExp811273, ht := by decide },
  { original := ⟨64571, by norm_num⟩, p := 811277, hp := Block64512.hp811277, r := 731089, t := 703940, hrt := by decide, hc1 := Block64512.hc1811277, hpExp := Block64512.hpExp811277, ht := by decide },
  { original := ⟨64572, by norm_num⟩, p := 811289, hp := Block64512.hp811289, r := 162482, t := 27126, hrt := by decide, hc1 := Block64512.hc1811289, hpExp := Block64512.hpExp811289, ht := by decide },
  { original := ⟨64573, by norm_num⟩, p := 811297, hp := Block64512.hp811297, r := 810247, t := 802153, hrt := by decide, hc1 := Block64512.hc1811297, hpExp := Block64512.hpExp811297, ht := by decide },
  { original := ⟨64574, by norm_num⟩, p := 811351, hp := Block64512.hp811351, r := 597765, t := 18147, hrt := by decide, hc1 := Block64512.hc1811351, hpExp := Block64512.hpExp811351, ht := by decide },
  { original := ⟨64575, by norm_num⟩, p := 811411, hp := Block64512.hp811411, r := 700130, t := 756979, hrt := by decide, hc1 := Block64512.hc1811411, hpExp := Block64512.hpExp811411, ht := by decide },
  { original := ⟨64576, by norm_num⟩, p := 811429, hp := Block64512.hp811429, r := 157350, t := 36498, hrt := by decide, hc1 := Block64512.hc1811429, hpExp := Block64512.hpExp811429, ht := by decide },
  { original := ⟨64577, by norm_num⟩, p := 811441, hp := Block64512.hp811441, r := 319015, t := 29894, hrt := by decide, hc1 := Block64512.hc1811441, hpExp := Block64512.hpExp811441, ht := by decide },
  { original := ⟨64578, by norm_num⟩, p := 811469, hp := Block64512.hp811469, r := 398738, t := 308287, hrt := by decide, hc1 := Block64512.hc1811469, hpExp := Block64512.hpExp811469, ht := by decide },
  { original := ⟨64579, by norm_num⟩, p := 811493, hp := Block64512.hp811493, r := 107487, t := 378687, hrt := by decide, hc1 := Block64512.hc1811493, hpExp := Block64512.hpExp811493, ht := by decide },
  { original := ⟨64580, by norm_num⟩, p := 811493, hp := Block64512.hp811493, r := 201196, t := 139911, hrt := by decide, hc1 := Block64512.hc1811493, hpExp := Block64512.hpExp811493, ht := by decide },
  { original := ⟨64581, by norm_num⟩, p := 811493, hp := Block64512.hp811493, r := 546101, t := 292895, hrt := by decide, hc1 := Block64512.hc1811493, hpExp := Block64512.hpExp811493, ht := by decide },
  { original := ⟨64582, by norm_num⟩, p := 811501, hp := Block64512.hp811501, r := 391259, t := 799576, hrt := by decide, hc1 := Block64512.hc1811501, hpExp := Block64512.hpExp811501, ht := by decide },
  { original := ⟨64583, by norm_num⟩, p := 811519, hp := Block64512.hp811519, r := 404491, t := 623715, hrt := by decide, hc1 := Block64512.hc1811519, hpExp := Block64512.hpExp811519, ht := by decide },
  { original := ⟨64584, by norm_num⟩, p := 811553, hp := Block64512.hp811553, r := 146257, t := 730936, hrt := by decide, hc1 := Block64512.hc1811553, hpExp := Block64512.hpExp811553, ht := by decide },
  { original := ⟨64585, by norm_num⟩, p := 811553, hp := Block64512.hp811553, r := 213750, t := 474623, hrt := by decide, hc1 := Block64512.hc1811553, hpExp := Block64512.hpExp811553, ht := by decide },
  { original := ⟨64586, by norm_num⟩, p := 811553, hp := Block64512.hp811553, r := 538946, t := 417547, hrt := by decide, hc1 := Block64512.hc1811553, hpExp := Block64512.hpExp811553, ht := by decide },
  { original := ⟨64587, by norm_num⟩, p := 811607, hp := Block64512.hp811607, r := 489921, t := 399635, hrt := by decide, hc1 := Block64512.hc1811607, hpExp := Block64512.hpExp811607, ht := by decide },
  { original := ⟨64588, by norm_num⟩, p := 811619, hp := Block64512.hp811619, r := 492749, t := 362370, hrt := by decide, hc1 := Block64512.hc1811619, hpExp := Block64512.hpExp811619, ht := by decide },
  { original := ⟨64589, by norm_num⟩, p := 811627, hp := Block64512.hp811627, r := 329429, t := 647237, hrt := by decide, hc1 := Block64512.hc1811627, hpExp := Block64512.hpExp811627, ht := by decide },
  { original := ⟨64590, by norm_num⟩, p := 811667, hp := Block64512.hp811667, r := 12237, t := 483075, hrt := by decide, hc1 := Block64512.hc1811667, hpExp := Block64512.hpExp811667, ht := by decide },
  { original := ⟨64591, by norm_num⟩, p := 811691, hp := Block64512.hp811691, r := 455646, t := 251696, hrt := by decide, hc1 := Block64512.hc1811691, hpExp := Block64512.hpExp811691, ht := by decide },
  { original := ⟨64592, by norm_num⟩, p := 811697, hp := Block64512.hp811697, r := 251981, t := 238988, hrt := by decide, hc1 := Block64512.hc1811697, hpExp := Block64512.hpExp811697, ht := by decide },
  { original := ⟨64593, by norm_num⟩, p := 811703, hp := Block64512.hp811703, r := 13322, t := 563610, hrt := by decide, hc1 := Block64512.hc1811703, hpExp := Block64512.hpExp811703, ht := by decide },
  { original := ⟨64594, by norm_num⟩, p := 811703, hp := Block64512.hp811703, r := 299270, t := 688523, hrt := by decide, hc1 := Block64512.hc1811703, hpExp := Block64512.hpExp811703, ht := by decide },
  { original := ⟨64595, by norm_num⟩, p := 811703, hp := Block64512.hp811703, r := 723129, t := 371273, hrt := by decide, hc1 := Block64512.hc1811703, hpExp := Block64512.hpExp811703, ht := by decide },
  { original := ⟨64596, by norm_num⟩, p := 811747, hp := Block64512.hp811747, r := 188498, t := 720010, hrt := by decide, hc1 := Block64512.hc1811747, hpExp := Block64512.hpExp811747, ht := by decide },
  { original := ⟨64597, by norm_num⟩, p := 811753, hp := Block64512.hp811753, r := 10975, t := 459117, hrt := by decide, hc1 := Block64512.hc1811753, hpExp := Block64512.hpExp811753, ht := by decide },
  { original := ⟨64598, by norm_num⟩, p := 811763, hp := Block64512.hp811763, r := 448470, t := 797794, hrt := by decide, hc1 := Block64512.hc1811763, hpExp := Block64512.hpExp811763, ht := by decide },
  { original := ⟨64599, by norm_num⟩, p := 811799, hp := Block64512.hp811799, r := 6822, t := 376645, hrt := by decide, hc1 := Block64512.hc1811799, hpExp := Block64512.hpExp811799, ht := by decide },
  { original := ⟨64600, by norm_num⟩, p := 811819, hp := Block64512.hp811819, r := 729909, t := 223100, hrt := by decide, hc1 := Block64512.hc1811819, hpExp := Block64512.hpExp811819, ht := by decide },
  { original := ⟨64601, by norm_num⟩, p := 811861, hp := Block64512.hp811861, r := 373224, t := 591519, hrt := by decide, hc1 := Block64512.hc1811861, hpExp := Block64512.hpExp811861, ht := by decide },
  { original := ⟨64602, by norm_num⟩, p := 811861, hp := Block64512.hp811861, r := 567459, t := 743750, hrt := by decide, hc1 := Block64512.hc1811861, hpExp := Block64512.hpExp811861, ht := by decide },
  { original := ⟨64603, by norm_num⟩, p := 811861, hp := Block64512.hp811861, r := 737791, t := 288453, hrt := by decide, hc1 := Block64512.hc1811861, hpExp := Block64512.hpExp811861, ht := by decide },
  { original := ⟨64604, by norm_num⟩, p := 811931, hp := Block64512.hp811931, r := 536624, t := 618710, hrt := by decide, hc1 := Block64512.hc1811931, hpExp := Block64512.hpExp811931, ht := by decide },
  { original := ⟨64605, by norm_num⟩, p := 811957, hp := Block64512.hp811957, r := 30382, t := 175841, hrt := by decide, hc1 := Block64512.hc1811957, hpExp := Block64512.hpExp811957, ht := by decide },
  { original := ⟨64606, by norm_num⟩, p := 811957, hp := Block64512.hp811957, r := 577557, t := 308433, hrt := by decide, hc1 := Block64512.hc1811957, hpExp := Block64512.hpExp811957, ht := by decide },
  { original := ⟨64607, by norm_num⟩, p := 811957, hp := Block64512.hp811957, r := 735442, t := 327683, hrt := by decide, hc1 := Block64512.hc1811957, hpExp := Block64512.hpExp811957, ht := by decide },
  { original := ⟨64608, by norm_num⟩, p := 811961, hp := Block64512.hp811961, r := 527093, t := 193168, hrt := by decide, hc1 := Block64512.hc1811961, hpExp := Block64512.hpExp811961, ht := by decide },
  { original := ⟨64609, by norm_num⟩, p := 811981, hp := Block64512.hp811981, r := 112932, t := 565366, hrt := by decide, hc1 := Block64512.hc1811981, hpExp := Block64512.hpExp811981, ht := by decide },
  { original := ⟨64610, by norm_num⟩, p := 811981, hp := Block64512.hp811981, r := 649182, t := 467175, hrt := by decide, hc1 := Block64512.hc1811981, hpExp := Block64512.hpExp811981, ht := by decide },
  { original := ⟨64611, by norm_num⟩, p := 811981, hp := Block64512.hp811981, r := 677581, t := 591421, hrt := by decide, hc1 := Block64512.hc1811981, hpExp := Block64512.hpExp811981, ht := by decide },
  { original := ⟨64612, by norm_num⟩, p := 811997, hp := Block64512.hp811997, r := 694827, t := 128673, hrt := by decide, hc1 := Block64512.hc1811997, hpExp := Block64512.hpExp811997, ht := by decide },
  { original := ⟨64613, by norm_num⟩, p := 812011, hp := Block64512.hp812011, r := 427075, t := 347922, hrt := by decide, hc1 := Block64512.hc1812011, hpExp := Block64512.hpExp812011, ht := by decide },
  { original := ⟨64614, by norm_num⟩, p := 812033, hp := Block64512.hp812033, r := 151696, t := 49640, hrt := by decide, hc1 := Block64512.hc1812033, hpExp := Block64512.hpExp812033, ht := by decide },
  { original := ⟨64615, by norm_num⟩, p := 812051, hp := Block64512.hp812051, r := 211615, t := 73055, hrt := by decide, hc1 := Block64512.hc1812051, hpExp := Block64512.hpExp812051, ht := by decide },
  { original := ⟨64616, by norm_num⟩, p := 812051, hp := Block64512.hp812051, r := 665858, t := 725673, hrt := by decide, hc1 := Block64512.hc1812051, hpExp := Block64512.hpExp812051, ht := by decide },
  { original := ⟨64617, by norm_num⟩, p := 812051, hp := Block64512.hp812051, r := 768166, t := 13323, hrt := by decide, hc1 := Block64512.hc1812051, hpExp := Block64512.hpExp812051, ht := by decide },
  { original := ⟨64618, by norm_num⟩, p := 812057, hp := Block64512.hp812057, r := 754067, t := 386995, hrt := by decide, hc1 := Block64512.hc1812057, hpExp := Block64512.hpExp812057, ht := by decide },
  { original := ⟨64619, by norm_num⟩, p := 812129, hp := Block64512.hp812129, r := 559882, t := 348399, hrt := by decide, hc1 := Block64512.hc1812129, hpExp := Block64512.hpExp812129, ht := by decide },
  { original := ⟨64620, by norm_num⟩, p := 812167, hp := Block64512.hp812167, r := 169070, t := 785444, hrt := by decide, hc1 := Block64512.hc1812167, hpExp := Block64512.hpExp812167, ht := by decide },
  { original := ⟨64621, by norm_num⟩, p := 812173, hp := Block64512.hp812173, r := 540943, t := 796616, hrt := by decide, hc1 := Block64512.hc1812173, hpExp := Block64512.hpExp812173, ht := by decide },
  { original := ⟨64622, by norm_num⟩, p := 812179, hp := Block64512.hp812179, r := 626738, t := 743600, hrt := by decide, hc1 := Block64512.hc1812179, hpExp := Block64512.hpExp812179, ht := by decide },
  { original := ⟨64623, by norm_num⟩, p := 812183, hp := Block64512.hp812183, r := 67351, t := 339604, hrt := by decide, hc1 := Block64512.hc1812183, hpExp := Block64512.hpExp812183, ht := by decide },
  { original := ⟨64624, by norm_num⟩, p := 812233, hp := Block64512.hp812233, r := 563689, t := 652832, hrt := by decide, hc1 := Block64512.hc1812233, hpExp := Block64512.hpExp812233, ht := by decide },
  { original := ⟨64625, by norm_num⟩, p := 812257, hp := Block64512.hp812257, r := 353469, t := 381412, hrt := by decide, hc1 := Block64512.hc1812257, hpExp := Block64512.hpExp812257, ht := by decide },
  { original := ⟨64626, by norm_num⟩, p := 812267, hp := Block64512.hp812267, r := 397761, t := 445057, hrt := by decide, hc1 := Block64512.hc1812267, hpExp := Block64512.hpExp812267, ht := by decide },
  { original := ⟨64627, by norm_num⟩, p := 812281, hp := Block64512.hp812281, r := 786246, t := 195864, hrt := by decide, hc1 := Block64512.hc1812281, hpExp := Block64512.hpExp812281, ht := by decide },
  { original := ⟨64628, by norm_num⟩, p := 812297, hp := Block64512.hp812297, r := 255816, t := 702567, hrt := by decide, hc1 := Block64512.hc1812297, hpExp := Block64512.hpExp812297, ht := by decide },
  { original := ⟨64629, by norm_num⟩, p := 812299, hp := Block64512.hp812299, r := 723606, t := 442239, hrt := by decide, hc1 := Block64512.hc1812299, hpExp := Block64512.hpExp812299, ht := by decide },
  { original := ⟨64630, by norm_num⟩, p := 812309, hp := Block64512.hp812309, r := 232408, t := 344986, hrt := by decide, hc1 := Block64512.hc1812309, hpExp := Block64512.hpExp812309, ht := by decide },
  { original := ⟨64631, by norm_num⟩, p := 812309, hp := Block64512.hp812309, r := 538618, t := 670163, hrt := by decide, hc1 := Block64512.hc1812309, hpExp := Block64512.hpExp812309, ht := by decide },
  { original := ⟨64632, by norm_num⟩, p := 812309, hp := Block64512.hp812309, r := 697106, t := 609469, hrt := by decide, hc1 := Block64512.hc1812309, hpExp := Block64512.hpExp812309, ht := by decide },
  { original := ⟨64633, by norm_num⟩, p := 812341, hp := Block64512.hp812341, r := 115168, t := 351356, hrt := by decide, hc1 := Block64512.hc1812341, hpExp := Block64512.hpExp812341, ht := by decide },
  { original := ⟨64634, by norm_num⟩, p := 812351, hp := Block64512.hp812351, r := 772594, t := 148330, hrt := by decide, hc1 := Block64512.hc1812351, hpExp := Block64512.hpExp812351, ht := by decide },
  { original := ⟨64635, by norm_num⟩, p := 812353, hp := Block64512.hp812353, r := 125237, t := 206052, hrt := by decide, hc1 := Block64512.hc1812353, hpExp := Block64512.hpExp812353, ht := by decide },
  { original := ⟨64636, by norm_num⟩, p := 812353, hp := Block64512.hp812353, r := 362442, t := 408372, hrt := by decide, hc1 := Block64512.hc1812353, hpExp := Block64512.hpExp812353, ht := by decide },
  { original := ⟨64637, by norm_num⟩, p := 812353, hp := Block64512.hp812353, r := 642727, t := 197929, hrt := by decide, hc1 := Block64512.hc1812353, hpExp := Block64512.hpExp812353, ht := by decide },
  { original := ⟨64638, by norm_num⟩, p := 812359, hp := Block64512.hp812359, r := 54478, t := 197574, hrt := by decide, hc1 := Block64512.hc1812359, hpExp := Block64512.hpExp812359, ht := by decide },
  { original := ⟨64639, by norm_num⟩, p := 812363, hp := Block64512.hp812363, r := 781773, t := 457522, hrt := by decide, hc1 := Block64512.hc1812363, hpExp := Block64512.hpExp812363, ht := by decide },
  { original := ⟨64640, by norm_num⟩, p := 812387, hp := Block64512.hp812387, r := 346939, t := 198381, hrt := by decide, hc1 := Block64512.hc1812387, hpExp := Block64512.hpExp812387, ht := by decide },
  { original := ⟨64641, by norm_num⟩, p := 812387, hp := Block64512.hp812387, r := 538342, t := 56952, hrt := by decide, hc1 := Block64512.hc1812387, hpExp := Block64512.hpExp812387, ht := by decide },
  { original := ⟨64642, by norm_num⟩, p := 812387, hp := Block64512.hp812387, r := 587254, t := 557054, hrt := by decide, hc1 := Block64512.hc1812387, hpExp := Block64512.hpExp812387, ht := by decide },
  { original := ⟨64643, by norm_num⟩, p := 812401, hp := Block64512.hp812401, r := 299467, t := 138702, hrt := by decide, hc1 := Block64512.hc1812401, hpExp := Block64512.hpExp812401, ht := by decide },
  { original := ⟨64644, by norm_num⟩, p := 812431, hp := Block64512.hp812431, r := 298490, t := 429159, hrt := by decide, hc1 := Block64512.hc1812431, hpExp := Block64512.hpExp812431, ht := by decide },
  { original := ⟨64645, by norm_num⟩, p := 812467, hp := Block64512.hp812467, r := 434956, t := 743379, hrt := by decide, hc1 := Block64512.hc1812467, hpExp := Block64512.hpExp812467, ht := by decide },
  { original := ⟨64646, by norm_num⟩, p := 812473, hp := Block64512.hp812473, r := 411033, t := 655171, hrt := by decide, hc1 := Block64512.hc1812473, hpExp := Block64512.hpExp812473, ht := by decide },
  { original := ⟨64647, by norm_num⟩, p := 812501, hp := Block64512.hp812501, r := 101345, t := 374737, hrt := by decide, hc1 := Block64512.hc1812501, hpExp := Block64512.hpExp812501, ht := by decide },
  { original := ⟨64648, by norm_num⟩, p := 812501, hp := Block64512.hp812501, r := 676043, t := 582889, hrt := by decide, hc1 := Block64512.hc1812501, hpExp := Block64512.hpExp812501, ht := by decide },
  { original := ⟨64649, by norm_num⟩, p := 812501, hp := Block64512.hp812501, r := 745154, t := 667376, hrt := by decide, hc1 := Block64512.hc1812501, hpExp := Block64512.hpExp812501, ht := by decide },
  { original := ⟨64650, by norm_num⟩, p := 812503, hp := Block64512.hp812503, r := 57169, t := 94909, hrt := by decide, hc1 := Block64512.hc1812503, hpExp := Block64512.hpExp812503, ht := by decide },
  { original := ⟨64651, by norm_num⟩, p := 812519, hp := Block64512.hp812519, r := 356739, t := 454291, hrt := by decide, hc1 := Block64512.hc1812519, hpExp := Block64512.hpExp812519, ht := by decide },
  { original := ⟨64652, by norm_num⟩, p := 812599, hp := Block64512.hp812599, r := 54698, t := 313703, hrt := by decide, hc1 := Block64512.hc1812599, hpExp := Block64512.hpExp812599, ht := by decide },
  { original := ⟨64653, by norm_num⟩, p := 812633, hp := Block64512.hp812633, r := 220618, t := 280222, hrt := by decide, hc1 := Block64512.hc1812633, hpExp := Block64512.hpExp812633, ht := by decide },
  { original := ⟨64654, by norm_num⟩, p := 812633, hp := Block64512.hp812633, r := 342992, t := 715013, hrt := by decide, hc1 := Block64512.hc1812633, hpExp := Block64512.hpExp812633, ht := by decide },
  { original := ⟨64655, by norm_num⟩, p := 812633, hp := Block64512.hp812633, r := 419565, t := 630031, hrt := by decide, hc1 := Block64512.hc1812633, hpExp := Block64512.hpExp812633, ht := by decide },
  { original := ⟨64656, by norm_num⟩, p := 812671, hp := Block64512.hp812671, r := 175586, t := 144375, hrt := by decide, hc1 := Block64512.hc1812671, hpExp := Block64512.hpExp812671, ht := by decide },
  { original := ⟨64657, by norm_num⟩, p := 812681, hp := Block64512.hp812681, r := 267388, t := 284208, hrt := by decide, hc1 := Block64512.hc1812681, hpExp := Block64512.hpExp812681, ht := by decide },
  { original := ⟨64658, by norm_num⟩, p := 812689, hp := Block64512.hp812689, r := 281078, t := 239177, hrt := by decide, hc1 := Block64512.hc1812689, hpExp := Block64512.hpExp812689, ht := by decide },
  { original := ⟨64659, by norm_num⟩, p := 812699, hp := Block64512.hp812699, r := 39850, t := 737620, hrt := by decide, hc1 := Block64512.hc1812699, hpExp := Block64512.hpExp812699, ht := by decide },
  { original := ⟨64660, by norm_num⟩, p := 812701, hp := Block64512.hp812701, r := 464718, t := 790556, hrt := by decide, hc1 := Block64512.hc1812701, hpExp := Block64512.hpExp812701, ht := by decide },
  { original := ⟨64661, by norm_num⟩, p := 812711, hp := Block64512.hp812711, r := 555836, t := 287653, hrt := by decide, hc1 := Block64512.hc1812711, hpExp := Block64512.hpExp812711, ht := by decide },
  { original := ⟨64662, by norm_num⟩, p := 812711, hp := Block64512.hp812711, r := 603151, t := 24034, hrt := by decide, hc1 := Block64512.hc1812711, hpExp := Block64512.hpExp812711, ht := by decide },
  { original := ⟨64663, by norm_num⟩, p := 812711, hp := Block64512.hp812711, r := 765115, t := 501024, hrt := by decide, hc1 := Block64512.hc1812711, hpExp := Block64512.hpExp812711, ht := by decide },
  { original := ⟨64664, by norm_num⟩, p := 812717, hp := Block64512.hp812717, r := 780362, t := 811810, hrt := by decide, hc1 := Block64512.hc1812717, hpExp := Block64512.hpExp812717, ht := by decide },
  { original := ⟨64665, by norm_num⟩, p := 812731, hp := Block64512.hp812731, r := 114044, t := 363290, hrt := by decide, hc1 := Block64512.hc1812731, hpExp := Block64512.hpExp812731, ht := by decide },
  { original := ⟨64666, by norm_num⟩, p := 812759, hp := Block64512.hp812759, r := 358741, t := 806498, hrt := by decide, hc1 := Block64512.hc1812759, hpExp := Block64512.hpExp812759, ht := by decide },
  { original := ⟨64667, by norm_num⟩, p := 812807, hp := Block64512.hp812807, r := 88859, t := 529219, hrt := by decide, hc1 := Block64512.hc1812807, hpExp := Block64512.hpExp812807, ht := by decide },
  { original := ⟨64668, by norm_num⟩, p := 812807, hp := Block64512.hp812807, r := 560604, t := 76481, hrt := by decide, hc1 := Block64512.hc1812807, hpExp := Block64512.hpExp812807, ht := by decide },
  { original := ⟨64669, by norm_num⟩, p := 812807, hp := Block64512.hp812807, r := 666725, t := 207107, hrt := by decide, hc1 := Block64512.hc1812807, hpExp := Block64512.hpExp812807, ht := by decide },
  { original := ⟨64670, by norm_num⟩, p := 812869, hp := Block64512.hp812869, r := 368080, t := 688456, hrt := by decide, hc1 := Block64512.hc1812869, hpExp := Block64512.hpExp812869, ht := by decide },
  { original := ⟨64671, by norm_num⟩, p := 812921, hp := Block64512.hp812921, r := 150627, t := 627651, hrt := by decide, hc1 := Block64512.hc1812921, hpExp := Block64512.hpExp812921, ht := by decide },
  { original := ⟨64672, by norm_num⟩, p := 812921, hp := Block64512.hp812921, r := 224156, t := 228154, hrt := by decide, hc1 := Block64512.hc1812921, hpExp := Block64512.hpExp812921, ht := by decide },
  { original := ⟨64673, by norm_num⟩, p := 812921, hp := Block64512.hp812921, r := 350996, t := 770037, hrt := by decide, hc1 := Block64512.hc1812921, hpExp := Block64512.hpExp812921, ht := by decide },
  { original := ⟨64674, by norm_num⟩, p := 812939, hp := Block64512.hp812939, r := 90551, t := 703406, hrt := by decide, hc1 := Block64512.hc1812939, hpExp := Block64512.hpExp812939, ht := by decide },
  { original := ⟨64675, by norm_num⟩, p := 812963, hp := Block64512.hp812963, r := 770363, t := 340558, hrt := by decide, hc1 := Block64512.hc1812963, hpExp := Block64512.hpExp812963, ht := by decide },
  { original := ⟨64676, by norm_num⟩, p := 812969, hp := Block64512.hp812969, r := 512790, t := 484011, hrt := by decide, hc1 := Block64512.hc1812969, hpExp := Block64512.hpExp812969, ht := by decide },
  { original := ⟨64677, by norm_num⟩, p := 813023, hp := Block64512.hp813023, r := 262179, t := 801296, hrt := by decide, hc1 := Block64512.hc1813023, hpExp := Block64512.hpExp813023, ht := by decide },
  { original := ⟨64678, by norm_num⟩, p := 813041, hp := Block64512.hp813041, r := 157317, t := 182723, hrt := by decide, hc1 := Block64512.hc1813041, hpExp := Block64512.hpExp813041, ht := by decide },
  { original := ⟨64679, by norm_num⟩, p := 813049, hp := Block64512.hp813049, r := 255590, t := 462342, hrt := by decide, hc1 := Block64512.hc1813049, hpExp := Block64512.hpExp813049, ht := by decide },
  { original := ⟨64680, by norm_num⟩, p := 813083, hp := Block64512.hp813083, r := 658283, t := 648782, hrt := by decide, hc1 := Block64512.hc1813083, hpExp := Block64512.hpExp813083, ht := by decide },
  { original := ⟨64681, by norm_num⟩, p := 813091, hp := Block64512.hp813091, r := 328593, t := 63867, hrt := by decide, hc1 := Block64512.hc1813091, hpExp := Block64512.hpExp813091, ht := by decide },
  { original := ⟨64682, by norm_num⟩, p := 813091, hp := Block64512.hp813091, r := 534120, t := 635567, hrt := by decide, hc1 := Block64512.hc1813091, hpExp := Block64512.hpExp813091, ht := by decide },
  { original := ⟨64683, by norm_num⟩, p := 813091, hp := Block64512.hp813091, r := 591643, t := 113657, hrt := by decide, hc1 := Block64512.hc1813091, hpExp := Block64512.hpExp813091, ht := by decide },
  { original := ⟨64684, by norm_num⟩, p := 813097, hp := Block64512.hp813097, r := 746850, t := 747525, hrt := by decide, hc1 := Block64512.hc1813097, hpExp := Block64512.hpExp813097, ht := by decide },
  { original := ⟨64685, by norm_num⟩, p := 813107, hp := Block64512.hp813107, r := 255525, t := 561914, hrt := by decide, hc1 := Block64512.hc1813107, hpExp := Block64512.hpExp813107, ht := by decide },
  { original := ⟨64686, by norm_num⟩, p := 813157, hp := Block64512.hp813157, r := 499884, t := 231947, hrt := by decide, hc1 := Block64512.hc1813157, hpExp := Block64512.hpExp813157, ht := by decide },
  { original := ⟨64687, by norm_num⟩, p := 813199, hp := Block64512.hp813199, r := 123706, t := 251899, hrt := by decide, hc1 := Block64512.hc1813199, hpExp := Block64512.hpExp813199, ht := by decide },
  { original := ⟨64688, by norm_num⟩, p := 813203, hp := Block64512.hp813203, r := 48133, t := 415394, hrt := by decide, hc1 := Block64512.hc1813203, hpExp := Block64512.hpExp813203, ht := by decide },
  { original := ⟨64689, by norm_num⟩, p := 813209, hp := Block64512.hp813209, r := 74229, t := 258931, hrt := by decide, hc1 := Block64512.hc1813209, hpExp := Block64512.hpExp813209, ht := by decide },
  { original := ⟨64690, by norm_num⟩, p := 813221, hp := Block64512.hp813221, r := 621499, t := 366381, hrt := by decide, hc1 := Block64512.hc1813221, hpExp := Block64512.hpExp813221, ht := by decide },
  { original := ⟨64691, by norm_num⟩, p := 813251, hp := Block64512.hp813251, r := 554775, t := 542385, hrt := by decide, hc1 := Block64512.hc1813251, hpExp := Block64512.hpExp813251, ht := by decide },
  { original := ⟨64692, by norm_num⟩, p := 813269, hp := Block64512.hp813269, r := 162084, t := 44628, hrt := by decide, hc1 := Block64512.hc1813269, hpExp := Block64512.hpExp813269, ht := by decide },
  { original := ⟨64693, by norm_num⟩, p := 813277, hp := Block64512.hp813277, r := 543686, t := 183293, hrt := by decide, hc1 := Block64512.hc1813277, hpExp := Block64512.hpExp813277, ht := by decide },
  { original := ⟨64694, by norm_num⟩, p := 813283, hp := Block64512.hp813283, r := 86708, t := 118895, hrt := by decide, hc1 := Block64512.hc1813283, hpExp := Block64512.hpExp813283, ht := by decide },
  { original := ⟨64695, by norm_num⟩, p := 813287, hp := Block64512.hp813287, r := 168828, t := 66384, hrt := by decide, hc1 := Block64512.hc1813287, hpExp := Block64512.hpExp813287, ht := by decide },
  { original := ⟨64696, by norm_num⟩, p := 813287, hp := Block64512.hp813287, r := 433954, t := 469936, hrt := by decide, hc1 := Block64512.hc1813287, hpExp := Block64512.hpExp813287, ht := by decide },
  { original := ⟨64697, by norm_num⟩, p := 813287, hp := Block64512.hp813287, r := 532494, t := 276967, hrt := by decide, hc1 := Block64512.hc1813287, hpExp := Block64512.hpExp813287, ht := by decide },
  { original := ⟨64698, by norm_num⟩, p := 813367, hp := Block64512.hp813367, r := 726236, t := 517969, hrt := by decide, hc1 := Block64512.hc1813367, hpExp := Block64512.hpExp813367, ht := by decide },
  { original := ⟨64699, by norm_num⟩, p := 813383, hp := Block64512.hp813383, r := 533965, t := 159104, hrt := by decide, hc1 := Block64512.hc1813383, hpExp := Block64512.hpExp813383, ht := by decide },
  { original := ⟨64700, by norm_num⟩, p := 813401, hp := Block64512.hp813401, r := 177203, t := 48410, hrt := by decide, hc1 := Block64512.hc1813401, hpExp := Block64512.hpExp813401, ht := by decide },
  { original := ⟨64701, by norm_num⟩, p := 813401, hp := Block64512.hp813401, r := 614755, t := 31273, hrt := by decide, hc1 := Block64512.hc1813401, hpExp := Block64512.hpExp813401, ht := by decide },
  { original := ⟨64702, by norm_num⟩, p := 813401, hp := Block64512.hp813401, r := 789731, t := 733718, hrt := by decide, hc1 := Block64512.hc1813401, hpExp := Block64512.hpExp813401, ht := by decide },
  { original := ⟨64703, by norm_num⟩, p := 813419, hp := Block64512.hp813419, r := 502966, t := 149685, hrt := by decide, hc1 := Block64512.hc1813419, hpExp := Block64512.hpExp813419, ht := by decide },
  { original := ⟨64704, by norm_num⟩, p := 813443, hp := Block64512.hp813443, r := 655699, t := 786601, hrt := by decide, hc1 := Block64512.hc1813443, hpExp := Block64512.hpExp813443, ht := by decide },
  { original := ⟨64705, by norm_num⟩, p := 813493, hp := Block64512.hp813493, r := 622413, t := 335763, hrt := by decide, hc1 := Block64512.hc1813493, hpExp := Block64512.hpExp813493, ht := by decide },
  { original := ⟨64706, by norm_num⟩, p := 813503, hp := Block64512.hp813503, r := 664457, t := 233597, hrt := by decide, hc1 := Block64512.hc1813503, hpExp := Block64512.hpExp813503, ht := by decide },
  { original := ⟨64707, by norm_num⟩, p := 813541, hp := Block64512.hp813541, r := 484910, t := 786690, hrt := by decide, hc1 := Block64512.hc1813541, hpExp := Block64512.hpExp813541, ht := by decide },
  { original := ⟨64708, by norm_num⟩, p := 813541, hp := Block64512.hp813541, r := 737253, t := 802850, hrt := by decide, hc1 := Block64512.hc1813541, hpExp := Block64512.hpExp813541, ht := by decide },
  { original := ⟨64709, by norm_num⟩, p := 813541, hp := Block64512.hp813541, r := 792723, t := 37542, hrt := by decide, hc1 := Block64512.hc1813541, hpExp := Block64512.hpExp813541, ht := by decide },
  { original := ⟨64710, by norm_num⟩, p := 813583, hp := Block64512.hp813583, r := 191654, t := 145999, hrt := by decide, hc1 := Block64512.hc1813583, hpExp := Block64512.hpExp813583, ht := by decide },
  { original := ⟨64711, by norm_num⟩, p := 813601, hp := Block64512.hp813601, r := 267846, t := 43161, hrt := by decide, hc1 := Block64512.hc1813601, hpExp := Block64512.hpExp813601, ht := by decide },
  { original := ⟨64712, by norm_num⟩, p := 813623, hp := Block64512.hp813623, r := 493150, t := 332675, hrt := by decide, hc1 := Block64512.hc1813623, hpExp := Block64512.hpExp813623, ht := by decide },
  { original := ⟨64713, by norm_num⟩, p := 813647, hp := Block64512.hp813647, r := 77996, t := 55347, hrt := by decide, hc1 := Block64512.hc1813647, hpExp := Block64512.hpExp813647, ht := by decide },
  { original := ⟨64714, by norm_num⟩, p := 813677, hp := Block64512.hp813677, r := 682580, t := 508875, hrt := by decide, hc1 := Block64512.hc1813677, hpExp := Block64512.hpExp813677, ht := by decide },
  { original := ⟨64715, by norm_num⟩, p := 813697, hp := Block64512.hp813697, r := 399735, t := 70036, hrt := by decide, hc1 := Block64512.hc1813697, hpExp := Block64512.hpExp813697, ht := by decide },
  { original := ⟨64716, by norm_num⟩, p := 813707, hp := Block64512.hp813707, r := 215189, t := 705296, hrt := by decide, hc1 := Block64512.hc1813707, hpExp := Block64512.hpExp813707, ht := by decide },
  { original := ⟨64717, by norm_num⟩, p := 813721, hp := Block64512.hp813721, r := 16525, t := 250390, hrt := by decide, hc1 := Block64512.hc1813721, hpExp := Block64512.hpExp813721, ht := by decide },
  { original := ⟨64718, by norm_num⟩, p := 813721, hp := Block64512.hp813721, r := 404668, t := 94805, hrt := by decide, hc1 := Block64512.hc1813721, hpExp := Block64512.hpExp813721, ht := by decide },
  { original := ⟨64719, by norm_num⟩, p := 813721, hp := Block64512.hp813721, r := 526994, t := 468526, hrt := by decide, hc1 := Block64512.hc1813721, hpExp := Block64512.hpExp813721, ht := by decide },
  { original := ⟨64720, by norm_num⟩, p := 813797, hp := Block64512.hp813797, r := 391968, t := 569041, hrt := by decide, hc1 := Block64512.hc1813797, hpExp := Block64512.hpExp813797, ht := by decide },
  { original := ⟨64721, by norm_num⟩, p := 813811, hp := Block64512.hp813811, r := 576818, t := 275288, hrt := by decide, hc1 := Block64512.hc1813811, hpExp := Block64512.hpExp813811, ht := by decide },
  { original := ⟨64722, by norm_num⟩, p := 813817, hp := Block64512.hp813817, r := 690589, t := 440350, hrt := by decide, hc1 := Block64512.hc1813817, hpExp := Block64512.hpExp813817, ht := by decide },
  { original := ⟨64723, by norm_num⟩, p := 813829, hp := Block64512.hp813829, r := 3923, t := 324151, hrt := by decide, hc1 := Block64512.hc1813829, hpExp := Block64512.hpExp813829, ht := by decide },
  { original := ⟨64724, by norm_num⟩, p := 813833, hp := Block64512.hp813833, r := 217466, t := 553369, hrt := by decide, hc1 := Block64512.hc1813833, hpExp := Block64512.hpExp813833, ht := by decide },
  { original := ⟨64725, by norm_num⟩, p := 813833, hp := Block64512.hp813833, r := 755519, t := 514376, hrt := by decide, hc1 := Block64512.hc1813833, hpExp := Block64512.hpExp813833, ht := by decide },
  { original := ⟨64726, by norm_num⟩, p := 813833, hp := Block64512.hp813833, r := 763025, t := 559921, hrt := by decide, hc1 := Block64512.hc1813833, hpExp := Block64512.hpExp813833, ht := by decide },
  { original := ⟨64727, by norm_num⟩, p := 813847, hp := Block64512.hp813847, r := 136813, t := 685495, hrt := by decide, hc1 := Block64512.hc1813847, hpExp := Block64512.hpExp813847, ht := by decide },
  { original := ⟨64728, by norm_num⟩, p := 813847, hp := Block64512.hp813847, r := 463756, t := 157578, hrt := by decide, hc1 := Block64512.hc1813847, hpExp := Block64512.hpExp813847, ht := by decide },
  { original := ⟨64729, by norm_num⟩, p := 813847, hp := Block64512.hp813847, r := 744921, t := 784621, hrt := by decide, hc1 := Block64512.hc1813847, hpExp := Block64512.hpExp813847, ht := by decide },
  { original := ⟨64730, by norm_num⟩, p := 813863, hp := Block64512.hp813863, r := 91720, t := 87657, hrt := by decide, hc1 := Block64512.hc1813863, hpExp := Block64512.hpExp813863, ht := by decide },
  { original := ⟨64731, by norm_num⟩, p := 813863, hp := Block64512.hp813863, r := 477607, t := 464574, hrt := by decide, hc1 := Block64512.hc1813863, hpExp := Block64512.hpExp813863, ht := by decide },
  { original := ⟨64732, by norm_num⟩, p := 813863, hp := Block64512.hp813863, r := 633913, t := 261632, hrt := by decide, hc1 := Block64512.hc1813863, hpExp := Block64512.hpExp813863, ht := by decide },
  { original := ⟨64733, by norm_num⟩, p := 813871, hp := Block64512.hp813871, r := 62201, t := 15715, hrt := by decide, hc1 := Block64512.hc1813871, hpExp := Block64512.hpExp813871, ht := by decide },
  { original := ⟨64734, by norm_num⟩, p := 813907, hp := Block64512.hp813907, r := 198809, t := 770913, hrt := by decide, hc1 := Block64512.hc1813907, hpExp := Block64512.hpExp813907, ht := by decide },
  { original := ⟨64735, by norm_num⟩, p := 813931, hp := Block64512.hp813931, r := 384991, t := 703573, hrt := by decide, hc1 := Block64512.hc1813931, hpExp := Block64512.hpExp813931, ht := by decide },
  { original := ⟨64736, by norm_num⟩, p := 813931, hp := Block64512.hp813931, r := 410793, t := 287300, hrt := by decide, hc1 := Block64512.hc1813931, hpExp := Block64512.hpExp813931, ht := by decide },
  { original := ⟨64737, by norm_num⟩, p := 813931, hp := Block64512.hp813931, r := 807828, t := 636989, hrt := by decide, hc1 := Block64512.hc1813931, hpExp := Block64512.hpExp813931, ht := by decide },
  { original := ⟨64738, by norm_num⟩, p := 813991, hp := Block64512.hp813991, r := 756437, t := 412238, hrt := by decide, hc1 := Block64512.hc1813991, hpExp := Block64512.hpExp813991, ht := by decide },
  { original := ⟨64739, by norm_num⟩, p := 813997, hp := Block64512.hp813997, r := 515266, t := 706101, hrt := by decide, hc1 := Block64512.hc1813997, hpExp := Block64512.hpExp813997, ht := by decide },
  { original := ⟨64740, by norm_num⟩, p := 814007, hp := Block64512.hp814007, r := 8213, t := 554423, hrt := by decide, hc1 := Block64512.hc1814007, hpExp := Block64512.hpExp814007, ht := by decide },
  { original := ⟨64741, by norm_num⟩, p := 814013, hp := Block64512.hp814013, r := 10132, t := 128916, hrt := by decide, hc1 := Block64512.hc1814013, hpExp := Block64512.hpExp814013, ht := by decide },
  { original := ⟨64742, by norm_num⟩, p := 814013, hp := Block64512.hp814013, r := 102572, t := 144976, hrt := by decide, hc1 := Block64512.hc1814013, hpExp := Block64512.hpExp814013, ht := by decide },
  { original := ⟨64743, by norm_num⟩, p := 814013, hp := Block64512.hp814013, r := 177232, t := 540121, hrt := by decide, hc1 := Block64512.hc1814013, hpExp := Block64512.hpExp814013, ht := by decide },
  { original := ⟨64744, by norm_num⟩, p := 814019, hp := Block64512.hp814019, r := 524940, t := 446740, hrt := by decide, hc1 := Block64512.hc1814019, hpExp := Block64512.hpExp814019, ht := by decide },
  { original := ⟨64745, by norm_num⟩, p := 814031, hp := Block64512.hp814031, r := 114323, t := 26682, hrt := by decide, hc1 := Block64512.hc1814031, hpExp := Block64512.hpExp814031, ht := by decide },
  { original := ⟨64746, by norm_num⟩, p := 814043, hp := Block64512.hp814043, r := 89249, t := 18470, hrt := by decide, hc1 := Block64512.hc1814043, hpExp := Block64512.hpExp814043, ht := by decide },
  { original := ⟨64747, by norm_num⟩, p := 814049, hp := Block64512.hp814049, r := 63110, t := 486665, hrt := by decide, hc1 := Block64512.hc1814049, hpExp := Block64512.hpExp814049, ht := by decide },
  { original := ⟨64748, by norm_num⟩, p := 814061, hp := Block64512.hp814061, r := 697029, t := 510994, hrt := by decide, hc1 := Block64512.hc1814061, hpExp := Block64512.hpExp814061, ht := by decide },
  { original := ⟨64749, by norm_num⟩, p := 814067, hp := Block64512.hp814067, r := 399580, t := 420089, hrt := by decide, hc1 := Block64512.hc1814067, hpExp := Block64512.hpExp814067, ht := by decide },
  { original := ⟨64750, by norm_num⟩, p := 814069, hp := Block64512.hp814069, r := 347758, t := 706973, hrt := by decide, hc1 := Block64512.hc1814069, hpExp := Block64512.hpExp814069, ht := by decide },
  { original := ⟨64751, by norm_num⟩, p := 814097, hp := Block64512.hp814097, r := 267013, t := 216457, hrt := by decide, hc1 := Block64512.hc1814097, hpExp := Block64512.hpExp814097, ht := by decide },
  { original := ⟨64752, by norm_num⟩, p := 814127, hp := Block64512.hp814127, r := 179172, t := 155653, hrt := by decide, hc1 := Block64512.hc1814127, hpExp := Block64512.hpExp814127, ht := by decide },
  { original := ⟨64753, by norm_num⟩, p := 814199, hp := Block64512.hp814199, r := 510072, t := 780920, hrt := by decide, hc1 := Block64512.hc1814199, hpExp := Block64512.hpExp814199, ht := by decide },
  { original := ⟨64754, by norm_num⟩, p := 814211, hp := Block64512.hp814211, r := 28406, t := 622225, hrt := by decide, hc1 := Block64512.hc1814211, hpExp := Block64512.hpExp814211, ht := by decide },
  { original := ⟨64755, by norm_num⟩, p := 814213, hp := Block64512.hp814213, r := 514566, t := 86735, hrt := by decide, hc1 := Block64512.hc1814213, hpExp := Block64512.hpExp814213, ht := by decide },
  { original := ⟨64756, by norm_num⟩, p := 814213, hp := Block64512.hp814213, r := 591034, t := 158705, hrt := by decide, hc1 := Block64512.hc1814213, hpExp := Block64512.hpExp814213, ht := by decide },
  { original := ⟨64757, by norm_num⟩, p := 814213, hp := Block64512.hp814213, r := 744375, t := 568773, hrt := by decide, hc1 := Block64512.hc1814213, hpExp := Block64512.hpExp814213, ht := by decide },
  { original := ⟨64758, by norm_num⟩, p := 814237, hp := Block64512.hp814237, r := 436900, t := 742982, hrt := by decide, hc1 := Block64512.hc1814237, hpExp := Block64512.hpExp814237, ht := by decide },
  { original := ⟨64759, by norm_num⟩, p := 814241, hp := Block64512.hp814241, r := 583517, t := 571845, hrt := by decide, hc1 := Block64512.hc1814241, hpExp := Block64512.hpExp814241, ht := by decide },
  { original := ⟨64760, by norm_num⟩, p := 814279, hp := Block64512.hp814279, r := 246475, t := 293626, hrt := by decide, hc1 := Block64512.hc1814279, hpExp := Block64512.hpExp814279, ht := by decide },
  { original := ⟨64761, by norm_num⟩, p := 814309, hp := Block64512.hp814309, r := 582440, t := 52853, hrt := by decide, hc1 := Block64512.hc1814309, hpExp := Block64512.hpExp814309, ht := by decide },
  { original := ⟨64762, by norm_num⟩, p := 814337, hp := Block64512.hp814337, r := 710838, t := 202198, hrt := by decide, hc1 := Block64512.hc1814337, hpExp := Block64512.hpExp814337, ht := by decide },
  { original := ⟨64763, by norm_num⟩, p := 814367, hp := Block64512.hp814367, r := 275195, t := 11928, hrt := by decide, hc1 := Block64512.hc1814367, hpExp := Block64512.hpExp814367, ht := by decide },
  { original := ⟨64764, by norm_num⟩, p := 814399, hp := Block64512.hp814399, r := 59974, t := 51879, hrt := by decide, hc1 := Block64512.hc1814399, hpExp := Block64512.hpExp814399, ht := by decide },
  { original := ⟨64765, by norm_num⟩, p := 814399, hp := Block64512.hp814399, r := 311266, t := 68727, hrt := by decide, hc1 := Block64512.hc1814399, hpExp := Block64512.hpExp814399, ht := by decide },
  { original := ⟨64766, by norm_num⟩, p := 814399, hp := Block64512.hp814399, r := 781458, t := 693793, hrt := by decide, hc1 := Block64512.hc1814399, hpExp := Block64512.hpExp814399, ht := by decide },
  { original := ⟨64767, by norm_num⟩, p := 814403, hp := Block64512.hp814403, r := 200822, t := 131343, hrt := by decide, hc1 := Block64512.hc1814403, hpExp := Block64512.hpExp814403, ht := by decide },
  { original := ⟨64768, by norm_num⟩, p := 814423, hp := Block64512.hp814423, r := 764179, t := 30948, hrt := by decide, hc1 := Block64512.hc1814423, hpExp := Block64512.hpExp814423, ht := by decide },
  { original := ⟨64769, by norm_num⟩, p := 814447, hp := Block64512.hp814447, r := 340643, t := 600427, hrt := by decide, hc1 := Block64512.hc1814447, hpExp := Block64512.hpExp814447, ht := by decide },
  { original := ⟨64770, by norm_num⟩, p := 814477, hp := Block64512.hp814477, r := 314965, t := 252652, hrt := by decide, hc1 := Block64512.hc1814477, hpExp := Block64512.hpExp814477, ht := by decide },
  { original := ⟨64771, by norm_num⟩, p := 814493, hp := Block64512.hp814493, r := 81785, t := 288781, hrt := by decide, hc1 := Block64512.hc1814493, hpExp := Block64512.hpExp814493, ht := by decide },
  { original := ⟨64772, by norm_num⟩, p := 814531, hp := Block64512.hp814531, r := 297157, t := 176438, hrt := by decide, hc1 := Block64512.hc1814531, hpExp := Block64512.hpExp814531, ht := by decide },
  { original := ⟨64773, by norm_num⟩, p := 814537, hp := Block64512.hp814537, r := 260914, t := 608725, hrt := by decide, hc1 := Block64512.hc1814537, hpExp := Block64512.hpExp814537, ht := by decide },
  { original := ⟨64774, by norm_num⟩, p := 814559, hp := Block64512.hp814559, r := 71744, t := 86833, hrt := by decide, hc1 := Block64512.hc1814559, hpExp := Block64512.hpExp814559, ht := by decide },
  { original := ⟨64775, by norm_num⟩, p := 814577, hp := Block64512.hp814577, r := 187284, t := 658388, hrt := by decide, hc1 := Block64512.hc1814577, hpExp := Block64512.hpExp814577, ht := by decide },
  { original := ⟨64776, by norm_num⟩, p := 814579, hp := Block64512.hp814579, r := 748624, t := 81497, hrt := by decide, hc1 := Block64512.hc1814579, hpExp := Block64512.hpExp814579, ht := by decide },
  { original := ⟨64777, by norm_num⟩, p := 814601, hp := Block64512.hp814601, r := 120582, t := 267717, hrt := by decide, hc1 := Block64512.hc1814601, hpExp := Block64512.hpExp814601, ht := by decide },
  { original := ⟨64778, by norm_num⟩, p := 814603, hp := Block64512.hp814603, r := 209470, t := 646, hrt := by decide, hc1 := Block64512.hc1814603, hpExp := Block64512.hpExp814603, ht := by decide },
  { original := ⟨64779, by norm_num⟩, p := 814609, hp := Block64512.hp814609, r := 408725, t := 345819, hrt := by decide, hc1 := Block64512.hc1814609, hpExp := Block64512.hpExp814609, ht := by decide },
  { original := ⟨64780, by norm_num⟩, p := 814631, hp := Block64512.hp814631, r := 35735, t := 413404, hrt := by decide, hc1 := Block64512.hc1814631, hpExp := Block64512.hpExp814631, ht := by decide },
  { original := ⟨64781, by norm_num⟩, p := 814631, hp := Block64512.hp814631, r := 171560, t := 340789, hrt := by decide, hc1 := Block64512.hc1814631, hpExp := Block64512.hpExp814631, ht := by decide },
  { original := ⟨64782, by norm_num⟩, p := 814631, hp := Block64512.hp814631, r := 209293, t := 60438, hrt := by decide, hc1 := Block64512.hc1814631, hpExp := Block64512.hpExp814631, ht := by decide },
  { original := ⟨64783, by norm_num⟩, p := 814633, hp := Block64512.hp814633, r := 454351, t := 611935, hrt := by decide, hc1 := Block64512.hc1814633, hpExp := Block64512.hpExp814633, ht := by decide },
  { original := ⟨64784, by norm_num⟩, p := 814643, hp := Block64512.hp814643, r := 473557, t := 249537, hrt := by decide, hc1 := Block64512.hc1814643, hpExp := Block64512.hpExp814643, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime64512 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert64512 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert64512_original : CertSeq 64512 cert64512 := by intro i; fin_cases i <;> rfl

theorem cert64512_rawRoot (i : Fin 256) : rawEval (cert64512 i).p (cert64512 i).r = 0 := by
  exact cert_rawRoot (cert64512 i)

@[simp] theorem prime64512_absNorm (i : Fin 256) :
    (prime64512 i).asIdeal.absNorm = (cert64512 i).p := by
  simp [prime64512]

@[simp] theorem prime64512_inertiaDeg (i : Fin 256) :
    (prime64512 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime64512]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert64512_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert64512_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime64512_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime64512_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
