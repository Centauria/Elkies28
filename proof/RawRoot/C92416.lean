import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block92416
theorem hp1195421 : Nat.Prime 1195421 := by norm_num
theorem hc11195421 : (K28Cubic.c1 : ZMod 1195421) ≠ 0 := by decide
theorem hpExp1195421 : ¬ 1195421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1195421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1195429 : Nat.Prime 1195429 := by norm_num
theorem hc11195429 : (K28Cubic.c1 : ZMod 1195429) ≠ 0 := by decide
theorem hpExp1195429 : ¬ 1195429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1195429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1195459 : Nat.Prime 1195459 := by norm_num
theorem hc11195459 : (K28Cubic.c1 : ZMod 1195459) ≠ 0 := by decide
theorem hpExp1195459 : ¬ 1195459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1195459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1195543 : Nat.Prime 1195543 := by norm_num
theorem hc11195543 : (K28Cubic.c1 : ZMod 1195543) ≠ 0 := by decide
theorem hpExp1195543 : ¬ 1195543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1195543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1195547 : Nat.Prime 1195547 := by norm_num
theorem hc11195547 : (K28Cubic.c1 : ZMod 1195547) ≠ 0 := by decide
theorem hpExp1195547 : ¬ 1195547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1195547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1195549 : Nat.Prime 1195549 := by norm_num
theorem hc11195549 : (K28Cubic.c1 : ZMod 1195549) ≠ 0 := by decide
theorem hpExp1195549 : ¬ 1195549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1195549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1195561 : Nat.Prime 1195561 := by norm_num
theorem hc11195561 : (K28Cubic.c1 : ZMod 1195561) ≠ 0 := by decide
theorem hpExp1195561 : ¬ 1195561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1195561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1195567 : Nat.Prime 1195567 := by norm_num
theorem hc11195567 : (K28Cubic.c1 : ZMod 1195567) ≠ 0 := by decide
theorem hpExp1195567 : ¬ 1195567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1195567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1195589 : Nat.Prime 1195589 := by norm_num
theorem hc11195589 : (K28Cubic.c1 : ZMod 1195589) ≠ 0 := by decide
theorem hpExp1195589 : ¬ 1195589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1195589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1195669 : Nat.Prime 1195669 := by norm_num
theorem hc11195669 : (K28Cubic.c1 : ZMod 1195669) ≠ 0 := by decide
theorem hpExp1195669 : ¬ 1195669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1195669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1195673 : Nat.Prime 1195673 := by norm_num
theorem hc11195673 : (K28Cubic.c1 : ZMod 1195673) ≠ 0 := by decide
theorem hpExp1195673 : ¬ 1195673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1195673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1195681 : Nat.Prime 1195681 := by norm_num
theorem hc11195681 : (K28Cubic.c1 : ZMod 1195681) ≠ 0 := by decide
theorem hpExp1195681 : ¬ 1195681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1195681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1195693 : Nat.Prime 1195693 := by norm_num
theorem hc11195693 : (K28Cubic.c1 : ZMod 1195693) ≠ 0 := by decide
theorem hpExp1195693 : ¬ 1195693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1195693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1195709 : Nat.Prime 1195709 := by norm_num
theorem hc11195709 : (K28Cubic.c1 : ZMod 1195709) ≠ 0 := by decide
theorem hpExp1195709 : ¬ 1195709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1195709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1195721 : Nat.Prime 1195721 := by norm_num
theorem hc11195721 : (K28Cubic.c1 : ZMod 1195721) ≠ 0 := by decide
theorem hpExp1195721 : ¬ 1195721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1195721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1195723 : Nat.Prime 1195723 := by norm_num
theorem hc11195723 : (K28Cubic.c1 : ZMod 1195723) ≠ 0 := by decide
theorem hpExp1195723 : ¬ 1195723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1195723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1195751 : Nat.Prime 1195751 := by norm_num
theorem hc11195751 : (K28Cubic.c1 : ZMod 1195751) ≠ 0 := by decide
theorem hpExp1195751 : ¬ 1195751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1195751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1195759 : Nat.Prime 1195759 := by norm_num
theorem hc11195759 : (K28Cubic.c1 : ZMod 1195759) ≠ 0 := by decide
theorem hpExp1195759 : ¬ 1195759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1195759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1195771 : Nat.Prime 1195771 := by norm_num
theorem hc11195771 : (K28Cubic.c1 : ZMod 1195771) ≠ 0 := by decide
theorem hpExp1195771 : ¬ 1195771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1195771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1195801 : Nat.Prime 1195801 := by norm_num
theorem hc11195801 : (K28Cubic.c1 : ZMod 1195801) ≠ 0 := by decide
theorem hpExp1195801 : ¬ 1195801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1195801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1195807 : Nat.Prime 1195807 := by norm_num
theorem hc11195807 : (K28Cubic.c1 : ZMod 1195807) ≠ 0 := by decide
theorem hpExp1195807 : ¬ 1195807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1195807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1195811 : Nat.Prime 1195811 := by norm_num
theorem hc11195811 : (K28Cubic.c1 : ZMod 1195811) ≠ 0 := by decide
theorem hpExp1195811 : ¬ 1195811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1195811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1195837 : Nat.Prime 1195837 := by norm_num
theorem hc11195837 : (K28Cubic.c1 : ZMod 1195837) ≠ 0 := by decide
theorem hpExp1195837 : ¬ 1195837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1195837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1195849 : Nat.Prime 1195849 := by norm_num
theorem hc11195849 : (K28Cubic.c1 : ZMod 1195849) ≠ 0 := by decide
theorem hpExp1195849 : ¬ 1195849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1195849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1195891 : Nat.Prime 1195891 := by norm_num
theorem hc11195891 : (K28Cubic.c1 : ZMod 1195891) ≠ 0 := by decide
theorem hpExp1195891 : ¬ 1195891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1195891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1195897 : Nat.Prime 1195897 := by norm_num
theorem hc11195897 : (K28Cubic.c1 : ZMod 1195897) ≠ 0 := by decide
theorem hpExp1195897 : ¬ 1195897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1195897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1195907 : Nat.Prime 1195907 := by norm_num
theorem hc11195907 : (K28Cubic.c1 : ZMod 1195907) ≠ 0 := by decide
theorem hpExp1195907 : ¬ 1195907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1195907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1195927 : Nat.Prime 1195927 := by norm_num
theorem hc11195927 : (K28Cubic.c1 : ZMod 1195927) ≠ 0 := by decide
theorem hpExp1195927 : ¬ 1195927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1195927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1195979 : Nat.Prime 1195979 := by norm_num
theorem hc11195979 : (K28Cubic.c1 : ZMod 1195979) ≠ 0 := by decide
theorem hpExp1195979 : ¬ 1195979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1195979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1195991 : Nat.Prime 1195991 := by norm_num
theorem hc11195991 : (K28Cubic.c1 : ZMod 1195991) ≠ 0 := by decide
theorem hpExp1195991 : ¬ 1195991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1195991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1196003 : Nat.Prime 1196003 := by norm_num
theorem hc11196003 : (K28Cubic.c1 : ZMod 1196003) ≠ 0 := by decide
theorem hpExp1196003 : ¬ 1196003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1196003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1196029 : Nat.Prime 1196029 := by norm_num
theorem hc11196029 : (K28Cubic.c1 : ZMod 1196029) ≠ 0 := by decide
theorem hpExp1196029 : ¬ 1196029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1196029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1196059 : Nat.Prime 1196059 := by norm_num
theorem hc11196059 : (K28Cubic.c1 : ZMod 1196059) ≠ 0 := by decide
theorem hpExp1196059 : ¬ 1196059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1196059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1196087 : Nat.Prime 1196087 := by norm_num
theorem hc11196087 : (K28Cubic.c1 : ZMod 1196087) ≠ 0 := by decide
theorem hpExp1196087 : ¬ 1196087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1196087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1196089 : Nat.Prime 1196089 := by norm_num
theorem hc11196089 : (K28Cubic.c1 : ZMod 1196089) ≠ 0 := by decide
theorem hpExp1196089 : ¬ 1196089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1196089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1196123 : Nat.Prime 1196123 := by norm_num
theorem hc11196123 : (K28Cubic.c1 : ZMod 1196123) ≠ 0 := by decide
theorem hpExp1196123 : ¬ 1196123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1196123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1196141 : Nat.Prime 1196141 := by norm_num
theorem hc11196141 : (K28Cubic.c1 : ZMod 1196141) ≠ 0 := by decide
theorem hpExp1196141 : ¬ 1196141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1196141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1196201 : Nat.Prime 1196201 := by norm_num
theorem hc11196201 : (K28Cubic.c1 : ZMod 1196201) ≠ 0 := by decide
theorem hpExp1196201 : ¬ 1196201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1196201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1196219 : Nat.Prime 1196219 := by norm_num
theorem hc11196219 : (K28Cubic.c1 : ZMod 1196219) ≠ 0 := by decide
theorem hpExp1196219 : ¬ 1196219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1196219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1196231 : Nat.Prime 1196231 := by norm_num
theorem hc11196231 : (K28Cubic.c1 : ZMod 1196231) ≠ 0 := by decide
theorem hpExp1196231 : ¬ 1196231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1196231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1196269 : Nat.Prime 1196269 := by norm_num
theorem hc11196269 : (K28Cubic.c1 : ZMod 1196269) ≠ 0 := by decide
theorem hpExp1196269 : ¬ 1196269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1196269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1196287 : Nat.Prime 1196287 := by norm_num
theorem hc11196287 : (K28Cubic.c1 : ZMod 1196287) ≠ 0 := by decide
theorem hpExp1196287 : ¬ 1196287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1196287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1196309 : Nat.Prime 1196309 := by norm_num
theorem hc11196309 : (K28Cubic.c1 : ZMod 1196309) ≠ 0 := by decide
theorem hpExp1196309 : ¬ 1196309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1196309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1196323 : Nat.Prime 1196323 := by norm_num
theorem hc11196323 : (K28Cubic.c1 : ZMod 1196323) ≠ 0 := by decide
theorem hpExp1196323 : ¬ 1196323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1196323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1196399 : Nat.Prime 1196399 := by norm_num
theorem hc11196399 : (K28Cubic.c1 : ZMod 1196399) ≠ 0 := by decide
theorem hpExp1196399 : ¬ 1196399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1196399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1196413 : Nat.Prime 1196413 := by norm_num
theorem hc11196413 : (K28Cubic.c1 : ZMod 1196413) ≠ 0 := by decide
theorem hpExp1196413 : ¬ 1196413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1196413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1196471 : Nat.Prime 1196471 := by norm_num
theorem hc11196471 : (K28Cubic.c1 : ZMod 1196471) ≠ 0 := by decide
theorem hpExp1196471 : ¬ 1196471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1196471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1196491 : Nat.Prime 1196491 := by norm_num
theorem hc11196491 : (K28Cubic.c1 : ZMod 1196491) ≠ 0 := by decide
theorem hpExp1196491 : ¬ 1196491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1196491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1196521 : Nat.Prime 1196521 := by norm_num
theorem hc11196521 : (K28Cubic.c1 : ZMod 1196521) ≠ 0 := by decide
theorem hpExp1196521 : ¬ 1196521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1196521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1196537 : Nat.Prime 1196537 := by norm_num
theorem hc11196537 : (K28Cubic.c1 : ZMod 1196537) ≠ 0 := by decide
theorem hpExp1196537 : ¬ 1196537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1196537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1196539 : Nat.Prime 1196539 := by norm_num
theorem hc11196539 : (K28Cubic.c1 : ZMod 1196539) ≠ 0 := by decide
theorem hpExp1196539 : ¬ 1196539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1196539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1196593 : Nat.Prime 1196593 := by norm_num
theorem hc11196593 : (K28Cubic.c1 : ZMod 1196593) ≠ 0 := by decide
theorem hpExp1196593 : ¬ 1196593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1196593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1196603 : Nat.Prime 1196603 := by norm_num
theorem hc11196603 : (K28Cubic.c1 : ZMod 1196603) ≠ 0 := by decide
theorem hpExp1196603 : ¬ 1196603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1196603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1196609 : Nat.Prime 1196609 := by norm_num
theorem hc11196609 : (K28Cubic.c1 : ZMod 1196609) ≠ 0 := by decide
theorem hpExp1196609 : ¬ 1196609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1196609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1196633 : Nat.Prime 1196633 := by norm_num
theorem hc11196633 : (K28Cubic.c1 : ZMod 1196633) ≠ 0 := by decide
theorem hpExp1196633 : ¬ 1196633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1196633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1196683 : Nat.Prime 1196683 := by norm_num
theorem hc11196683 : (K28Cubic.c1 : ZMod 1196683) ≠ 0 := by decide
theorem hpExp1196683 : ¬ 1196683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1196683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1196707 : Nat.Prime 1196707 := by norm_num
theorem hc11196707 : (K28Cubic.c1 : ZMod 1196707) ≠ 0 := by decide
theorem hpExp1196707 : ¬ 1196707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1196707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1196731 : Nat.Prime 1196731 := by norm_num
theorem hc11196731 : (K28Cubic.c1 : ZMod 1196731) ≠ 0 := by decide
theorem hpExp1196731 : ¬ 1196731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1196731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1196773 : Nat.Prime 1196773 := by norm_num
theorem hc11196773 : (K28Cubic.c1 : ZMod 1196773) ≠ 0 := by decide
theorem hpExp1196773 : ¬ 1196773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1196773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1196813 : Nat.Prime 1196813 := by norm_num
theorem hc11196813 : (K28Cubic.c1 : ZMod 1196813) ≠ 0 := by decide
theorem hpExp1196813 : ¬ 1196813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1196813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1196843 : Nat.Prime 1196843 := by norm_num
theorem hc11196843 : (K28Cubic.c1 : ZMod 1196843) ≠ 0 := by decide
theorem hpExp1196843 : ¬ 1196843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1196843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1196857 : Nat.Prime 1196857 := by norm_num
theorem hc11196857 : (K28Cubic.c1 : ZMod 1196857) ≠ 0 := by decide
theorem hpExp1196857 : ¬ 1196857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1196857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1196861 : Nat.Prime 1196861 := by norm_num
theorem hc11196861 : (K28Cubic.c1 : ZMod 1196861) ≠ 0 := by decide
theorem hpExp1196861 : ¬ 1196861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1196861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1196863 : Nat.Prime 1196863 := by norm_num
theorem hc11196863 : (K28Cubic.c1 : ZMod 1196863) ≠ 0 := by decide
theorem hpExp1196863 : ¬ 1196863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1196863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1196869 : Nat.Prime 1196869 := by norm_num
theorem hc11196869 : (K28Cubic.c1 : ZMod 1196869) ≠ 0 := by decide
theorem hpExp1196869 : ¬ 1196869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1196869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1196873 : Nat.Prime 1196873 := by norm_num
theorem hc11196873 : (K28Cubic.c1 : ZMod 1196873) ≠ 0 := by decide
theorem hpExp1196873 : ¬ 1196873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1196873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1196891 : Nat.Prime 1196891 := by norm_num
theorem hc11196891 : (K28Cubic.c1 : ZMod 1196891) ≠ 0 := by decide
theorem hpExp1196891 : ¬ 1196891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1196891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1196911 : Nat.Prime 1196911 := by norm_num
theorem hc11196911 : (K28Cubic.c1 : ZMod 1196911) ≠ 0 := by decide
theorem hpExp1196911 : ¬ 1196911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1196911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1196927 : Nat.Prime 1196927 := by norm_num
theorem hc11196927 : (K28Cubic.c1 : ZMod 1196927) ≠ 0 := by decide
theorem hpExp1196927 : ¬ 1196927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1196927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1196939 : Nat.Prime 1196939 := by norm_num
theorem hc11196939 : (K28Cubic.c1 : ZMod 1196939) ≠ 0 := by decide
theorem hpExp1196939 : ¬ 1196939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1196939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1196999 : Nat.Prime 1196999 := by norm_num
theorem hc11196999 : (K28Cubic.c1 : ZMod 1196999) ≠ 0 := by decide
theorem hpExp1196999 : ¬ 1196999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1196999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1197013 : Nat.Prime 1197013 := by norm_num
theorem hc11197013 : (K28Cubic.c1 : ZMod 1197013) ≠ 0 := by decide
theorem hpExp1197013 : ¬ 1197013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1197013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1197017 : Nat.Prime 1197017 := by norm_num
theorem hc11197017 : (K28Cubic.c1 : ZMod 1197017) ≠ 0 := by decide
theorem hpExp1197017 : ¬ 1197017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1197017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1197029 : Nat.Prime 1197029 := by norm_num
theorem hc11197029 : (K28Cubic.c1 : ZMod 1197029) ≠ 0 := by decide
theorem hpExp1197029 : ¬ 1197029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1197029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1197059 : Nat.Prime 1197059 := by norm_num
theorem hc11197059 : (K28Cubic.c1 : ZMod 1197059) ≠ 0 := by decide
theorem hpExp1197059 : ¬ 1197059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1197059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1197067 : Nat.Prime 1197067 := by norm_num
theorem hc11197067 : (K28Cubic.c1 : ZMod 1197067) ≠ 0 := by decide
theorem hpExp1197067 : ¬ 1197067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1197067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1197073 : Nat.Prime 1197073 := by norm_num
theorem hc11197073 : (K28Cubic.c1 : ZMod 1197073) ≠ 0 := by decide
theorem hpExp1197073 : ¬ 1197073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1197073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1197103 : Nat.Prime 1197103 := by norm_num
theorem hc11197103 : (K28Cubic.c1 : ZMod 1197103) ≠ 0 := by decide
theorem hpExp1197103 : ¬ 1197103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1197103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1197121 : Nat.Prime 1197121 := by norm_num
theorem hc11197121 : (K28Cubic.c1 : ZMod 1197121) ≠ 0 := by decide
theorem hpExp1197121 : ¬ 1197121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1197121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1197167 : Nat.Prime 1197167 := by norm_num
theorem hc11197167 : (K28Cubic.c1 : ZMod 1197167) ≠ 0 := by decide
theorem hpExp1197167 : ¬ 1197167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1197167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1197181 : Nat.Prime 1197181 := by norm_num
theorem hc11197181 : (K28Cubic.c1 : ZMod 1197181) ≠ 0 := by decide
theorem hpExp1197181 : ¬ 1197181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1197181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1197187 : Nat.Prime 1197187 := by norm_num
theorem hc11197187 : (K28Cubic.c1 : ZMod 1197187) ≠ 0 := by decide
theorem hpExp1197187 : ¬ 1197187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1197187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1197193 : Nat.Prime 1197193 := by norm_num
theorem hc11197193 : (K28Cubic.c1 : ZMod 1197193) ≠ 0 := by decide
theorem hpExp1197193 : ¬ 1197193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1197193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1197197 : Nat.Prime 1197197 := by norm_num
theorem hc11197197 : (K28Cubic.c1 : ZMod 1197197) ≠ 0 := by decide
theorem hpExp1197197 : ¬ 1197197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1197197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1197221 : Nat.Prime 1197221 := by norm_num
theorem hc11197221 : (K28Cubic.c1 : ZMod 1197221) ≠ 0 := by decide
theorem hpExp1197221 : ¬ 1197221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1197221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1197239 : Nat.Prime 1197239 := by norm_num
theorem hc11197239 : (K28Cubic.c1 : ZMod 1197239) ≠ 0 := by decide
theorem hpExp1197239 : ¬ 1197239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1197239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1197257 : Nat.Prime 1197257 := by norm_num
theorem hc11197257 : (K28Cubic.c1 : ZMod 1197257) ≠ 0 := by decide
theorem hpExp1197257 : ¬ 1197257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1197257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1197269 : Nat.Prime 1197269 := by norm_num
theorem hc11197269 : (K28Cubic.c1 : ZMod 1197269) ≠ 0 := by decide
theorem hpExp1197269 : ¬ 1197269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1197269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1197277 : Nat.Prime 1197277 := by norm_num
theorem hc11197277 : (K28Cubic.c1 : ZMod 1197277) ≠ 0 := by decide
theorem hpExp1197277 : ¬ 1197277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1197277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1197289 : Nat.Prime 1197289 := by norm_num
theorem hc11197289 : (K28Cubic.c1 : ZMod 1197289) ≠ 0 := by decide
theorem hpExp1197289 : ¬ 1197289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1197289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1197337 : Nat.Prime 1197337 := by norm_num
theorem hc11197337 : (K28Cubic.c1 : ZMod 1197337) ≠ 0 := by decide
theorem hpExp1197337 : ¬ 1197337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1197337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1197347 : Nat.Prime 1197347 := by norm_num
theorem hc11197347 : (K28Cubic.c1 : ZMod 1197347) ≠ 0 := by decide
theorem hpExp1197347 : ¬ 1197347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1197347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1197349 : Nat.Prime 1197349 := by norm_num
theorem hc11197349 : (K28Cubic.c1 : ZMod 1197349) ≠ 0 := by decide
theorem hpExp1197349 : ¬ 1197349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1197349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1197359 : Nat.Prime 1197359 := by norm_num
theorem hc11197359 : (K28Cubic.c1 : ZMod 1197359) ≠ 0 := by decide
theorem hpExp1197359 : ¬ 1197359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1197359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1197367 : Nat.Prime 1197367 := by norm_num
theorem hc11197367 : (K28Cubic.c1 : ZMod 1197367) ≠ 0 := by decide
theorem hpExp1197367 : ¬ 1197367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1197367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1197389 : Nat.Prime 1197389 := by norm_num
theorem hc11197389 : (K28Cubic.c1 : ZMod 1197389) ≠ 0 := by decide
theorem hpExp1197389 : ¬ 1197389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1197389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1197409 : Nat.Prime 1197409 := by norm_num
theorem hc11197409 : (K28Cubic.c1 : ZMod 1197409) ≠ 0 := by decide
theorem hpExp1197409 : ¬ 1197409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1197409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1197451 : Nat.Prime 1197451 := by norm_num
theorem hc11197451 : (K28Cubic.c1 : ZMod 1197451) ≠ 0 := by decide
theorem hpExp1197451 : ¬ 1197451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1197451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1197527 : Nat.Prime 1197527 := by norm_num
theorem hc11197527 : (K28Cubic.c1 : ZMod 1197527) ≠ 0 := by decide
theorem hpExp1197527 : ¬ 1197527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1197527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1197571 : Nat.Prime 1197571 := by norm_num
theorem hc11197571 : (K28Cubic.c1 : ZMod 1197571) ≠ 0 := by decide
theorem hpExp1197571 : ¬ 1197571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1197571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1197577 : Nat.Prime 1197577 := by norm_num
theorem hc11197577 : (K28Cubic.c1 : ZMod 1197577) ≠ 0 := by decide
theorem hpExp1197577 : ¬ 1197577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1197577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1197601 : Nat.Prime 1197601 := by norm_num
theorem hc11197601 : (K28Cubic.c1 : ZMod 1197601) ≠ 0 := by decide
theorem hpExp1197601 : ¬ 1197601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1197601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1197617 : Nat.Prime 1197617 := by norm_num
theorem hc11197617 : (K28Cubic.c1 : ZMod 1197617) ≠ 0 := by decide
theorem hpExp1197617 : ¬ 1197617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1197617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1197619 : Nat.Prime 1197619 := by norm_num
theorem hc11197619 : (K28Cubic.c1 : ZMod 1197619) ≠ 0 := by decide
theorem hpExp1197619 : ¬ 1197619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1197619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1197739 : Nat.Prime 1197739 := by norm_num
theorem hc11197739 : (K28Cubic.c1 : ZMod 1197739) ≠ 0 := by decide
theorem hpExp1197739 : ¬ 1197739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1197739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1197743 : Nat.Prime 1197743 := by norm_num
theorem hc11197743 : (K28Cubic.c1 : ZMod 1197743) ≠ 0 := by decide
theorem hpExp1197743 : ¬ 1197743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1197743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1197751 : Nat.Prime 1197751 := by norm_num
theorem hc11197751 : (K28Cubic.c1 : ZMod 1197751) ≠ 0 := by decide
theorem hpExp1197751 : ¬ 1197751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1197751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1197767 : Nat.Prime 1197767 := by norm_num
theorem hc11197767 : (K28Cubic.c1 : ZMod 1197767) ≠ 0 := by decide
theorem hpExp1197767 : ¬ 1197767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1197767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1197799 : Nat.Prime 1197799 := by norm_num
theorem hc11197799 : (K28Cubic.c1 : ZMod 1197799) ≠ 0 := by decide
theorem hpExp1197799 : ¬ 1197799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1197799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1197829 : Nat.Prime 1197829 := by norm_num
theorem hc11197829 : (K28Cubic.c1 : ZMod 1197829) ≠ 0 := by decide
theorem hpExp1197829 : ¬ 1197829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1197829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1197881 : Nat.Prime 1197881 := by norm_num
theorem hc11197881 : (K28Cubic.c1 : ZMod 1197881) ≠ 0 := by decide
theorem hpExp1197881 : ¬ 1197881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1197881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1197901 : Nat.Prime 1197901 := by norm_num
theorem hc11197901 : (K28Cubic.c1 : ZMod 1197901) ≠ 0 := by decide
theorem hpExp1197901 : ¬ 1197901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1197901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1197907 : Nat.Prime 1197907 := by norm_num
theorem hc11197907 : (K28Cubic.c1 : ZMod 1197907) ≠ 0 := by decide
theorem hpExp1197907 : ¬ 1197907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1197907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1197923 : Nat.Prime 1197923 := by norm_num
theorem hc11197923 : (K28Cubic.c1 : ZMod 1197923) ≠ 0 := by decide
theorem hpExp1197923 : ¬ 1197923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1197923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1197941 : Nat.Prime 1197941 := by norm_num
theorem hc11197941 : (K28Cubic.c1 : ZMod 1197941) ≠ 0 := by decide
theorem hpExp1197941 : ¬ 1197941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1197941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1197947 : Nat.Prime 1197947 := by norm_num
theorem hc11197947 : (K28Cubic.c1 : ZMod 1197947) ≠ 0 := by decide
theorem hpExp1197947 : ¬ 1197947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1197947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1197953 : Nat.Prime 1197953 := by norm_num
theorem hc11197953 : (K28Cubic.c1 : ZMod 1197953) ≠ 0 := by decide
theorem hpExp1197953 : ¬ 1197953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1197953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1197997 : Nat.Prime 1197997 := by norm_num
theorem hc11197997 : (K28Cubic.c1 : ZMod 1197997) ≠ 0 := by decide
theorem hpExp1197997 : ¬ 1197997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1197997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1198013 : Nat.Prime 1198013 := by norm_num
theorem hc11198013 : (K28Cubic.c1 : ZMod 1198013) ≠ 0 := by decide
theorem hpExp1198013 : ¬ 1198013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1198013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1198049 : Nat.Prime 1198049 := by norm_num
theorem hc11198049 : (K28Cubic.c1 : ZMod 1198049) ≠ 0 := by decide
theorem hpExp1198049 : ¬ 1198049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1198049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1198063 : Nat.Prime 1198063 := by norm_num
theorem hc11198063 : (K28Cubic.c1 : ZMod 1198063) ≠ 0 := by decide
theorem hpExp1198063 : ¬ 1198063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1198063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1198069 : Nat.Prime 1198069 := by norm_num
theorem hc11198069 : (K28Cubic.c1 : ZMod 1198069) ≠ 0 := by decide
theorem hpExp1198069 : ¬ 1198069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1198069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1198073 : Nat.Prime 1198073 := by norm_num
theorem hc11198073 : (K28Cubic.c1 : ZMod 1198073) ≠ 0 := by decide
theorem hpExp1198073 : ¬ 1198073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1198073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1198123 : Nat.Prime 1198123 := by norm_num
theorem hc11198123 : (K28Cubic.c1 : ZMod 1198123) ≠ 0 := by decide
theorem hpExp1198123 : ¬ 1198123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1198123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1198157 : Nat.Prime 1198157 := by norm_num
theorem hc11198157 : (K28Cubic.c1 : ZMod 1198157) ≠ 0 := by decide
theorem hpExp1198157 : ¬ 1198157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1198157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1198189 : Nat.Prime 1198189 := by norm_num
theorem hc11198189 : (K28Cubic.c1 : ZMod 1198189) ≠ 0 := by decide
theorem hpExp1198189 : ¬ 1198189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1198189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1198201 : Nat.Prime 1198201 := by norm_num
theorem hc11198201 : (K28Cubic.c1 : ZMod 1198201) ≠ 0 := by decide
theorem hpExp1198201 : ¬ 1198201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1198201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1198217 : Nat.Prime 1198217 := by norm_num
theorem hc11198217 : (K28Cubic.c1 : ZMod 1198217) ≠ 0 := by decide
theorem hpExp1198217 : ¬ 1198217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1198217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1198229 : Nat.Prime 1198229 := by norm_num
theorem hc11198229 : (K28Cubic.c1 : ZMod 1198229) ≠ 0 := by decide
theorem hpExp1198229 : ¬ 1198229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1198229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1198259 : Nat.Prime 1198259 := by norm_num
theorem hc11198259 : (K28Cubic.c1 : ZMod 1198259) ≠ 0 := by decide
theorem hpExp1198259 : ¬ 1198259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1198259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1198261 : Nat.Prime 1198261 := by norm_num
theorem hc11198261 : (K28Cubic.c1 : ZMod 1198261) ≠ 0 := by decide
theorem hpExp1198261 : ¬ 1198261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1198261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1198289 : Nat.Prime 1198289 := by norm_num
theorem hc11198289 : (K28Cubic.c1 : ZMod 1198289) ≠ 0 := by decide
theorem hpExp1198289 : ¬ 1198289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1198289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1198291 : Nat.Prime 1198291 := by norm_num
theorem hc11198291 : (K28Cubic.c1 : ZMod 1198291) ≠ 0 := by decide
theorem hpExp1198291 : ¬ 1198291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1198291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1198303 : Nat.Prime 1198303 := by norm_num
theorem hc11198303 : (K28Cubic.c1 : ZMod 1198303) ≠ 0 := by decide
theorem hpExp1198303 : ¬ 1198303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1198303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1198321 : Nat.Prime 1198321 := by norm_num
theorem hc11198321 : (K28Cubic.c1 : ZMod 1198321) ≠ 0 := by decide
theorem hpExp1198321 : ¬ 1198321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1198321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1198343 : Nat.Prime 1198343 := by norm_num
theorem hc11198343 : (K28Cubic.c1 : ZMod 1198343) ≠ 0 := by decide
theorem hpExp1198343 : ¬ 1198343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1198343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1198363 : Nat.Prime 1198363 := by norm_num
theorem hc11198363 : (K28Cubic.c1 : ZMod 1198363) ≠ 0 := by decide
theorem hpExp1198363 : ¬ 1198363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1198363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1198399 : Nat.Prime 1198399 := by norm_num
theorem hc11198399 : (K28Cubic.c1 : ZMod 1198399) ≠ 0 := by decide
theorem hpExp1198399 : ¬ 1198399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1198399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1198411 : Nat.Prime 1198411 := by norm_num
theorem hc11198411 : (K28Cubic.c1 : ZMod 1198411) ≠ 0 := by decide
theorem hpExp1198411 : ¬ 1198411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1198411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1198447 : Nat.Prime 1198447 := by norm_num
theorem hc11198447 : (K28Cubic.c1 : ZMod 1198447) ≠ 0 := by decide
theorem hpExp1198447 : ¬ 1198447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1198447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1198481 : Nat.Prime 1198481 := by norm_num
theorem hc11198481 : (K28Cubic.c1 : ZMod 1198481) ≠ 0 := by decide
theorem hpExp1198481 : ¬ 1198481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1198481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1198511 : Nat.Prime 1198511 := by norm_num
theorem hc11198511 : (K28Cubic.c1 : ZMod 1198511) ≠ 0 := by decide
theorem hpExp1198511 : ¬ 1198511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1198511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1198523 : Nat.Prime 1198523 := by norm_num
theorem hc11198523 : (K28Cubic.c1 : ZMod 1198523) ≠ 0 := by decide
theorem hpExp1198523 : ¬ 1198523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1198523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1198583 : Nat.Prime 1198583 := by norm_num
theorem hc11198583 : (K28Cubic.c1 : ZMod 1198583) ≠ 0 := by decide
theorem hpExp1198583 : ¬ 1198583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1198583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1198621 : Nat.Prime 1198621 := by norm_num
theorem hc11198621 : (K28Cubic.c1 : ZMod 1198621) ≠ 0 := by decide
theorem hpExp1198621 : ¬ 1198621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1198621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1198643 : Nat.Prime 1198643 := by norm_num
theorem hc11198643 : (K28Cubic.c1 : ZMod 1198643) ≠ 0 := by decide
theorem hpExp1198643 : ¬ 1198643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1198643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1198651 : Nat.Prime 1198651 := by norm_num
theorem hc11198651 : (K28Cubic.c1 : ZMod 1198651) ≠ 0 := by decide
theorem hpExp1198651 : ¬ 1198651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1198651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1198661 : Nat.Prime 1198661 := by norm_num
theorem hc11198661 : (K28Cubic.c1 : ZMod 1198661) ≠ 0 := by decide
theorem hpExp1198661 : ¬ 1198661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1198661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1198669 : Nat.Prime 1198669 := by norm_num
theorem hc11198669 : (K28Cubic.c1 : ZMod 1198669) ≠ 0 := by decide
theorem hpExp1198669 : ¬ 1198669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1198669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1198727 : Nat.Prime 1198727 := by norm_num
theorem hc11198727 : (K28Cubic.c1 : ZMod 1198727) ≠ 0 := by decide
theorem hpExp1198727 : ¬ 1198727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1198727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1198751 : Nat.Prime 1198751 := by norm_num
theorem hc11198751 : (K28Cubic.c1 : ZMod 1198751) ≠ 0 := by decide
theorem hpExp1198751 : ¬ 1198751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1198751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1198793 : Nat.Prime 1198793 := by norm_num
theorem hc11198793 : (K28Cubic.c1 : ZMod 1198793) ≠ 0 := by decide
theorem hpExp1198793 : ¬ 1198793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1198793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1198811 : Nat.Prime 1198811 := by norm_num
theorem hc11198811 : (K28Cubic.c1 : ZMod 1198811) ≠ 0 := by decide
theorem hpExp1198811 : ¬ 1198811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1198811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1198819 : Nat.Prime 1198819 := by norm_num
theorem hc11198819 : (K28Cubic.c1 : ZMod 1198819) ≠ 0 := by decide
theorem hpExp1198819 : ¬ 1198819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1198819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1198877 : Nat.Prime 1198877 := by norm_num
theorem hc11198877 : (K28Cubic.c1 : ZMod 1198877) ≠ 0 := by decide
theorem hpExp1198877 : ¬ 1198877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1198877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1198927 : Nat.Prime 1198927 := by norm_num
theorem hc11198927 : (K28Cubic.c1 : ZMod 1198927) ≠ 0 := by decide
theorem hpExp1198927 : ¬ 1198927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1198927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1198949 : Nat.Prime 1198949 := by norm_num
theorem hc11198949 : (K28Cubic.c1 : ZMod 1198949) ≠ 0 := by decide
theorem hpExp1198949 : ¬ 1198949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1198949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1198973 : Nat.Prime 1198973 := by norm_num
theorem hc11198973 : (K28Cubic.c1 : ZMod 1198973) ≠ 0 := by decide
theorem hpExp1198973 : ¬ 1198973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1198973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1198979 : Nat.Prime 1198979 := by norm_num
theorem hc11198979 : (K28Cubic.c1 : ZMod 1198979) ≠ 0 := by decide
theorem hpExp1198979 : ¬ 1198979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1198979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1198991 : Nat.Prime 1198991 := by norm_num
theorem hc11198991 : (K28Cubic.c1 : ZMod 1198991) ≠ 0 := by decide
theorem hpExp1198991 : ¬ 1198991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1198991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1198999 : Nat.Prime 1198999 := by norm_num
theorem hc11198999 : (K28Cubic.c1 : ZMod 1198999) ≠ 0 := by decide
theorem hpExp1198999 : ¬ 1198999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1198999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1199039 : Nat.Prime 1199039 := by norm_num
theorem hc11199039 : (K28Cubic.c1 : ZMod 1199039) ≠ 0 := by decide
theorem hpExp1199039 : ¬ 1199039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1199039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1199047 : Nat.Prime 1199047 := by norm_num
theorem hc11199047 : (K28Cubic.c1 : ZMod 1199047) ≠ 0 := by decide
theorem hpExp1199047 : ¬ 1199047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1199047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1199083 : Nat.Prime 1199083 := by norm_num
theorem hc11199083 : (K28Cubic.c1 : ZMod 1199083) ≠ 0 := by decide
theorem hpExp1199083 : ¬ 1199083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1199083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block92416

/-- Raw-root certificates 92416 through 92671; original columns are stored explicitly. -/
def cert92416 : Fin 256 → RootCert := ![
  { original := ⟨92433, by norm_num⟩, p := 1195421, hp := Block92416.hp1195421, r := 662365, t := 641932, hrt := by decide, hc1 := Block92416.hc11195421, hpExp := Block92416.hpExp1195421, ht := by decide },
  { original := ⟨92434, by norm_num⟩, p := 1195429, hp := Block92416.hp1195429, r := 1111449, t := 441763, hrt := by decide, hc1 := Block92416.hc11195429, hpExp := Block92416.hpExp1195429, ht := by decide },
  { original := ⟨92435, by norm_num⟩, p := 1195459, hp := Block92416.hp1195459, r := 444218, t := 248378, hrt := by decide, hc1 := Block92416.hc11195459, hpExp := Block92416.hpExp1195459, ht := by decide },
  { original := ⟨92436, by norm_num⟩, p := 1195543, hp := Block92416.hp1195543, r := 681760, t := 249502, hrt := by decide, hc1 := Block92416.hc11195543, hpExp := Block92416.hpExp1195543, ht := by decide },
  { original := ⟨92437, by norm_num⟩, p := 1195547, hp := Block92416.hp1195547, r := 297270, t := 1140500, hrt := by decide, hc1 := Block92416.hc11195547, hpExp := Block92416.hpExp1195547, ht := by decide },
  { original := ⟨92438, by norm_num⟩, p := 1195549, hp := Block92416.hp1195549, r := 974245, t := 955720, hrt := by decide, hc1 := Block92416.hc11195549, hpExp := Block92416.hpExp1195549, ht := by decide },
  { original := ⟨92439, by norm_num⟩, p := 1195549, hp := Block92416.hp1195549, r := 977479, t := 846041, hrt := by decide, hc1 := Block92416.hc11195549, hpExp := Block92416.hpExp1195549, ht := by decide },
  { original := ⟨92440, by norm_num⟩, p := 1195549, hp := Block92416.hp1195549, r := 1022840, t := 589337, hrt := by decide, hc1 := Block92416.hc11195549, hpExp := Block92416.hpExp1195549, ht := by decide },
  { original := ⟨92441, by norm_num⟩, p := 1195561, hp := Block92416.hp1195561, r := 89757, t := 747975, hrt := by decide, hc1 := Block92416.hc11195561, hpExp := Block92416.hpExp1195561, ht := by decide },
  { original := ⟨92442, by norm_num⟩, p := 1195567, hp := Block92416.hp1195567, r := 1168971, t := 1019638, hrt := by decide, hc1 := Block92416.hc11195567, hpExp := Block92416.hpExp1195567, ht := by decide },
  { original := ⟨92443, by norm_num⟩, p := 1195589, hp := Block92416.hp1195589, r := 552904, t := 576141, hrt := by decide, hc1 := Block92416.hc11195589, hpExp := Block92416.hpExp1195589, ht := by decide },
  { original := ⟨92444, by norm_num⟩, p := 1195669, hp := Block92416.hp1195669, r := 52869, t := 109055, hrt := by decide, hc1 := Block92416.hc11195669, hpExp := Block92416.hpExp1195669, ht := by decide },
  { original := ⟨92445, by norm_num⟩, p := 1195669, hp := Block92416.hp1195669, r := 805508, t := 465019, hrt := by decide, hc1 := Block92416.hc11195669, hpExp := Block92416.hpExp1195669, ht := by decide },
  { original := ⟨92446, by norm_num⟩, p := 1195669, hp := Block92416.hp1195669, r := 975176, t := 621595, hrt := by decide, hc1 := Block92416.hc11195669, hpExp := Block92416.hpExp1195669, ht := by decide },
  { original := ⟨92447, by norm_num⟩, p := 1195673, hp := Block92416.hp1195673, r := 116917, t := 274009, hrt := by decide, hc1 := Block92416.hc11195673, hpExp := Block92416.hpExp1195673, ht := by decide },
  { original := ⟨92448, by norm_num⟩, p := 1195673, hp := Block92416.hp1195673, r := 162516, t := 41883, hrt := by decide, hc1 := Block92416.hc11195673, hpExp := Block92416.hpExp1195673, ht := by decide },
  { original := ⟨92449, by norm_num⟩, p := 1195673, hp := Block92416.hp1195673, r := 494070, t := 879781, hrt := by decide, hc1 := Block92416.hc11195673, hpExp := Block92416.hpExp1195673, ht := by decide },
  { original := ⟨92450, by norm_num⟩, p := 1195681, hp := Block92416.hp1195681, r := 172767, t := 695630, hrt := by decide, hc1 := Block92416.hc11195681, hpExp := Block92416.hpExp1195681, ht := by decide },
  { original := ⟨92451, by norm_num⟩, p := 1195681, hp := Block92416.hp1195681, r := 581556, t := 629202, hrt := by decide, hc1 := Block92416.hc11195681, hpExp := Block92416.hpExp1195681, ht := by decide },
  { original := ⟨92452, by norm_num⟩, p := 1195681, hp := Block92416.hp1195681, r := 809842, t := 1066530, hrt := by decide, hc1 := Block92416.hc11195681, hpExp := Block92416.hpExp1195681, ht := by decide },
  { original := ⟨92453, by norm_num⟩, p := 1195693, hp := Block92416.hp1195693, r := 144681, t := 1185160, hrt := by decide, hc1 := Block92416.hc11195693, hpExp := Block92416.hpExp1195693, ht := by decide },
  { original := ⟨92454, by norm_num⟩, p := 1195709, hp := Block92416.hp1195709, r := 118744, t := 458983, hrt := by decide, hc1 := Block92416.hc11195709, hpExp := Block92416.hpExp1195709, ht := by decide },
  { original := ⟨92455, by norm_num⟩, p := 1195721, hp := Block92416.hp1195721, r := 330603, t := 164387, hrt := by decide, hc1 := Block92416.hc11195721, hpExp := Block92416.hpExp1195721, ht := by decide },
  { original := ⟨92456, by norm_num⟩, p := 1195721, hp := Block92416.hp1195721, r := 829003, t := 800245, hrt := by decide, hc1 := Block92416.hc11195721, hpExp := Block92416.hpExp1195721, ht := by decide },
  { original := ⟨92457, by norm_num⟩, p := 1195721, hp := Block92416.hp1195721, r := 1116297, t := 231089, hrt := by decide, hc1 := Block92416.hc11195721, hpExp := Block92416.hpExp1195721, ht := by decide },
  { original := ⟨92458, by norm_num⟩, p := 1195723, hp := Block92416.hp1195723, r := 243767, t := 492203, hrt := by decide, hc1 := Block92416.hc11195723, hpExp := Block92416.hpExp1195723, ht := by decide },
  { original := ⟨92459, by norm_num⟩, p := 1195723, hp := Block92416.hp1195723, r := 338956, t := 133366, hrt := by decide, hc1 := Block92416.hc11195723, hpExp := Block92416.hpExp1195723, ht := by decide },
  { original := ⟨92460, by norm_num⟩, p := 1195723, hp := Block92416.hp1195723, r := 1114767, t := 570154, hrt := by decide, hc1 := Block92416.hc11195723, hpExp := Block92416.hpExp1195723, ht := by decide },
  { original := ⟨92461, by norm_num⟩, p := 1195751, hp := Block92416.hp1195751, r := 426626, t := 510502, hrt := by decide, hc1 := Block92416.hc11195751, hpExp := Block92416.hpExp1195751, ht := by decide },
  { original := ⟨92462, by norm_num⟩, p := 1195759, hp := Block92416.hp1195759, r := 172150, t := 249284, hrt := by decide, hc1 := Block92416.hc11195759, hpExp := Block92416.hpExp1195759, ht := by decide },
  { original := ⟨92463, by norm_num⟩, p := 1195771, hp := Block92416.hp1195771, r := 35232, t := 275756, hrt := by decide, hc1 := Block92416.hc11195771, hpExp := Block92416.hpExp1195771, ht := by decide },
  { original := ⟨92464, by norm_num⟩, p := 1195801, hp := Block92416.hp1195801, r := 143526, t := 731566, hrt := by decide, hc1 := Block92416.hc11195801, hpExp := Block92416.hpExp1195801, ht := by decide },
  { original := ⟨92465, by norm_num⟩, p := 1195807, hp := Block92416.hp1195807, r := 416019, t := 369739, hrt := by decide, hc1 := Block92416.hc11195807, hpExp := Block92416.hpExp1195807, ht := by decide },
  { original := ⟨92466, by norm_num⟩, p := 1195807, hp := Block92416.hp1195807, r := 421235, t := 1065315, hrt := by decide, hc1 := Block92416.hc11195807, hpExp := Block92416.hpExp1195807, ht := by decide },
  { original := ⟨92467, by norm_num⟩, p := 1195807, hp := Block92416.hp1195807, r := 519952, t := 956560, hrt := by decide, hc1 := Block92416.hc11195807, hpExp := Block92416.hpExp1195807, ht := by decide },
  { original := ⟨92468, by norm_num⟩, p := 1195811, hp := Block92416.hp1195811, r := 569993, t := 900487, hrt := by decide, hc1 := Block92416.hc11195811, hpExp := Block92416.hpExp1195811, ht := by decide },
  { original := ⟨92469, by norm_num⟩, p := 1195811, hp := Block92416.hp1195811, r := 627531, t := 35655, hrt := by decide, hc1 := Block92416.hc11195811, hpExp := Block92416.hpExp1195811, ht := by decide },
  { original := ⟨92470, by norm_num⟩, p := 1195811, hp := Block92416.hp1195811, r := 1194720, t := 259669, hrt := by decide, hc1 := Block92416.hc11195811, hpExp := Block92416.hpExp1195811, ht := by decide },
  { original := ⟨92471, by norm_num⟩, p := 1195837, hp := Block92416.hp1195837, r := 180569, t := 652087, hrt := by decide, hc1 := Block92416.hc11195837, hpExp := Block92416.hpExp1195837, ht := by decide },
  { original := ⟨92472, by norm_num⟩, p := 1195837, hp := Block92416.hp1195837, r := 736055, t := 1036917, hrt := by decide, hc1 := Block92416.hc11195837, hpExp := Block92416.hpExp1195837, ht := by decide },
  { original := ⟨92473, by norm_num⟩, p := 1195837, hp := Block92416.hp1195837, r := 777579, t := 702670, hrt := by decide, hc1 := Block92416.hc11195837, hpExp := Block92416.hpExp1195837, ht := by decide },
  { original := ⟨92474, by norm_num⟩, p := 1195849, hp := Block92416.hp1195849, r := 16871, t := 1056713, hrt := by decide, hc1 := Block92416.hc11195849, hpExp := Block92416.hpExp1195849, ht := by decide },
  { original := ⟨92475, by norm_num⟩, p := 1195891, hp := Block92416.hp1195891, r := 25733, t := 226346, hrt := by decide, hc1 := Block92416.hc11195891, hpExp := Block92416.hpExp1195891, ht := by decide },
  { original := ⟨92476, by norm_num⟩, p := 1195891, hp := Block92416.hp1195891, r := 316367, t := 796575, hrt := by decide, hc1 := Block92416.hc11195891, hpExp := Block92416.hpExp1195891, ht := by decide },
  { original := ⟨92477, by norm_num⟩, p := 1195891, hp := Block92416.hp1195891, r := 682448, t := 172970, hrt := by decide, hc1 := Block92416.hc11195891, hpExp := Block92416.hpExp1195891, ht := by decide },
  { original := ⟨92478, by norm_num⟩, p := 1195897, hp := Block92416.hp1195897, r := 326720, t := 744811, hrt := by decide, hc1 := Block92416.hc11195897, hpExp := Block92416.hpExp1195897, ht := by decide },
  { original := ⟨92479, by norm_num⟩, p := 1195897, hp := Block92416.hp1195897, r := 338600, t := 351494, hrt := by decide, hc1 := Block92416.hc11195897, hpExp := Block92416.hpExp1195897, ht := by decide },
  { original := ⟨92480, by norm_num⟩, p := 1195897, hp := Block92416.hp1195897, r := 478007, t := 99592, hrt := by decide, hc1 := Block92416.hc11195897, hpExp := Block92416.hpExp1195897, ht := by decide },
  { original := ⟨92481, by norm_num⟩, p := 1195907, hp := Block92416.hp1195907, r := 188923, t := 815173, hrt := by decide, hc1 := Block92416.hc11195907, hpExp := Block92416.hpExp1195907, ht := by decide },
  { original := ⟨92482, by norm_num⟩, p := 1195907, hp := Block92416.hp1195907, r := 304328, t := 508721, hrt := by decide, hc1 := Block92416.hc11195907, hpExp := Block92416.hpExp1195907, ht := by decide },
  { original := ⟨92483, by norm_num⟩, p := 1195907, hp := Block92416.hp1195907, r := 604184, t := 1067920, hrt := by decide, hc1 := Block92416.hc11195907, hpExp := Block92416.hpExp1195907, ht := by decide },
  { original := ⟨92484, by norm_num⟩, p := 1195927, hp := Block92416.hp1195927, r := 391377, t := 1173154, hrt := by decide, hc1 := Block92416.hc11195927, hpExp := Block92416.hpExp1195927, ht := by decide },
  { original := ⟨92485, by norm_num⟩, p := 1195927, hp := Block92416.hp1195927, r := 996832, t := 230877, hrt := by decide, hc1 := Block92416.hc11195927, hpExp := Block92416.hpExp1195927, ht := by decide },
  { original := ⟨92486, by norm_num⟩, p := 1195927, hp := Block92416.hp1195927, r := 1086295, t := 987823, hrt := by decide, hc1 := Block92416.hc11195927, hpExp := Block92416.hpExp1195927, ht := by decide },
  { original := ⟨92487, by norm_num⟩, p := 1195979, hp := Block92416.hp1195979, r := 68779, t := 390705, hrt := by decide, hc1 := Block92416.hc11195979, hpExp := Block92416.hpExp1195979, ht := by decide },
  { original := ⟨92488, by norm_num⟩, p := 1195979, hp := Block92416.hp1195979, r := 355426, t := 588363, hrt := by decide, hc1 := Block92416.hc11195979, hpExp := Block92416.hpExp1195979, ht := by decide },
  { original := ⟨92489, by norm_num⟩, p := 1195979, hp := Block92416.hp1195979, r := 633337, t := 216911, hrt := by decide, hc1 := Block92416.hc11195979, hpExp := Block92416.hpExp1195979, ht := by decide },
  { original := ⟨92490, by norm_num⟩, p := 1195991, hp := Block92416.hp1195991, r := 1194080, t := 1154831, hrt := by decide, hc1 := Block92416.hc11195991, hpExp := Block92416.hpExp1195991, ht := by decide },
  { original := ⟨92491, by norm_num⟩, p := 1196003, hp := Block92416.hp1196003, r := 81598, t := 537480, hrt := by decide, hc1 := Block92416.hc11196003, hpExp := Block92416.hpExp1196003, ht := by decide },
  { original := ⟨92492, by norm_num⟩, p := 1196029, hp := Block92416.hp1196029, r := 37042, t := 241398, hrt := by decide, hc1 := Block92416.hc11196029, hpExp := Block92416.hpExp1196029, ht := by decide },
  { original := ⟨92493, by norm_num⟩, p := 1196029, hp := Block92416.hp1196029, r := 575555, t := 325609, hrt := by decide, hc1 := Block92416.hc11196029, hpExp := Block92416.hpExp1196029, ht := by decide },
  { original := ⟨92494, by norm_num⟩, p := 1196029, hp := Block92416.hp1196029, r := 776012, t := 629022, hrt := by decide, hc1 := Block92416.hc11196029, hpExp := Block92416.hpExp1196029, ht := by decide },
  { original := ⟨92495, by norm_num⟩, p := 1196059, hp := Block92416.hp1196059, r := 507757, t := 816821, hrt := by decide, hc1 := Block92416.hc11196059, hpExp := Block92416.hpExp1196059, ht := by decide },
  { original := ⟨92496, by norm_num⟩, p := 1196087, hp := Block92416.hp1196087, r := 73711, t := 90809, hrt := by decide, hc1 := Block92416.hc11196087, hpExp := Block92416.hpExp1196087, ht := by decide },
  { original := ⟨92497, by norm_num⟩, p := 1196089, hp := Block92416.hp1196089, r := 58797, t := 919850, hrt := by decide, hc1 := Block92416.hc11196089, hpExp := Block92416.hpExp1196089, ht := by decide },
  { original := ⟨92498, by norm_num⟩, p := 1196089, hp := Block92416.hp1196089, r := 183276, t := 1192391, hrt := by decide, hc1 := Block92416.hc11196089, hpExp := Block92416.hpExp1196089, ht := by decide },
  { original := ⟨92499, by norm_num⟩, p := 1196089, hp := Block92416.hp1196089, r := 622433, t := 279937, hrt := by decide, hc1 := Block92416.hc11196089, hpExp := Block92416.hpExp1196089, ht := by decide },
  { original := ⟨92500, by norm_num⟩, p := 1196123, hp := Block92416.hp1196123, r := 688783, t := 350076, hrt := by decide, hc1 := Block92416.hc11196123, hpExp := Block92416.hpExp1196123, ht := by decide },
  { original := ⟨92501, by norm_num⟩, p := 1196141, hp := Block92416.hp1196141, r := 34955, t := 313628, hrt := by decide, hc1 := Block92416.hc11196141, hpExp := Block92416.hpExp1196141, ht := by decide },
  { original := ⟨92502, by norm_num⟩, p := 1196141, hp := Block92416.hp1196141, r := 273745, t := 386326, hrt := by decide, hc1 := Block92416.hc11196141, hpExp := Block92416.hpExp1196141, ht := by decide },
  { original := ⟨92503, by norm_num⟩, p := 1196141, hp := Block92416.hp1196141, r := 317050, t := 496187, hrt := by decide, hc1 := Block92416.hc11196141, hpExp := Block92416.hpExp1196141, ht := by decide },
  { original := ⟨92504, by norm_num⟩, p := 1196201, hp := Block92416.hp1196201, r := 134997, t := 159244, hrt := by decide, hc1 := Block92416.hc11196201, hpExp := Block92416.hpExp1196201, ht := by decide },
  { original := ⟨92505, by norm_num⟩, p := 1196219, hp := Block92416.hp1196219, r := 146678, t := 1138042, hrt := by decide, hc1 := Block92416.hc11196219, hpExp := Block92416.hpExp1196219, ht := by decide },
  { original := ⟨92506, by norm_num⟩, p := 1196219, hp := Block92416.hp1196219, r := 227136, t := 987446, hrt := by decide, hc1 := Block92416.hc11196219, hpExp := Block92416.hpExp1196219, ht := by decide },
  { original := ⟨92507, by norm_num⟩, p := 1196219, hp := Block92416.hp1196219, r := 1153577, t := 266950, hrt := by decide, hc1 := Block92416.hc11196219, hpExp := Block92416.hpExp1196219, ht := by decide },
  { original := ⟨92508, by norm_num⟩, p := 1196231, hp := Block92416.hp1196231, r := 32718, t := 148001, hrt := by decide, hc1 := Block92416.hc11196231, hpExp := Block92416.hpExp1196231, ht := by decide },
  { original := ⟨92509, by norm_num⟩, p := 1196231, hp := Block92416.hp1196231, r := 103188, t := 15591, hrt := by decide, hc1 := Block92416.hc11196231, hpExp := Block92416.hpExp1196231, ht := by decide },
  { original := ⟨92510, by norm_num⟩, p := 1196231, hp := Block92416.hp1196231, r := 116339, t := 1032639, hrt := by decide, hc1 := Block92416.hc11196231, hpExp := Block92416.hpExp1196231, ht := by decide },
  { original := ⟨92511, by norm_num⟩, p := 1196269, hp := Block92416.hp1196269, r := 1044232, t := 528647, hrt := by decide, hc1 := Block92416.hc11196269, hpExp := Block92416.hpExp1196269, ht := by decide },
  { original := ⟨92512, by norm_num⟩, p := 1196287, hp := Block92416.hp1196287, r := 1130049, t := 824530, hrt := by decide, hc1 := Block92416.hc11196287, hpExp := Block92416.hpExp1196287, ht := by decide },
  { original := ⟨92513, by norm_num⟩, p := 1196309, hp := Block92416.hp1196309, r := 759827, t := 334153, hrt := by decide, hc1 := Block92416.hc11196309, hpExp := Block92416.hpExp1196309, ht := by decide },
  { original := ⟨92514, by norm_num⟩, p := 1196323, hp := Block92416.hp1196323, r := 611413, t := 301719, hrt := by decide, hc1 := Block92416.hc11196323, hpExp := Block92416.hpExp1196323, ht := by decide },
  { original := ⟨92515, by norm_num⟩, p := 1196399, hp := Block92416.hp1196399, r := 970743, t := 428190, hrt := by decide, hc1 := Block92416.hc11196399, hpExp := Block92416.hpExp1196399, ht := by decide },
  { original := ⟨92516, by norm_num⟩, p := 1196413, hp := Block92416.hp1196413, r := 611701, t := 974433, hrt := by decide, hc1 := Block92416.hc11196413, hpExp := Block92416.hpExp1196413, ht := by decide },
  { original := ⟨92517, by norm_num⟩, p := 1196471, hp := Block92416.hp1196471, r := 603576, t := 332445, hrt := by decide, hc1 := Block92416.hc11196471, hpExp := Block92416.hpExp1196471, ht := by decide },
  { original := ⟨92518, by norm_num⟩, p := 1196491, hp := Block92416.hp1196491, r := 376374, t := 298696, hrt := by decide, hc1 := Block92416.hc11196491, hpExp := Block92416.hpExp1196491, ht := by decide },
  { original := ⟨92519, by norm_num⟩, p := 1196521, hp := Block92416.hp1196521, r := 327942, t := 745013, hrt := by decide, hc1 := Block92416.hc11196521, hpExp := Block92416.hpExp1196521, ht := by decide },
  { original := ⟨92520, by norm_num⟩, p := 1196521, hp := Block92416.hp1196521, r := 392969, t := 162420, hrt := by decide, hc1 := Block92416.hc11196521, hpExp := Block92416.hpExp1196521, ht := by decide },
  { original := ⟨92521, by norm_num⟩, p := 1196521, hp := Block92416.hp1196521, r := 700967, t := 289088, hrt := by decide, hc1 := Block92416.hc11196521, hpExp := Block92416.hpExp1196521, ht := by decide },
  { original := ⟨92522, by norm_num⟩, p := 1196537, hp := Block92416.hp1196537, r := 1152610, t := 607381, hrt := by decide, hc1 := Block92416.hc11196537, hpExp := Block92416.hpExp1196537, ht := by decide },
  { original := ⟨92523, by norm_num⟩, p := 1196539, hp := Block92416.hp1196539, r := 569800, t := 1022719, hrt := by decide, hc1 := Block92416.hc11196539, hpExp := Block92416.hpExp1196539, ht := by decide },
  { original := ⟨92524, by norm_num⟩, p := 1196593, hp := Block92416.hp1196593, r := 997708, t := 88494, hrt := by decide, hc1 := Block92416.hc11196593, hpExp := Block92416.hpExp1196593, ht := by decide },
  { original := ⟨92525, by norm_num⟩, p := 1196603, hp := Block92416.hp1196603, r := 115489, t := 116670, hrt := by decide, hc1 := Block92416.hc11196603, hpExp := Block92416.hpExp1196603, ht := by decide },
  { original := ⟨92526, by norm_num⟩, p := 1196609, hp := Block92416.hp1196609, r := 959676, t := 220569, hrt := by decide, hc1 := Block92416.hc11196609, hpExp := Block92416.hpExp1196609, ht := by decide },
  { original := ⟨92527, by norm_num⟩, p := 1196633, hp := Block92416.hp1196633, r := 938944, t := 187492, hrt := by decide, hc1 := Block92416.hc11196633, hpExp := Block92416.hpExp1196633, ht := by decide },
  { original := ⟨92528, by norm_num⟩, p := 1196683, hp := Block92416.hp1196683, r := 1003078, t := 136224, hrt := by decide, hc1 := Block92416.hc11196683, hpExp := Block92416.hpExp1196683, ht := by decide },
  { original := ⟨92529, by norm_num⟩, p := 1196707, hp := Block92416.hp1196707, r := 691586, t := 917946, hrt := by decide, hc1 := Block92416.hc11196707, hpExp := Block92416.hpExp1196707, ht := by decide },
  { original := ⟨92530, by norm_num⟩, p := 1196731, hp := Block92416.hp1196731, r := 98169, t := 506216, hrt := by decide, hc1 := Block92416.hc11196731, hpExp := Block92416.hpExp1196731, ht := by decide },
  { original := ⟨92531, by norm_num⟩, p := 1196731, hp := Block92416.hp1196731, r := 874955, t := 835505, hrt := by decide, hc1 := Block92416.hc11196731, hpExp := Block92416.hpExp1196731, ht := by decide },
  { original := ⟨92532, by norm_num⟩, p := 1196731, hp := Block92416.hp1196731, r := 1188360, t := 1051741, hrt := by decide, hc1 := Block92416.hc11196731, hpExp := Block92416.hpExp1196731, ht := by decide },
  { original := ⟨92533, by norm_num⟩, p := 1196773, hp := Block92416.hp1196773, r := 394191, t := 1143608, hrt := by decide, hc1 := Block92416.hc11196773, hpExp := Block92416.hpExp1196773, ht := by decide },
  { original := ⟨92534, by norm_num⟩, p := 1196813, hp := Block92416.hp1196813, r := 71222, t := 445685, hrt := by decide, hc1 := Block92416.hc11196813, hpExp := Block92416.hpExp1196813, ht := by decide },
  { original := ⟨92535, by norm_num⟩, p := 1196843, hp := Block92416.hp1196843, r := 509822, t := 699289, hrt := by decide, hc1 := Block92416.hc11196843, hpExp := Block92416.hpExp1196843, ht := by decide },
  { original := ⟨92536, by norm_num⟩, p := 1196857, hp := Block92416.hp1196857, r := 366706, t := 893562, hrt := by decide, hc1 := Block92416.hc11196857, hpExp := Block92416.hpExp1196857, ht := by decide },
  { original := ⟨92537, by norm_num⟩, p := 1196861, hp := Block92416.hp1196861, r := 902724, t := 167954, hrt := by decide, hc1 := Block92416.hc11196861, hpExp := Block92416.hpExp1196861, ht := by decide },
  { original := ⟨92538, by norm_num⟩, p := 1196863, hp := Block92416.hp1196863, r := 338006, t := 224187, hrt := by decide, hc1 := Block92416.hc11196863, hpExp := Block92416.hpExp1196863, ht := by decide },
  { original := ⟨92539, by norm_num⟩, p := 1196869, hp := Block92416.hp1196869, r := 124812, t := 38306, hrt := by decide, hc1 := Block92416.hc11196869, hpExp := Block92416.hpExp1196869, ht := by decide },
  { original := ⟨92540, by norm_num⟩, p := 1196869, hp := Block92416.hp1196869, r := 502712, t := 986984, hrt := by decide, hc1 := Block92416.hc11196869, hpExp := Block92416.hpExp1196869, ht := by decide },
  { original := ⟨92541, by norm_num⟩, p := 1196869, hp := Block92416.hp1196869, r := 994639, t := 171579, hrt := by decide, hc1 := Block92416.hc11196869, hpExp := Block92416.hpExp1196869, ht := by decide },
  { original := ⟨92542, by norm_num⟩, p := 1196873, hp := Block92416.hp1196873, r := 194521, t := 1035151, hrt := by decide, hc1 := Block92416.hc11196873, hpExp := Block92416.hpExp1196873, ht := by decide },
  { original := ⟨92543, by norm_num⟩, p := 1196891, hp := Block92416.hp1196891, r := 601498, t := 863834, hrt := by decide, hc1 := Block92416.hc11196891, hpExp := Block92416.hpExp1196891, ht := by decide },
  { original := ⟨92544, by norm_num⟩, p := 1196911, hp := Block92416.hp1196911, r := 575205, t := 1050836, hrt := by decide, hc1 := Block92416.hc11196911, hpExp := Block92416.hpExp1196911, ht := by decide },
  { original := ⟨92545, by norm_num⟩, p := 1196927, hp := Block92416.hp1196927, r := 477764, t := 895281, hrt := by decide, hc1 := Block92416.hc11196927, hpExp := Block92416.hpExp1196927, ht := by decide },
  { original := ⟨92546, by norm_num⟩, p := 1196927, hp := Block92416.hp1196927, r := 1136862, t := 690880, hrt := by decide, hc1 := Block92416.hc11196927, hpExp := Block92416.hpExp1196927, ht := by decide },
  { original := ⟨92547, by norm_num⟩, p := 1196927, hp := Block92416.hp1196927, r := 1190319, t := 807693, hrt := by decide, hc1 := Block92416.hc11196927, hpExp := Block92416.hpExp1196927, ht := by decide },
  { original := ⟨92548, by norm_num⟩, p := 1196939, hp := Block92416.hp1196939, r := 1008391, t := 315582, hrt := by decide, hc1 := Block92416.hc11196939, hpExp := Block92416.hpExp1196939, ht := by decide },
  { original := ⟨92549, by norm_num⟩, p := 1196999, hp := Block92416.hp1196999, r := 970265, t := 416421, hrt := by decide, hc1 := Block92416.hc11196999, hpExp := Block92416.hpExp1196999, ht := by decide },
  { original := ⟨92550, by norm_num⟩, p := 1197013, hp := Block92416.hp1197013, r := 498420, t := 1080417, hrt := by decide, hc1 := Block92416.hc11197013, hpExp := Block92416.hpExp1197013, ht := by decide },
  { original := ⟨92551, by norm_num⟩, p := 1197017, hp := Block92416.hp1197017, r := 1111441, t := 63037, hrt := by decide, hc1 := Block92416.hc11197017, hpExp := Block92416.hpExp1197017, ht := by decide },
  { original := ⟨92552, by norm_num⟩, p := 1197029, hp := Block92416.hp1197029, r := 272451, t := 215024, hrt := by decide, hc1 := Block92416.hc11197029, hpExp := Block92416.hpExp1197029, ht := by decide },
  { original := ⟨92553, by norm_num⟩, p := 1197059, hp := Block92416.hp1197059, r := 63524, t := 981825, hrt := by decide, hc1 := Block92416.hc11197059, hpExp := Block92416.hpExp1197059, ht := by decide },
  { original := ⟨92554, by norm_num⟩, p := 1197059, hp := Block92416.hp1197059, r := 118681, t := 66731, hrt := by decide, hc1 := Block92416.hc11197059, hpExp := Block92416.hpExp1197059, ht := by decide },
  { original := ⟨92555, by norm_num⟩, p := 1197059, hp := Block92416.hp1197059, r := 260613, t := 148503, hrt := by decide, hc1 := Block92416.hc11197059, hpExp := Block92416.hpExp1197059, ht := by decide },
  { original := ⟨92556, by norm_num⟩, p := 1197067, hp := Block92416.hp1197067, r := 521029, t := 909332, hrt := by decide, hc1 := Block92416.hc11197067, hpExp := Block92416.hpExp1197067, ht := by decide },
  { original := ⟨92557, by norm_num⟩, p := 1197073, hp := Block92416.hp1197073, r := 988313, t := 767702, hrt := by decide, hc1 := Block92416.hc11197073, hpExp := Block92416.hpExp1197073, ht := by decide },
  { original := ⟨92558, by norm_num⟩, p := 1197103, hp := Block92416.hp1197103, r := 698043, t := 1159065, hrt := by decide, hc1 := Block92416.hc11197103, hpExp := Block92416.hpExp1197103, ht := by decide },
  { original := ⟨92559, by norm_num⟩, p := 1197121, hp := Block92416.hp1197121, r := 218199, t := 479214, hrt := by decide, hc1 := Block92416.hc11197121, hpExp := Block92416.hpExp1197121, ht := by decide },
  { original := ⟨92560, by norm_num⟩, p := 1197121, hp := Block92416.hp1197121, r := 518071, t := 139982, hrt := by decide, hc1 := Block92416.hc11197121, hpExp := Block92416.hpExp1197121, ht := by decide },
  { original := ⟨92561, by norm_num⟩, p := 1197121, hp := Block92416.hp1197121, r := 619343, t := 577925, hrt := by decide, hc1 := Block92416.hc11197121, hpExp := Block92416.hpExp1197121, ht := by decide },
  { original := ⟨92562, by norm_num⟩, p := 1197167, hp := Block92416.hp1197167, r := 1050968, t := 1068524, hrt := by decide, hc1 := Block92416.hc11197167, hpExp := Block92416.hpExp1197167, ht := by decide },
  { original := ⟨92563, by norm_num⟩, p := 1197181, hp := Block92416.hp1197181, r := 35622, t := 817365, hrt := by decide, hc1 := Block92416.hc11197181, hpExp := Block92416.hpExp1197181, ht := by decide },
  { original := ⟨92564, by norm_num⟩, p := 1197181, hp := Block92416.hp1197181, r := 291353, t := 873476, hrt := by decide, hc1 := Block92416.hc11197181, hpExp := Block92416.hpExp1197181, ht := by decide },
  { original := ⟨92565, by norm_num⟩, p := 1197181, hp := Block92416.hp1197181, r := 1150930, t := 703521, hrt := by decide, hc1 := Block92416.hc11197181, hpExp := Block92416.hpExp1197181, ht := by decide },
  { original := ⟨92566, by norm_num⟩, p := 1197187, hp := Block92416.hp1197187, r := 329622, t := 1177021, hrt := by decide, hc1 := Block92416.hc11197187, hpExp := Block92416.hpExp1197187, ht := by decide },
  { original := ⟨92567, by norm_num⟩, p := 1197193, hp := Block92416.hp1197193, r := 89201, t := 454362, hrt := by decide, hc1 := Block92416.hc11197193, hpExp := Block92416.hpExp1197193, ht := by decide },
  { original := ⟨92568, by norm_num⟩, p := 1197197, hp := Block92416.hp1197197, r := 862181, t := 25970, hrt := by decide, hc1 := Block92416.hc11197197, hpExp := Block92416.hpExp1197197, ht := by decide },
  { original := ⟨92569, by norm_num⟩, p := 1197221, hp := Block92416.hp1197221, r := 132179, t := 980923, hrt := by decide, hc1 := Block92416.hc11197221, hpExp := Block92416.hpExp1197221, ht := by decide },
  { original := ⟨92570, by norm_num⟩, p := 1197239, hp := Block92416.hp1197239, r := 348409, t := 1076175, hrt := by decide, hc1 := Block92416.hc11197239, hpExp := Block92416.hpExp1197239, ht := by decide },
  { original := ⟨92571, by norm_num⟩, p := 1197257, hp := Block92416.hp1197257, r := 521767, t := 349082, hrt := by decide, hc1 := Block92416.hc11197257, hpExp := Block92416.hpExp1197257, ht := by decide },
  { original := ⟨92572, by norm_num⟩, p := 1197269, hp := Block92416.hp1197269, r := 92331, t := 1111062, hrt := by decide, hc1 := Block92416.hc11197269, hpExp := Block92416.hpExp1197269, ht := by decide },
  { original := ⟨92573, by norm_num⟩, p := 1197269, hp := Block92416.hp1197269, r := 414807, t := 303143, hrt := by decide, hc1 := Block92416.hc11197269, hpExp := Block92416.hpExp1197269, ht := by decide },
  { original := ⟨92574, by norm_num⟩, p := 1197269, hp := Block92416.hp1197269, r := 745640, t := 980333, hrt := by decide, hc1 := Block92416.hc11197269, hpExp := Block92416.hpExp1197269, ht := by decide },
  { original := ⟨92575, by norm_num⟩, p := 1197277, hp := Block92416.hp1197277, r := 197076, t := 613173, hrt := by decide, hc1 := Block92416.hc11197277, hpExp := Block92416.hpExp1197277, ht := by decide },
  { original := ⟨92576, by norm_num⟩, p := 1197289, hp := Block92416.hp1197289, r := 791538, t := 318, hrt := by decide, hc1 := Block92416.hc11197289, hpExp := Block92416.hpExp1197289, ht := by decide },
  { original := ⟨92577, by norm_num⟩, p := 1197337, hp := Block92416.hp1197337, r := 755706, t := 2864, hrt := by decide, hc1 := Block92416.hc11197337, hpExp := Block92416.hpExp1197337, ht := by decide },
  { original := ⟨92578, by norm_num⟩, p := 1197347, hp := Block92416.hp1197347, r := 559989, t := 1080698, hrt := by decide, hc1 := Block92416.hc11197347, hpExp := Block92416.hpExp1197347, ht := by decide },
  { original := ⟨92579, by norm_num⟩, p := 1197347, hp := Block92416.hp1197347, r := 836800, t := 370339, hrt := by decide, hc1 := Block92416.hc11197347, hpExp := Block92416.hpExp1197347, ht := by decide },
  { original := ⟨92580, by norm_num⟩, p := 1197347, hp := Block92416.hp1197347, r := 1095280, t := 943657, hrt := by decide, hc1 := Block92416.hc11197347, hpExp := Block92416.hpExp1197347, ht := by decide },
  { original := ⟨92581, by norm_num⟩, p := 1197349, hp := Block92416.hp1197349, r := 35769, t := 1114668, hrt := by decide, hc1 := Block92416.hc11197349, hpExp := Block92416.hpExp1197349, ht := by decide },
  { original := ⟨92582, by norm_num⟩, p := 1197359, hp := Block92416.hp1197359, r := 297237, t := 638793, hrt := by decide, hc1 := Block92416.hc11197359, hpExp := Block92416.hpExp1197359, ht := by decide },
  { original := ⟨92583, by norm_num⟩, p := 1197367, hp := Block92416.hp1197367, r := 740615, t := 813062, hrt := by decide, hc1 := Block92416.hc11197367, hpExp := Block92416.hpExp1197367, ht := by decide },
  { original := ⟨92584, by norm_num⟩, p := 1197367, hp := Block92416.hp1197367, r := 1028896, t := 1184197, hrt := by decide, hc1 := Block92416.hc11197367, hpExp := Block92416.hpExp1197367, ht := by decide },
  { original := ⟨92585, by norm_num⟩, p := 1197367, hp := Block92416.hp1197367, r := 1145711, t := 397475, hrt := by decide, hc1 := Block92416.hc11197367, hpExp := Block92416.hpExp1197367, ht := by decide },
  { original := ⟨92586, by norm_num⟩, p := 1197389, hp := Block92416.hp1197389, r := 584044, t := 328716, hrt := by decide, hc1 := Block92416.hc11197389, hpExp := Block92416.hpExp1197389, ht := by decide },
  { original := ⟨92587, by norm_num⟩, p := 1197409, hp := Block92416.hp1197409, r := 780110, t := 675186, hrt := by decide, hc1 := Block92416.hc11197409, hpExp := Block92416.hpExp1197409, ht := by decide },
  { original := ⟨92588, by norm_num⟩, p := 1197451, hp := Block92416.hp1197451, r := 134726, t := 667008, hrt := by decide, hc1 := Block92416.hc11197451, hpExp := Block92416.hpExp1197451, ht := by decide },
  { original := ⟨92589, by norm_num⟩, p := 1197451, hp := Block92416.hp1197451, r := 937067, t := 573243, hrt := by decide, hc1 := Block92416.hc11197451, hpExp := Block92416.hpExp1197451, ht := by decide },
  { original := ⟨92590, by norm_num⟩, p := 1197451, hp := Block92416.hp1197451, r := 1194346, t := 1154651, hrt := by decide, hc1 := Block92416.hc11197451, hpExp := Block92416.hpExp1197451, ht := by decide },
  { original := ⟨92591, by norm_num⟩, p := 1197527, hp := Block92416.hp1197527, r := 788465, t := 930880, hrt := by decide, hc1 := Block92416.hc11197527, hpExp := Block92416.hpExp1197527, ht := by decide },
  { original := ⟨92592, by norm_num⟩, p := 1197571, hp := Block92416.hp1197571, r := 895735, t := 1142151, hrt := by decide, hc1 := Block92416.hc11197571, hpExp := Block92416.hpExp1197571, ht := by decide },
  { original := ⟨92593, by norm_num⟩, p := 1197577, hp := Block92416.hp1197577, r := 733021, t := 874048, hrt := by decide, hc1 := Block92416.hc11197577, hpExp := Block92416.hpExp1197577, ht := by decide },
  { original := ⟨92594, by norm_num⟩, p := 1197601, hp := Block92416.hp1197601, r := 778385, t := 812380, hrt := by decide, hc1 := Block92416.hc11197601, hpExp := Block92416.hpExp1197601, ht := by decide },
  { original := ⟨92595, by norm_num⟩, p := 1197617, hp := Block92416.hp1197617, r := 806876, t := 318179, hrt := by decide, hc1 := Block92416.hc11197617, hpExp := Block92416.hpExp1197617, ht := by decide },
  { original := ⟨92596, by norm_num⟩, p := 1197617, hp := Block92416.hp1197617, r := 980092, t := 454829, hrt := by decide, hc1 := Block92416.hc11197617, hpExp := Block92416.hpExp1197617, ht := by decide },
  { original := ⟨92597, by norm_num⟩, p := 1197617, hp := Block92416.hp1197617, r := 1079908, t := 424609, hrt := by decide, hc1 := Block92416.hc11197617, hpExp := Block92416.hpExp1197617, ht := by decide },
  { original := ⟨92598, by norm_num⟩, p := 1197619, hp := Block92416.hp1197619, r := 41744, t := 1049663, hrt := by decide, hc1 := Block92416.hc11197619, hpExp := Block92416.hpExp1197619, ht := by decide },
  { original := ⟨92599, by norm_num⟩, p := 1197739, hp := Block92416.hp1197739, r := 1194762, t := 41305, hrt := by decide, hc1 := Block92416.hc11197739, hpExp := Block92416.hpExp1197739, ht := by decide },
  { original := ⟨92600, by norm_num⟩, p := 1197743, hp := Block92416.hp1197743, r := 932301, t := 849220, hrt := by decide, hc1 := Block92416.hc11197743, hpExp := Block92416.hpExp1197743, ht := by decide },
  { original := ⟨92601, by norm_num⟩, p := 1197751, hp := Block92416.hp1197751, r := 282685, t := 66727, hrt := by decide, hc1 := Block92416.hc11197751, hpExp := Block92416.hpExp1197751, ht := by decide },
  { original := ⟨92602, by norm_num⟩, p := 1197767, hp := Block92416.hp1197767, r := 825213, t := 749928, hrt := by decide, hc1 := Block92416.hc11197767, hpExp := Block92416.hpExp1197767, ht := by decide },
  { original := ⟨92603, by norm_num⟩, p := 1197799, hp := Block92416.hp1197799, r := 1061120, t := 208906, hrt := by decide, hc1 := Block92416.hc11197799, hpExp := Block92416.hpExp1197799, ht := by decide },
  { original := ⟨92604, by norm_num⟩, p := 1197829, hp := Block92416.hp1197829, r := 301755, t := 1191156, hrt := by decide, hc1 := Block92416.hc11197829, hpExp := Block92416.hpExp1197829, ht := by decide },
  { original := ⟨92605, by norm_num⟩, p := 1197829, hp := Block92416.hp1197829, r := 525223, t := 444423, hrt := by decide, hc1 := Block92416.hc11197829, hpExp := Block92416.hpExp1197829, ht := by decide },
  { original := ⟨92606, by norm_num⟩, p := 1197829, hp := Block92416.hp1197829, r := 615636, t := 760079, hrt := by decide, hc1 := Block92416.hc11197829, hpExp := Block92416.hpExp1197829, ht := by decide },
  { original := ⟨92607, by norm_num⟩, p := 1197881, hp := Block92416.hp1197881, r := 307783, t := 528728, hrt := by decide, hc1 := Block92416.hc11197881, hpExp := Block92416.hpExp1197881, ht := by decide },
  { original := ⟨92608, by norm_num⟩, p := 1197881, hp := Block92416.hp1197881, r := 891431, t := 603059, hrt := by decide, hc1 := Block92416.hc11197881, hpExp := Block92416.hpExp1197881, ht := by decide },
  { original := ⟨92609, by norm_num⟩, p := 1197881, hp := Block92416.hp1197881, r := 1197586, t := 66094, hrt := by decide, hc1 := Block92416.hc11197881, hpExp := Block92416.hpExp1197881, ht := by decide },
  { original := ⟨92610, by norm_num⟩, p := 1197901, hp := Block92416.hp1197901, r := 1122604, t := 468394, hrt := by decide, hc1 := Block92416.hc11197901, hpExp := Block92416.hpExp1197901, ht := by decide },
  { original := ⟨92611, by norm_num⟩, p := 1197907, hp := Block92416.hp1197907, r := 769451, t := 605478, hrt := by decide, hc1 := Block92416.hc11197907, hpExp := Block92416.hpExp1197907, ht := by decide },
  { original := ⟨92612, by norm_num⟩, p := 1197923, hp := Block92416.hp1197923, r := 436986, t := 837178, hrt := by decide, hc1 := Block92416.hc11197923, hpExp := Block92416.hpExp1197923, ht := by decide },
  { original := ⟨92613, by norm_num⟩, p := 1197923, hp := Block92416.hp1197923, r := 648156, t := 830770, hrt := by decide, hc1 := Block92416.hc11197923, hpExp := Block92416.hpExp1197923, ht := by decide },
  { original := ⟨92614, by norm_num⟩, p := 1197923, hp := Block92416.hp1197923, r := 718126, t := 727898, hrt := by decide, hc1 := Block92416.hc11197923, hpExp := Block92416.hpExp1197923, ht := by decide },
  { original := ⟨92615, by norm_num⟩, p := 1197941, hp := Block92416.hp1197941, r := 350664, t := 464083, hrt := by decide, hc1 := Block92416.hc11197941, hpExp := Block92416.hpExp1197941, ht := by decide },
  { original := ⟨92616, by norm_num⟩, p := 1197947, hp := Block92416.hp1197947, r := 503365, t := 951893, hrt := by decide, hc1 := Block92416.hc11197947, hpExp := Block92416.hpExp1197947, ht := by decide },
  { original := ⟨92617, by norm_num⟩, p := 1197947, hp := Block92416.hp1197947, r := 638180, t := 783653, hrt := by decide, hc1 := Block92416.hc11197947, hpExp := Block92416.hpExp1197947, ht := by decide },
  { original := ⟨92618, by norm_num⟩, p := 1197947, hp := Block92416.hp1197947, r := 1165319, t := 660348, hrt := by decide, hc1 := Block92416.hc11197947, hpExp := Block92416.hpExp1197947, ht := by decide },
  { original := ⟨92619, by norm_num⟩, p := 1197953, hp := Block92416.hp1197953, r := 500212, t := 788387, hrt := by decide, hc1 := Block92416.hc11197953, hpExp := Block92416.hpExp1197953, ht := by decide },
  { original := ⟨92620, by norm_num⟩, p := 1197997, hp := Block92416.hp1197997, r := 1145783, t := 224478, hrt := by decide, hc1 := Block92416.hc11197997, hpExp := Block92416.hpExp1197997, ht := by decide },
  { original := ⟨92621, by norm_num⟩, p := 1198013, hp := Block92416.hp1198013, r := 41461, t := 864317, hrt := by decide, hc1 := Block92416.hc11198013, hpExp := Block92416.hpExp1198013, ht := by decide },
  { original := ⟨92622, by norm_num⟩, p := 1198049, hp := Block92416.hp1198049, r := 274553, t := 406141, hrt := by decide, hc1 := Block92416.hc11198049, hpExp := Block92416.hpExp1198049, ht := by decide },
  { original := ⟨92623, by norm_num⟩, p := 1198063, hp := Block92416.hp1198063, r := 2821, t := 738255, hrt := by decide, hc1 := Block92416.hc11198063, hpExp := Block92416.hpExp1198063, ht := by decide },
  { original := ⟨92624, by norm_num⟩, p := 1198063, hp := Block92416.hp1198063, r := 604710, t := 26171, hrt := by decide, hc1 := Block92416.hc11198063, hpExp := Block92416.hpExp1198063, ht := by decide },
  { original := ⟨92625, by norm_num⟩, p := 1198063, hp := Block92416.hp1198063, r := 1177904, t := 433637, hrt := by decide, hc1 := Block92416.hc11198063, hpExp := Block92416.hpExp1198063, ht := by decide },
  { original := ⟨92626, by norm_num⟩, p := 1198069, hp := Block92416.hp1198069, r := 778190, t := 593029, hrt := by decide, hc1 := Block92416.hc11198069, hpExp := Block92416.hpExp1198069, ht := by decide },
  { original := ⟨92627, by norm_num⟩, p := 1198073, hp := Block92416.hp1198073, r := 78780, t := 1027521, hrt := by decide, hc1 := Block92416.hc11198073, hpExp := Block92416.hpExp1198073, ht := by decide },
  { original := ⟨92628, by norm_num⟩, p := 1198123, hp := Block92416.hp1198123, r := 1112021, t := 1171875, hrt := by decide, hc1 := Block92416.hc11198123, hpExp := Block92416.hpExp1198123, ht := by decide },
  { original := ⟨92629, by norm_num⟩, p := 1198157, hp := Block92416.hp1198157, r := 238941, t := 1086258, hrt := by decide, hc1 := Block92416.hc11198157, hpExp := Block92416.hpExp1198157, ht := by decide },
  { original := ⟨92630, by norm_num⟩, p := 1198189, hp := Block92416.hp1198189, r := 248964, t := 1106130, hrt := by decide, hc1 := Block92416.hc11198189, hpExp := Block92416.hpExp1198189, ht := by decide },
  { original := ⟨92631, by norm_num⟩, p := 1198201, hp := Block92416.hp1198201, r := 398676, t := 284614, hrt := by decide, hc1 := Block92416.hc11198201, hpExp := Block92416.hpExp1198201, ht := by decide },
  { original := ⟨92632, by norm_num⟩, p := 1198201, hp := Block92416.hp1198201, r := 816482, t := 524925, hrt := by decide, hc1 := Block92416.hc11198201, hpExp := Block92416.hpExp1198201, ht := by decide },
  { original := ⟨92633, by norm_num⟩, p := 1198201, hp := Block92416.hp1198201, r := 904101, t := 388662, hrt := by decide, hc1 := Block92416.hc11198201, hpExp := Block92416.hpExp1198201, ht := by decide },
  { original := ⟨92634, by norm_num⟩, p := 1198217, hp := Block92416.hp1198217, r := 1060395, t := 1009349, hrt := by decide, hc1 := Block92416.hc11198217, hpExp := Block92416.hpExp1198217, ht := by decide },
  { original := ⟨92635, by norm_num⟩, p := 1198229, hp := Block92416.hp1198229, r := 601239, t := 37167, hrt := by decide, hc1 := Block92416.hc11198229, hpExp := Block92416.hpExp1198229, ht := by decide },
  { original := ⟨92636, by norm_num⟩, p := 1198229, hp := Block92416.hp1198229, r := 635164, t := 764120, hrt := by decide, hc1 := Block92416.hc11198229, hpExp := Block92416.hpExp1198229, ht := by decide },
  { original := ⟨92637, by norm_num⟩, p := 1198229, hp := Block92416.hp1198229, r := 859429, t := 396942, hrt := by decide, hc1 := Block92416.hc11198229, hpExp := Block92416.hpExp1198229, ht := by decide },
  { original := ⟨92638, by norm_num⟩, p := 1198259, hp := Block92416.hp1198259, r := 58842, t := 1090593, hrt := by decide, hc1 := Block92416.hc11198259, hpExp := Block92416.hpExp1198259, ht := by decide },
  { original := ⟨92639, by norm_num⟩, p := 1198261, hp := Block92416.hp1198261, r := 158741, t := 1020477, hrt := by decide, hc1 := Block92416.hc11198261, hpExp := Block92416.hpExp1198261, ht := by decide },
  { original := ⟨92640, by norm_num⟩, p := 1198289, hp := Block92416.hp1198289, r := 236369, t := 493700, hrt := by decide, hc1 := Block92416.hc11198289, hpExp := Block92416.hpExp1198289, ht := by decide },
  { original := ⟨92641, by norm_num⟩, p := 1198291, hp := Block92416.hp1198291, r := 1053551, t := 435473, hrt := by decide, hc1 := Block92416.hc11198291, hpExp := Block92416.hpExp1198291, ht := by decide },
  { original := ⟨92642, by norm_num⟩, p := 1198303, hp := Block92416.hp1198303, r := 796444, t := 732479, hrt := by decide, hc1 := Block92416.hc11198303, hpExp := Block92416.hpExp1198303, ht := by decide },
  { original := ⟨92643, by norm_num⟩, p := 1198321, hp := Block92416.hp1198321, r := 623808, t := 485313, hrt := by decide, hc1 := Block92416.hc11198321, hpExp := Block92416.hpExp1198321, ht := by decide },
  { original := ⟨92644, by norm_num⟩, p := 1198343, hp := Block92416.hp1198343, r := 14635, t := 210461, hrt := by decide, hc1 := Block92416.hc11198343, hpExp := Block92416.hpExp1198343, ht := by decide },
  { original := ⟨92645, by norm_num⟩, p := 1198343, hp := Block92416.hp1198343, r := 942548, t := 142884, hrt := by decide, hc1 := Block92416.hc11198343, hpExp := Block92416.hpExp1198343, ht := by decide },
  { original := ⟨92646, by norm_num⟩, p := 1198343, hp := Block92416.hp1198343, r := 1008533, t := 844998, hrt := by decide, hc1 := Block92416.hc11198343, hpExp := Block92416.hpExp1198343, ht := by decide },
  { original := ⟨92647, by norm_num⟩, p := 1198363, hp := Block92416.hp1198363, r := 1172417, t := 1065002, hrt := by decide, hc1 := Block92416.hc11198363, hpExp := Block92416.hpExp1198363, ht := by decide },
  { original := ⟨92648, by norm_num⟩, p := 1198399, hp := Block92416.hp1198399, r := 525669, t := 613567, hrt := by decide, hc1 := Block92416.hc11198399, hpExp := Block92416.hpExp1198399, ht := by decide },
  { original := ⟨92649, by norm_num⟩, p := 1198411, hp := Block92416.hp1198411, r := 286573, t := 956324, hrt := by decide, hc1 := Block92416.hc11198411, hpExp := Block92416.hpExp1198411, ht := by decide },
  { original := ⟨92650, by norm_num⟩, p := 1198447, hp := Block92416.hp1198447, r := 52757, t := 376777, hrt := by decide, hc1 := Block92416.hc11198447, hpExp := Block92416.hpExp1198447, ht := by decide },
  { original := ⟨92651, by norm_num⟩, p := 1198447, hp := Block92416.hp1198447, r := 246761, t := 1041290, hrt := by decide, hc1 := Block92416.hc11198447, hpExp := Block92416.hpExp1198447, ht := by decide },
  { original := ⟨92652, by norm_num⟩, p := 1198447, hp := Block92416.hp1198447, r := 1102871, t := 978827, hrt := by decide, hc1 := Block92416.hc11198447, hpExp := Block92416.hpExp1198447, ht := by decide },
  { original := ⟨92653, by norm_num⟩, p := 1198481, hp := Block92416.hp1198481, r := 798515, t := 1128749, hrt := by decide, hc1 := Block92416.hc11198481, hpExp := Block92416.hpExp1198481, ht := by decide },
  { original := ⟨92654, by norm_num⟩, p := 1198481, hp := Block92416.hp1198481, r := 839111, t := 117984, hrt := by decide, hc1 := Block92416.hc11198481, hpExp := Block92416.hpExp1198481, ht := by decide },
  { original := ⟨92655, by norm_num⟩, p := 1198481, hp := Block92416.hp1198481, r := 969184, t := 1150229, hrt := by decide, hc1 := Block92416.hc11198481, hpExp := Block92416.hpExp1198481, ht := by decide },
  { original := ⟨92656, by norm_num⟩, p := 1198511, hp := Block92416.hp1198511, r := 505879, t := 526384, hrt := by decide, hc1 := Block92416.hc11198511, hpExp := Block92416.hpExp1198511, ht := by decide },
  { original := ⟨92657, by norm_num⟩, p := 1198523, hp := Block92416.hp1198523, r := 66218, t := 368470, hrt := by decide, hc1 := Block92416.hc11198523, hpExp := Block92416.hpExp1198523, ht := by decide },
  { original := ⟨92658, by norm_num⟩, p := 1198583, hp := Block92416.hp1198583, r := 868608, t := 540300, hrt := by decide, hc1 := Block92416.hc11198583, hpExp := Block92416.hpExp1198583, ht := by decide },
  { original := ⟨92659, by norm_num⟩, p := 1198621, hp := Block92416.hp1198621, r := 1026315, t := 948618, hrt := by decide, hc1 := Block92416.hc11198621, hpExp := Block92416.hpExp1198621, ht := by decide },
  { original := ⟨92660, by norm_num⟩, p := 1198643, hp := Block92416.hp1198643, r := 718018, t := 9821, hrt := by decide, hc1 := Block92416.hc11198643, hpExp := Block92416.hpExp1198643, ht := by decide },
  { original := ⟨92661, by norm_num⟩, p := 1198651, hp := Block92416.hp1198651, r := 786120, t := 805536, hrt := by decide, hc1 := Block92416.hc11198651, hpExp := Block92416.hpExp1198651, ht := by decide },
  { original := ⟨92662, by norm_num⟩, p := 1198661, hp := Block92416.hp1198661, r := 640817, t := 165796, hrt := by decide, hc1 := Block92416.hc11198661, hpExp := Block92416.hpExp1198661, ht := by decide },
  { original := ⟨92663, by norm_num⟩, p := 1198669, hp := Block92416.hp1198669, r := 315175, t := 1134560, hrt := by decide, hc1 := Block92416.hc11198669, hpExp := Block92416.hpExp1198669, ht := by decide },
  { original := ⟨92664, by norm_num⟩, p := 1198669, hp := Block92416.hp1198669, r := 338942, t := 236658, hrt := by decide, hc1 := Block92416.hc11198669, hpExp := Block92416.hpExp1198669, ht := by decide },
  { original := ⟨92665, by norm_num⟩, p := 1198669, hp := Block92416.hp1198669, r := 1143666, t := 1026120, hrt := by decide, hc1 := Block92416.hc11198669, hpExp := Block92416.hpExp1198669, ht := by decide },
  { original := ⟨92666, by norm_num⟩, p := 1198727, hp := Block92416.hp1198727, r := 1052297, t := 1086941, hrt := by decide, hc1 := Block92416.hc11198727, hpExp := Block92416.hpExp1198727, ht := by decide },
  { original := ⟨92667, by norm_num⟩, p := 1198751, hp := Block92416.hp1198751, r := 158768, t := 33953, hrt := by decide, hc1 := Block92416.hc11198751, hpExp := Block92416.hpExp1198751, ht := by decide },
  { original := ⟨92668, by norm_num⟩, p := 1198793, hp := Block92416.hp1198793, r := 680695, t := 509253, hrt := by decide, hc1 := Block92416.hc11198793, hpExp := Block92416.hpExp1198793, ht := by decide },
  { original := ⟨92669, by norm_num⟩, p := 1198811, hp := Block92416.hp1198811, r := 361587, t := 1187875, hrt := by decide, hc1 := Block92416.hc11198811, hpExp := Block92416.hpExp1198811, ht := by decide },
  { original := ⟨92670, by norm_num⟩, p := 1198811, hp := Block92416.hp1198811, r := 461522, t := 452004, hrt := by decide, hc1 := Block92416.hc11198811, hpExp := Block92416.hpExp1198811, ht := by decide },
  { original := ⟨92671, by norm_num⟩, p := 1198811, hp := Block92416.hp1198811, r := 849728, t := 757743, hrt := by decide, hc1 := Block92416.hc11198811, hpExp := Block92416.hpExp1198811, ht := by decide },
  { original := ⟨92672, by norm_num⟩, p := 1198819, hp := Block92416.hp1198819, r := 148203, t := 1037591, hrt := by decide, hc1 := Block92416.hc11198819, hpExp := Block92416.hpExp1198819, ht := by decide },
  { original := ⟨92673, by norm_num⟩, p := 1198877, hp := Block92416.hp1198877, r := 707212, t := 449000, hrt := by decide, hc1 := Block92416.hc11198877, hpExp := Block92416.hpExp1198877, ht := by decide },
  { original := ⟨92674, by norm_num⟩, p := 1198927, hp := Block92416.hp1198927, r := 41958, t := 358021, hrt := by decide, hc1 := Block92416.hc11198927, hpExp := Block92416.hpExp1198927, ht := by decide },
  { original := ⟨92675, by norm_num⟩, p := 1198949, hp := Block92416.hp1198949, r := 1067199, t := 369064, hrt := by decide, hc1 := Block92416.hc11198949, hpExp := Block92416.hpExp1198949, ht := by decide },
  { original := ⟨92676, by norm_num⟩, p := 1198973, hp := Block92416.hp1198973, r := 452068, t := 250002, hrt := by decide, hc1 := Block92416.hc11198973, hpExp := Block92416.hpExp1198973, ht := by decide },
  { original := ⟨92677, by norm_num⟩, p := 1198979, hp := Block92416.hp1198979, r := 121614, t := 465982, hrt := by decide, hc1 := Block92416.hc11198979, hpExp := Block92416.hpExp1198979, ht := by decide },
  { original := ⟨92678, by norm_num⟩, p := 1198979, hp := Block92416.hp1198979, r := 457621, t := 327437, hrt := by decide, hc1 := Block92416.hc11198979, hpExp := Block92416.hpExp1198979, ht := by decide },
  { original := ⟨92679, by norm_num⟩, p := 1198979, hp := Block92416.hp1198979, r := 840568, t := 405560, hrt := by decide, hc1 := Block92416.hc11198979, hpExp := Block92416.hpExp1198979, ht := by decide },
  { original := ⟨92680, by norm_num⟩, p := 1198991, hp := Block92416.hp1198991, r := 923250, t := 840539, hrt := by decide, hc1 := Block92416.hc11198991, hpExp := Block92416.hpExp1198991, ht := by decide },
  { original := ⟨92681, by norm_num⟩, p := 1198999, hp := Block92416.hp1198999, r := 346868, t := 5489, hrt := by decide, hc1 := Block92416.hc11198999, hpExp := Block92416.hpExp1198999, ht := by decide },
  { original := ⟨92682, by norm_num⟩, p := 1199039, hp := Block92416.hp1199039, r := 499078, t := 1979, hrt := by decide, hc1 := Block92416.hc11199039, hpExp := Block92416.hpExp1199039, ht := by decide },
  { original := ⟨92683, by norm_num⟩, p := 1199047, hp := Block92416.hp1199047, r := 226839, t := 905801, hrt := by decide, hc1 := Block92416.hc11199047, hpExp := Block92416.hpExp1199047, ht := by decide },
  { original := ⟨92684, by norm_num⟩, p := 1199047, hp := Block92416.hp1199047, r := 656192, t := 1087409, hrt := by decide, hc1 := Block92416.hc11199047, hpExp := Block92416.hpExp1199047, ht := by decide },
  { original := ⟨92685, by norm_num⟩, p := 1199047, hp := Block92416.hp1199047, r := 903263, t := 404884, hrt := by decide, hc1 := Block92416.hc11199047, hpExp := Block92416.hpExp1199047, ht := by decide },
  { original := ⟨92686, by norm_num⟩, p := 1199083, hp := Block92416.hp1199083, r := 542247, t := 1136055, hrt := by decide, hc1 := Block92416.hc11199083, hpExp := Block92416.hpExp1199083, ht := by decide },
  { original := ⟨92687, by norm_num⟩, p := 1199083, hp := Block92416.hp1199083, r := 716309, t := 338375, hrt := by decide, hc1 := Block92416.hc11199083, hpExp := Block92416.hpExp1199083, ht := by decide },
  { original := ⟨92688, by norm_num⟩, p := 1199083, hp := Block92416.hp1199083, r := 875742, t := 923736, hrt := by decide, hc1 := Block92416.hc11199083, hpExp := Block92416.hpExp1199083, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime92416 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert92416 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert92416_original : CertSeq 92416 cert92416 := by intro i; fin_cases i <;> rfl

theorem cert92416_rawRoot (i : Fin 256) : rawEval (cert92416 i).p (cert92416 i).r = 0 := by
  exact cert_rawRoot (cert92416 i)

@[simp] theorem prime92416_absNorm (i : Fin 256) :
    (prime92416 i).asIdeal.absNorm = (cert92416 i).p := by
  simp [prime92416]

@[simp] theorem prime92416_inertiaDeg (i : Fin 256) :
    (prime92416 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime92416]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert92416_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert92416_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime92416_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime92416_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
