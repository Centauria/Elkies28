import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block43520
theorem hp527929 : Nat.Prime 527929 := by norm_num
theorem hc1527929 : (K28Cubic.c1 : ZMod 527929) ≠ 0 := by decide
theorem hpExp527929 : ¬ 527929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 527929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp527941 : Nat.Prime 527941 := by norm_num
theorem hc1527941 : (K28Cubic.c1 : ZMod 527941) ≠ 0 := by decide
theorem hpExp527941 : ¬ 527941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 527941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp527981 : Nat.Prime 527981 := by norm_num
theorem hc1527981 : (K28Cubic.c1 : ZMod 527981) ≠ 0 := by decide
theorem hpExp527981 : ¬ 527981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 527981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp527983 : Nat.Prime 527983 := by norm_num
theorem hc1527983 : (K28Cubic.c1 : ZMod 527983) ≠ 0 := by decide
theorem hpExp527983 : ¬ 527983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 527983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp527987 : Nat.Prime 527987 := by norm_num
theorem hc1527987 : (K28Cubic.c1 : ZMod 527987) ≠ 0 := by decide
theorem hpExp527987 : ¬ 527987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 527987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp527993 : Nat.Prime 527993 := by norm_num
theorem hc1527993 : (K28Cubic.c1 : ZMod 527993) ≠ 0 := by decide
theorem hpExp527993 : ¬ 527993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 527993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp528013 : Nat.Prime 528013 := by norm_num
theorem hc1528013 : (K28Cubic.c1 : ZMod 528013) ≠ 0 := by decide
theorem hpExp528013 : ¬ 528013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 528013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp528041 : Nat.Prime 528041 := by norm_num
theorem hc1528041 : (K28Cubic.c1 : ZMod 528041) ≠ 0 := by decide
theorem hpExp528041 : ¬ 528041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 528041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp528043 : Nat.Prime 528043 := by norm_num
theorem hc1528043 : (K28Cubic.c1 : ZMod 528043) ≠ 0 := by decide
theorem hpExp528043 : ¬ 528043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 528043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp528097 : Nat.Prime 528097 := by norm_num
theorem hc1528097 : (K28Cubic.c1 : ZMod 528097) ≠ 0 := by decide
theorem hpExp528097 : ¬ 528097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 528097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp528127 : Nat.Prime 528127 := by norm_num
theorem hc1528127 : (K28Cubic.c1 : ZMod 528127) ≠ 0 := by decide
theorem hpExp528127 : ¬ 528127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 528127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp528131 : Nat.Prime 528131 := by norm_num
theorem hc1528131 : (K28Cubic.c1 : ZMod 528131) ≠ 0 := by decide
theorem hpExp528131 : ¬ 528131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 528131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp528137 : Nat.Prime 528137 := by norm_num
theorem hc1528137 : (K28Cubic.c1 : ZMod 528137) ≠ 0 := by decide
theorem hpExp528137 : ¬ 528137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 528137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp528163 : Nat.Prime 528163 := by norm_num
theorem hc1528163 : (K28Cubic.c1 : ZMod 528163) ≠ 0 := by decide
theorem hpExp528163 : ¬ 528163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 528163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp528167 : Nat.Prime 528167 := by norm_num
theorem hc1528167 : (K28Cubic.c1 : ZMod 528167) ≠ 0 := by decide
theorem hpExp528167 : ¬ 528167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 528167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp528191 : Nat.Prime 528191 := by norm_num
theorem hc1528191 : (K28Cubic.c1 : ZMod 528191) ≠ 0 := by decide
theorem hpExp528191 : ¬ 528191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 528191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp528197 : Nat.Prime 528197 := by norm_num
theorem hc1528197 : (K28Cubic.c1 : ZMod 528197) ≠ 0 := by decide
theorem hpExp528197 : ¬ 528197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 528197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp528217 : Nat.Prime 528217 := by norm_num
theorem hc1528217 : (K28Cubic.c1 : ZMod 528217) ≠ 0 := by decide
theorem hpExp528217 : ¬ 528217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 528217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp528223 : Nat.Prime 528223 := by norm_num
theorem hc1528223 : (K28Cubic.c1 : ZMod 528223) ≠ 0 := by decide
theorem hpExp528223 : ¬ 528223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 528223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp528247 : Nat.Prime 528247 := by norm_num
theorem hc1528247 : (K28Cubic.c1 : ZMod 528247) ≠ 0 := by decide
theorem hpExp528247 : ¬ 528247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 528247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp528263 : Nat.Prime 528263 := by norm_num
theorem hc1528263 : (K28Cubic.c1 : ZMod 528263) ≠ 0 := by decide
theorem hpExp528263 : ¬ 528263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 528263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp528299 : Nat.Prime 528299 := by norm_num
theorem hc1528299 : (K28Cubic.c1 : ZMod 528299) ≠ 0 := by decide
theorem hpExp528299 : ¬ 528299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 528299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp528313 : Nat.Prime 528313 := by norm_num
theorem hc1528313 : (K28Cubic.c1 : ZMod 528313) ≠ 0 := by decide
theorem hpExp528313 : ¬ 528313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 528313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp528317 : Nat.Prime 528317 := by norm_num
theorem hc1528317 : (K28Cubic.c1 : ZMod 528317) ≠ 0 := by decide
theorem hpExp528317 : ¬ 528317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 528317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp528329 : Nat.Prime 528329 := by norm_num
theorem hc1528329 : (K28Cubic.c1 : ZMod 528329) ≠ 0 := by decide
theorem hpExp528329 : ¬ 528329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 528329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp528373 : Nat.Prime 528373 := by norm_num
theorem hc1528373 : (K28Cubic.c1 : ZMod 528373) ≠ 0 := by decide
theorem hpExp528373 : ¬ 528373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 528373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp528391 : Nat.Prime 528391 := by norm_num
theorem hc1528391 : (K28Cubic.c1 : ZMod 528391) ≠ 0 := by decide
theorem hpExp528391 : ¬ 528391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 528391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp528401 : Nat.Prime 528401 := by norm_num
theorem hc1528401 : (K28Cubic.c1 : ZMod 528401) ≠ 0 := by decide
theorem hpExp528401 : ¬ 528401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 528401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp528419 : Nat.Prime 528419 := by norm_num
theorem hc1528419 : (K28Cubic.c1 : ZMod 528419) ≠ 0 := by decide
theorem hpExp528419 : ¬ 528419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 528419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp528433 : Nat.Prime 528433 := by norm_num
theorem hc1528433 : (K28Cubic.c1 : ZMod 528433) ≠ 0 := by decide
theorem hpExp528433 : ¬ 528433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 528433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp528487 : Nat.Prime 528487 := by norm_num
theorem hc1528487 : (K28Cubic.c1 : ZMod 528487) ≠ 0 := by decide
theorem hpExp528487 : ¬ 528487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 528487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp528511 : Nat.Prime 528511 := by norm_num
theorem hc1528511 : (K28Cubic.c1 : ZMod 528511) ≠ 0 := by decide
theorem hpExp528511 : ¬ 528511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 528511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp528527 : Nat.Prime 528527 := by norm_num
theorem hc1528527 : (K28Cubic.c1 : ZMod 528527) ≠ 0 := by decide
theorem hpExp528527 : ¬ 528527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 528527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp528559 : Nat.Prime 528559 := by norm_num
theorem hc1528559 : (K28Cubic.c1 : ZMod 528559) ≠ 0 := by decide
theorem hpExp528559 : ¬ 528559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 528559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp528611 : Nat.Prime 528611 := by norm_num
theorem hc1528611 : (K28Cubic.c1 : ZMod 528611) ≠ 0 := by decide
theorem hpExp528611 : ¬ 528611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 528611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp528623 : Nat.Prime 528623 := by norm_num
theorem hc1528623 : (K28Cubic.c1 : ZMod 528623) ≠ 0 := by decide
theorem hpExp528623 : ¬ 528623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 528623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp528629 : Nat.Prime 528629 := by norm_num
theorem hc1528629 : (K28Cubic.c1 : ZMod 528629) ≠ 0 := by decide
theorem hpExp528629 : ¬ 528629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 528629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp528631 : Nat.Prime 528631 := by norm_num
theorem hc1528631 : (K28Cubic.c1 : ZMod 528631) ≠ 0 := by decide
theorem hpExp528631 : ¬ 528631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 528631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp528659 : Nat.Prime 528659 := by norm_num
theorem hc1528659 : (K28Cubic.c1 : ZMod 528659) ≠ 0 := by decide
theorem hpExp528659 : ¬ 528659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 528659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp528667 : Nat.Prime 528667 := by norm_num
theorem hc1528667 : (K28Cubic.c1 : ZMod 528667) ≠ 0 := by decide
theorem hpExp528667 : ¬ 528667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 528667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp528679 : Nat.Prime 528679 := by norm_num
theorem hc1528679 : (K28Cubic.c1 : ZMod 528679) ≠ 0 := by decide
theorem hpExp528679 : ¬ 528679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 528679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp528691 : Nat.Prime 528691 := by norm_num
theorem hc1528691 : (K28Cubic.c1 : ZMod 528691) ≠ 0 := by decide
theorem hpExp528691 : ¬ 528691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 528691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp528707 : Nat.Prime 528707 := by norm_num
theorem hc1528707 : (K28Cubic.c1 : ZMod 528707) ≠ 0 := by decide
theorem hpExp528707 : ¬ 528707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 528707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp528709 : Nat.Prime 528709 := by norm_num
theorem hc1528709 : (K28Cubic.c1 : ZMod 528709) ≠ 0 := by decide
theorem hpExp528709 : ¬ 528709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 528709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp528719 : Nat.Prime 528719 := by norm_num
theorem hc1528719 : (K28Cubic.c1 : ZMod 528719) ≠ 0 := by decide
theorem hpExp528719 : ¬ 528719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 528719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp528763 : Nat.Prime 528763 := by norm_num
theorem hc1528763 : (K28Cubic.c1 : ZMod 528763) ≠ 0 := by decide
theorem hpExp528763 : ¬ 528763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 528763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp528779 : Nat.Prime 528779 := by norm_num
theorem hc1528779 : (K28Cubic.c1 : ZMod 528779) ≠ 0 := by decide
theorem hpExp528779 : ¬ 528779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 528779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp528791 : Nat.Prime 528791 := by norm_num
theorem hc1528791 : (K28Cubic.c1 : ZMod 528791) ≠ 0 := by decide
theorem hpExp528791 : ¬ 528791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 528791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp528799 : Nat.Prime 528799 := by norm_num
theorem hc1528799 : (K28Cubic.c1 : ZMod 528799) ≠ 0 := by decide
theorem hpExp528799 : ¬ 528799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 528799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp528821 : Nat.Prime 528821 := by norm_num
theorem hc1528821 : (K28Cubic.c1 : ZMod 528821) ≠ 0 := by decide
theorem hpExp528821 : ¬ 528821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 528821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp528823 : Nat.Prime 528823 := by norm_num
theorem hc1528823 : (K28Cubic.c1 : ZMod 528823) ≠ 0 := by decide
theorem hpExp528823 : ¬ 528823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 528823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp528863 : Nat.Prime 528863 := by norm_num
theorem hc1528863 : (K28Cubic.c1 : ZMod 528863) ≠ 0 := by decide
theorem hpExp528863 : ¬ 528863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 528863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp528877 : Nat.Prime 528877 := by norm_num
theorem hc1528877 : (K28Cubic.c1 : ZMod 528877) ≠ 0 := by decide
theorem hpExp528877 : ¬ 528877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 528877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp528881 : Nat.Prime 528881 := by norm_num
theorem hc1528881 : (K28Cubic.c1 : ZMod 528881) ≠ 0 := by decide
theorem hpExp528881 : ¬ 528881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 528881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp528911 : Nat.Prime 528911 := by norm_num
theorem hc1528911 : (K28Cubic.c1 : ZMod 528911) ≠ 0 := by decide
theorem hpExp528911 : ¬ 528911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 528911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp528947 : Nat.Prime 528947 := by norm_num
theorem hc1528947 : (K28Cubic.c1 : ZMod 528947) ≠ 0 := by decide
theorem hpExp528947 : ¬ 528947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 528947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp528967 : Nat.Prime 528967 := by norm_num
theorem hc1528967 : (K28Cubic.c1 : ZMod 528967) ≠ 0 := by decide
theorem hpExp528967 : ¬ 528967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 528967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp528973 : Nat.Prime 528973 := by norm_num
theorem hc1528973 : (K28Cubic.c1 : ZMod 528973) ≠ 0 := by decide
theorem hpExp528973 : ¬ 528973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 528973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp529003 : Nat.Prime 529003 := by norm_num
theorem hc1529003 : (K28Cubic.c1 : ZMod 529003) ≠ 0 := by decide
theorem hpExp529003 : ¬ 529003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 529003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp529007 : Nat.Prime 529007 := by norm_num
theorem hc1529007 : (K28Cubic.c1 : ZMod 529007) ≠ 0 := by decide
theorem hpExp529007 : ¬ 529007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 529007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp529033 : Nat.Prime 529033 := by norm_num
theorem hc1529033 : (K28Cubic.c1 : ZMod 529033) ≠ 0 := by decide
theorem hpExp529033 : ¬ 529033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 529033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp529049 : Nat.Prime 529049 := by norm_num
theorem hc1529049 : (K28Cubic.c1 : ZMod 529049) ≠ 0 := by decide
theorem hpExp529049 : ¬ 529049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 529049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp529051 : Nat.Prime 529051 := by norm_num
theorem hc1529051 : (K28Cubic.c1 : ZMod 529051) ≠ 0 := by decide
theorem hpExp529051 : ¬ 529051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 529051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp529097 : Nat.Prime 529097 := by norm_num
theorem hc1529097 : (K28Cubic.c1 : ZMod 529097) ≠ 0 := by decide
theorem hpExp529097 : ¬ 529097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 529097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp529103 : Nat.Prime 529103 := by norm_num
theorem hc1529103 : (K28Cubic.c1 : ZMod 529103) ≠ 0 := by decide
theorem hpExp529103 : ¬ 529103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 529103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp529117 : Nat.Prime 529117 := by norm_num
theorem hc1529117 : (K28Cubic.c1 : ZMod 529117) ≠ 0 := by decide
theorem hpExp529117 : ¬ 529117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 529117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp529129 : Nat.Prime 529129 := by norm_num
theorem hc1529129 : (K28Cubic.c1 : ZMod 529129) ≠ 0 := by decide
theorem hpExp529129 : ¬ 529129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 529129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp529153 : Nat.Prime 529153 := by norm_num
theorem hc1529153 : (K28Cubic.c1 : ZMod 529153) ≠ 0 := by decide
theorem hpExp529153 : ¬ 529153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 529153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp529157 : Nat.Prime 529157 := by norm_num
theorem hc1529157 : (K28Cubic.c1 : ZMod 529157) ≠ 0 := by decide
theorem hpExp529157 : ¬ 529157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 529157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp529181 : Nat.Prime 529181 := by norm_num
theorem hc1529181 : (K28Cubic.c1 : ZMod 529181) ≠ 0 := by decide
theorem hpExp529181 : ¬ 529181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 529181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp529183 : Nat.Prime 529183 := by norm_num
theorem hc1529183 : (K28Cubic.c1 : ZMod 529183) ≠ 0 := by decide
theorem hpExp529183 : ¬ 529183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 529183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp529213 : Nat.Prime 529213 := by norm_num
theorem hc1529213 : (K28Cubic.c1 : ZMod 529213) ≠ 0 := by decide
theorem hpExp529213 : ¬ 529213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 529213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp529229 : Nat.Prime 529229 := by norm_num
theorem hc1529229 : (K28Cubic.c1 : ZMod 529229) ≠ 0 := by decide
theorem hpExp529229 : ¬ 529229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 529229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp529237 : Nat.Prime 529237 := by norm_num
theorem hc1529237 : (K28Cubic.c1 : ZMod 529237) ≠ 0 := by decide
theorem hpExp529237 : ¬ 529237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 529237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp529259 : Nat.Prime 529259 := by norm_num
theorem hc1529259 : (K28Cubic.c1 : ZMod 529259) ≠ 0 := by decide
theorem hpExp529259 : ¬ 529259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 529259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp529273 : Nat.Prime 529273 := by norm_num
theorem hc1529273 : (K28Cubic.c1 : ZMod 529273) ≠ 0 := by decide
theorem hpExp529273 : ¬ 529273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 529273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp529301 : Nat.Prime 529301 := by norm_num
theorem hc1529301 : (K28Cubic.c1 : ZMod 529301) ≠ 0 := by decide
theorem hpExp529301 : ¬ 529301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 529301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp529327 : Nat.Prime 529327 := by norm_num
theorem hc1529327 : (K28Cubic.c1 : ZMod 529327) ≠ 0 := by decide
theorem hpExp529327 : ¬ 529327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 529327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp529343 : Nat.Prime 529343 := by norm_num
theorem hc1529343 : (K28Cubic.c1 : ZMod 529343) ≠ 0 := by decide
theorem hpExp529343 : ¬ 529343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 529343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp529357 : Nat.Prime 529357 := by norm_num
theorem hc1529357 : (K28Cubic.c1 : ZMod 529357) ≠ 0 := by decide
theorem hpExp529357 : ¬ 529357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 529357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp529381 : Nat.Prime 529381 := by norm_num
theorem hc1529381 : (K28Cubic.c1 : ZMod 529381) ≠ 0 := by decide
theorem hpExp529381 : ¬ 529381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 529381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp529393 : Nat.Prime 529393 := by norm_num
theorem hc1529393 : (K28Cubic.c1 : ZMod 529393) ≠ 0 := by decide
theorem hpExp529393 : ¬ 529393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 529393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp529421 : Nat.Prime 529421 := by norm_num
theorem hc1529421 : (K28Cubic.c1 : ZMod 529421) ≠ 0 := by decide
theorem hpExp529421 : ¬ 529421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 529421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp529489 : Nat.Prime 529489 := by norm_num
theorem hc1529489 : (K28Cubic.c1 : ZMod 529489) ≠ 0 := by decide
theorem hpExp529489 : ¬ 529489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 529489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp529513 : Nat.Prime 529513 := by norm_num
theorem hc1529513 : (K28Cubic.c1 : ZMod 529513) ≠ 0 := by decide
theorem hpExp529513 : ¬ 529513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 529513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp529517 : Nat.Prime 529517 := by norm_num
theorem hc1529517 : (K28Cubic.c1 : ZMod 529517) ≠ 0 := by decide
theorem hpExp529517 : ¬ 529517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 529517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp529547 : Nat.Prime 529547 := by norm_num
theorem hc1529547 : (K28Cubic.c1 : ZMod 529547) ≠ 0 := by decide
theorem hpExp529547 : ¬ 529547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 529547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp529603 : Nat.Prime 529603 := by norm_num
theorem hc1529603 : (K28Cubic.c1 : ZMod 529603) ≠ 0 := by decide
theorem hpExp529603 : ¬ 529603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 529603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp529649 : Nat.Prime 529649 := by norm_num
theorem hc1529649 : (K28Cubic.c1 : ZMod 529649) ≠ 0 := by decide
theorem hpExp529649 : ¬ 529649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 529649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp529657 : Nat.Prime 529657 := by norm_num
theorem hc1529657 : (K28Cubic.c1 : ZMod 529657) ≠ 0 := by decide
theorem hpExp529657 : ¬ 529657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 529657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp529673 : Nat.Prime 529673 := by norm_num
theorem hc1529673 : (K28Cubic.c1 : ZMod 529673) ≠ 0 := by decide
theorem hpExp529673 : ¬ 529673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 529673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp529681 : Nat.Prime 529681 := by norm_num
theorem hc1529681 : (K28Cubic.c1 : ZMod 529681) ≠ 0 := by decide
theorem hpExp529681 : ¬ 529681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 529681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp529687 : Nat.Prime 529687 := by norm_num
theorem hc1529687 : (K28Cubic.c1 : ZMod 529687) ≠ 0 := by decide
theorem hpExp529687 : ¬ 529687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 529687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp529691 : Nat.Prime 529691 := by norm_num
theorem hc1529691 : (K28Cubic.c1 : ZMod 529691) ≠ 0 := by decide
theorem hpExp529691 : ¬ 529691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 529691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp529693 : Nat.Prime 529693 := by norm_num
theorem hc1529693 : (K28Cubic.c1 : ZMod 529693) ≠ 0 := by decide
theorem hpExp529693 : ¬ 529693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 529693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp529741 : Nat.Prime 529741 := by norm_num
theorem hc1529741 : (K28Cubic.c1 : ZMod 529741) ≠ 0 := by decide
theorem hpExp529741 : ¬ 529741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 529741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp529751 : Nat.Prime 529751 := by norm_num
theorem hc1529751 : (K28Cubic.c1 : ZMod 529751) ≠ 0 := by decide
theorem hpExp529751 : ¬ 529751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 529751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp529813 : Nat.Prime 529813 := by norm_num
theorem hc1529813 : (K28Cubic.c1 : ZMod 529813) ≠ 0 := by decide
theorem hpExp529813 : ¬ 529813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 529813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp529829 : Nat.Prime 529829 := by norm_num
theorem hc1529829 : (K28Cubic.c1 : ZMod 529829) ≠ 0 := by decide
theorem hpExp529829 : ¬ 529829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 529829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp529847 : Nat.Prime 529847 := by norm_num
theorem hc1529847 : (K28Cubic.c1 : ZMod 529847) ≠ 0 := by decide
theorem hpExp529847 : ¬ 529847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 529847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp529871 : Nat.Prime 529871 := by norm_num
theorem hc1529871 : (K28Cubic.c1 : ZMod 529871) ≠ 0 := by decide
theorem hpExp529871 : ¬ 529871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 529871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp529933 : Nat.Prime 529933 := by norm_num
theorem hc1529933 : (K28Cubic.c1 : ZMod 529933) ≠ 0 := by decide
theorem hpExp529933 : ¬ 529933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 529933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp529939 : Nat.Prime 529939 := by norm_num
theorem hc1529939 : (K28Cubic.c1 : ZMod 529939) ≠ 0 := by decide
theorem hpExp529939 : ¬ 529939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 529939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp529957 : Nat.Prime 529957 := by norm_num
theorem hc1529957 : (K28Cubic.c1 : ZMod 529957) ≠ 0 := by decide
theorem hpExp529957 : ¬ 529957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 529957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp529961 : Nat.Prime 529961 := by norm_num
theorem hc1529961 : (K28Cubic.c1 : ZMod 529961) ≠ 0 := by decide
theorem hpExp529961 : ¬ 529961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 529961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp529973 : Nat.Prime 529973 := by norm_num
theorem hc1529973 : (K28Cubic.c1 : ZMod 529973) ≠ 0 := by decide
theorem hpExp529973 : ¬ 529973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 529973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp529979 : Nat.Prime 529979 := by norm_num
theorem hc1529979 : (K28Cubic.c1 : ZMod 529979) ≠ 0 := by decide
theorem hpExp529979 : ¬ 529979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 529979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp530021 : Nat.Prime 530021 := by norm_num
theorem hc1530021 : (K28Cubic.c1 : ZMod 530021) ≠ 0 := by decide
theorem hpExp530021 : ¬ 530021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 530021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp530027 : Nat.Prime 530027 := by norm_num
theorem hc1530027 : (K28Cubic.c1 : ZMod 530027) ≠ 0 := by decide
theorem hpExp530027 : ¬ 530027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 530027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp530041 : Nat.Prime 530041 := by norm_num
theorem hc1530041 : (K28Cubic.c1 : ZMod 530041) ≠ 0 := by decide
theorem hpExp530041 : ¬ 530041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 530041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp530063 : Nat.Prime 530063 := by norm_num
theorem hc1530063 : (K28Cubic.c1 : ZMod 530063) ≠ 0 := by decide
theorem hpExp530063 : ¬ 530063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 530063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp530093 : Nat.Prime 530093 := by norm_num
theorem hc1530093 : (K28Cubic.c1 : ZMod 530093) ≠ 0 := by decide
theorem hpExp530093 : ¬ 530093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 530093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp530129 : Nat.Prime 530129 := by norm_num
theorem hc1530129 : (K28Cubic.c1 : ZMod 530129) ≠ 0 := by decide
theorem hpExp530129 : ¬ 530129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 530129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp530137 : Nat.Prime 530137 := by norm_num
theorem hc1530137 : (K28Cubic.c1 : ZMod 530137) ≠ 0 := by decide
theorem hpExp530137 : ¬ 530137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 530137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp530143 : Nat.Prime 530143 := by norm_num
theorem hc1530143 : (K28Cubic.c1 : ZMod 530143) ≠ 0 := by decide
theorem hpExp530143 : ¬ 530143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 530143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp530183 : Nat.Prime 530183 := by norm_num
theorem hc1530183 : (K28Cubic.c1 : ZMod 530183) ≠ 0 := by decide
theorem hpExp530183 : ¬ 530183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 530183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp530197 : Nat.Prime 530197 := by norm_num
theorem hc1530197 : (K28Cubic.c1 : ZMod 530197) ≠ 0 := by decide
theorem hpExp530197 : ¬ 530197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 530197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp530203 : Nat.Prime 530203 := by norm_num
theorem hc1530203 : (K28Cubic.c1 : ZMod 530203) ≠ 0 := by decide
theorem hpExp530203 : ¬ 530203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 530203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp530209 : Nat.Prime 530209 := by norm_num
theorem hc1530209 : (K28Cubic.c1 : ZMod 530209) ≠ 0 := by decide
theorem hpExp530209 : ¬ 530209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 530209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp530261 : Nat.Prime 530261 := by norm_num
theorem hc1530261 : (K28Cubic.c1 : ZMod 530261) ≠ 0 := by decide
theorem hpExp530261 : ¬ 530261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 530261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp530279 : Nat.Prime 530279 := by norm_num
theorem hc1530279 : (K28Cubic.c1 : ZMod 530279) ≠ 0 := by decide
theorem hpExp530279 : ¬ 530279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 530279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp530297 : Nat.Prime 530297 := by norm_num
theorem hc1530297 : (K28Cubic.c1 : ZMod 530297) ≠ 0 := by decide
theorem hpExp530297 : ¬ 530297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 530297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp530303 : Nat.Prime 530303 := by norm_num
theorem hc1530303 : (K28Cubic.c1 : ZMod 530303) ≠ 0 := by decide
theorem hpExp530303 : ¬ 530303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 530303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp530329 : Nat.Prime 530329 := by norm_num
theorem hc1530329 : (K28Cubic.c1 : ZMod 530329) ≠ 0 := by decide
theorem hpExp530329 : ¬ 530329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 530329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp530339 : Nat.Prime 530339 := by norm_num
theorem hc1530339 : (K28Cubic.c1 : ZMod 530339) ≠ 0 := by decide
theorem hpExp530339 : ¬ 530339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 530339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp530353 : Nat.Prime 530353 := by norm_num
theorem hc1530353 : (K28Cubic.c1 : ZMod 530353) ≠ 0 := by decide
theorem hpExp530353 : ¬ 530353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 530353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp530389 : Nat.Prime 530389 := by norm_num
theorem hc1530389 : (K28Cubic.c1 : ZMod 530389) ≠ 0 := by decide
theorem hpExp530389 : ¬ 530389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 530389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp530393 : Nat.Prime 530393 := by norm_num
theorem hc1530393 : (K28Cubic.c1 : ZMod 530393) ≠ 0 := by decide
theorem hpExp530393 : ¬ 530393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 530393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp530429 : Nat.Prime 530429 := by norm_num
theorem hc1530429 : (K28Cubic.c1 : ZMod 530429) ≠ 0 := by decide
theorem hpExp530429 : ¬ 530429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 530429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp530447 : Nat.Prime 530447 := by norm_num
theorem hc1530447 : (K28Cubic.c1 : ZMod 530447) ≠ 0 := by decide
theorem hpExp530447 : ¬ 530447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 530447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp530501 : Nat.Prime 530501 := by norm_num
theorem hc1530501 : (K28Cubic.c1 : ZMod 530501) ≠ 0 := by decide
theorem hpExp530501 : ¬ 530501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 530501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp530507 : Nat.Prime 530507 := by norm_num
theorem hc1530507 : (K28Cubic.c1 : ZMod 530507) ≠ 0 := by decide
theorem hpExp530507 : ¬ 530507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 530507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp530513 : Nat.Prime 530513 := by norm_num
theorem hc1530513 : (K28Cubic.c1 : ZMod 530513) ≠ 0 := by decide
theorem hpExp530513 : ¬ 530513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 530513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp530531 : Nat.Prime 530531 := by norm_num
theorem hc1530531 : (K28Cubic.c1 : ZMod 530531) ≠ 0 := by decide
theorem hpExp530531 : ¬ 530531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 530531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp530533 : Nat.Prime 530533 := by norm_num
theorem hc1530533 : (K28Cubic.c1 : ZMod 530533) ≠ 0 := by decide
theorem hpExp530533 : ¬ 530533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 530533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp530539 : Nat.Prime 530539 := by norm_num
theorem hc1530539 : (K28Cubic.c1 : ZMod 530539) ≠ 0 := by decide
theorem hpExp530539 : ¬ 530539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 530539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp530549 : Nat.Prime 530549 := by norm_num
theorem hc1530549 : (K28Cubic.c1 : ZMod 530549) ≠ 0 := by decide
theorem hpExp530549 : ¬ 530549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 530549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp530567 : Nat.Prime 530567 := by norm_num
theorem hc1530567 : (K28Cubic.c1 : ZMod 530567) ≠ 0 := by decide
theorem hpExp530567 : ¬ 530567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 530567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp530597 : Nat.Prime 530597 := by norm_num
theorem hc1530597 : (K28Cubic.c1 : ZMod 530597) ≠ 0 := by decide
theorem hpExp530597 : ¬ 530597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 530597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp530599 : Nat.Prime 530599 := by norm_num
theorem hc1530599 : (K28Cubic.c1 : ZMod 530599) ≠ 0 := by decide
theorem hpExp530599 : ¬ 530599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 530599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp530609 : Nat.Prime 530609 := by norm_num
theorem hc1530609 : (K28Cubic.c1 : ZMod 530609) ≠ 0 := by decide
theorem hpExp530609 : ¬ 530609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 530609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp530653 : Nat.Prime 530653 := by norm_num
theorem hc1530653 : (K28Cubic.c1 : ZMod 530653) ≠ 0 := by decide
theorem hpExp530653 : ¬ 530653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 530653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp530659 : Nat.Prime 530659 := by norm_num
theorem hc1530659 : (K28Cubic.c1 : ZMod 530659) ≠ 0 := by decide
theorem hpExp530659 : ¬ 530659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 530659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp530669 : Nat.Prime 530669 := by norm_num
theorem hc1530669 : (K28Cubic.c1 : ZMod 530669) ≠ 0 := by decide
theorem hpExp530669 : ¬ 530669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 530669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp530693 : Nat.Prime 530693 := by norm_num
theorem hc1530693 : (K28Cubic.c1 : ZMod 530693) ≠ 0 := by decide
theorem hpExp530693 : ¬ 530693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 530693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp530701 : Nat.Prime 530701 := by norm_num
theorem hc1530701 : (K28Cubic.c1 : ZMod 530701) ≠ 0 := by decide
theorem hpExp530701 : ¬ 530701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 530701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp530731 : Nat.Prime 530731 := by norm_num
theorem hc1530731 : (K28Cubic.c1 : ZMod 530731) ≠ 0 := by decide
theorem hpExp530731 : ¬ 530731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 530731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp530741 : Nat.Prime 530741 := by norm_num
theorem hc1530741 : (K28Cubic.c1 : ZMod 530741) ≠ 0 := by decide
theorem hpExp530741 : ¬ 530741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 530741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp530743 : Nat.Prime 530743 := by norm_num
theorem hc1530743 : (K28Cubic.c1 : ZMod 530743) ≠ 0 := by decide
theorem hpExp530743 : ¬ 530743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 530743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp530753 : Nat.Prime 530753 := by norm_num
theorem hc1530753 : (K28Cubic.c1 : ZMod 530753) ≠ 0 := by decide
theorem hpExp530753 : ¬ 530753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 530753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp530797 : Nat.Prime 530797 := by norm_num
theorem hc1530797 : (K28Cubic.c1 : ZMod 530797) ≠ 0 := by decide
theorem hpExp530797 : ¬ 530797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 530797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp530807 : Nat.Prime 530807 := by norm_num
theorem hc1530807 : (K28Cubic.c1 : ZMod 530807) ≠ 0 := by decide
theorem hpExp530807 : ¬ 530807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 530807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp530833 : Nat.Prime 530833 := by norm_num
theorem hc1530833 : (K28Cubic.c1 : ZMod 530833) ≠ 0 := by decide
theorem hpExp530833 : ¬ 530833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 530833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp530837 : Nat.Prime 530837 := by norm_num
theorem hc1530837 : (K28Cubic.c1 : ZMod 530837) ≠ 0 := by decide
theorem hpExp530837 : ¬ 530837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 530837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp530861 : Nat.Prime 530861 := by norm_num
theorem hc1530861 : (K28Cubic.c1 : ZMod 530861) ≠ 0 := by decide
theorem hpExp530861 : ¬ 530861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 530861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp530911 : Nat.Prime 530911 := by norm_num
theorem hc1530911 : (K28Cubic.c1 : ZMod 530911) ≠ 0 := by decide
theorem hpExp530911 : ¬ 530911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 530911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp530983 : Nat.Prime 530983 := by norm_num
theorem hc1530983 : (K28Cubic.c1 : ZMod 530983) ≠ 0 := by decide
theorem hpExp530983 : ¬ 530983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 530983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp531071 : Nat.Prime 531071 := by norm_num
theorem hc1531071 : (K28Cubic.c1 : ZMod 531071) ≠ 0 := by decide
theorem hpExp531071 : ¬ 531071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 531071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp531079 : Nat.Prime 531079 := by norm_num
theorem hc1531079 : (K28Cubic.c1 : ZMod 531079) ≠ 0 := by decide
theorem hpExp531079 : ¬ 531079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 531079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp531101 : Nat.Prime 531101 := by norm_num
theorem hc1531101 : (K28Cubic.c1 : ZMod 531101) ≠ 0 := by decide
theorem hpExp531101 : ¬ 531101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 531101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp531103 : Nat.Prime 531103 := by norm_num
theorem hc1531103 : (K28Cubic.c1 : ZMod 531103) ≠ 0 := by decide
theorem hpExp531103 : ¬ 531103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 531103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp531121 : Nat.Prime 531121 := by norm_num
theorem hc1531121 : (K28Cubic.c1 : ZMod 531121) ≠ 0 := by decide
theorem hpExp531121 : ¬ 531121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 531121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp531133 : Nat.Prime 531133 := by norm_num
theorem hc1531133 : (K28Cubic.c1 : ZMod 531133) ≠ 0 := by decide
theorem hpExp531133 : ¬ 531133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 531133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp531143 : Nat.Prime 531143 := by norm_num
theorem hc1531143 : (K28Cubic.c1 : ZMod 531143) ≠ 0 := by decide
theorem hpExp531143 : ¬ 531143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 531143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp531163 : Nat.Prime 531163 := by norm_num
theorem hc1531163 : (K28Cubic.c1 : ZMod 531163) ≠ 0 := by decide
theorem hpExp531163 : ¬ 531163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 531163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp531169 : Nat.Prime 531169 := by norm_num
theorem hc1531169 : (K28Cubic.c1 : ZMod 531169) ≠ 0 := by decide
theorem hpExp531169 : ¬ 531169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 531169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp531173 : Nat.Prime 531173 := by norm_num
theorem hc1531173 : (K28Cubic.c1 : ZMod 531173) ≠ 0 := by decide
theorem hpExp531173 : ¬ 531173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 531173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block43520

/-- Raw-root certificates 43520 through 43775; original columns are stored explicitly. -/
def cert43520 : Fin 256 → RootCert := ![
  { original := ⟨43537, by norm_num⟩, p := 527929, hp := Block43520.hp527929, r := 169133, t := 474308, hrt := by decide, hc1 := Block43520.hc1527929, hpExp := Block43520.hpExp527929, ht := by decide },
  { original := ⟨43538, by norm_num⟩, p := 527929, hp := Block43520.hp527929, r := 456706, t := 460654, hrt := by decide, hc1 := Block43520.hc1527929, hpExp := Block43520.hpExp527929, ht := by decide },
  { original := ⟨43539, by norm_num⟩, p := 527929, hp := Block43520.hp527929, r := 485653, t := 120896, hrt := by decide, hc1 := Block43520.hc1527929, hpExp := Block43520.hpExp527929, ht := by decide },
  { original := ⟨43540, by norm_num⟩, p := 527941, hp := Block43520.hp527941, r := 330981, t := 88890, hrt := by decide, hc1 := Block43520.hc1527941, hpExp := Block43520.hpExp527941, ht := by decide },
  { original := ⟨43541, by norm_num⟩, p := 527981, hp := Block43520.hp527981, r := 26865, t := 214563, hrt := by decide, hc1 := Block43520.hc1527981, hpExp := Block43520.hpExp527981, ht := by decide },
  { original := ⟨43542, by norm_num⟩, p := 527981, hp := Block43520.hp527981, r := 148264, t := 475780, hrt := by decide, hc1 := Block43520.hc1527981, hpExp := Block43520.hpExp527981, ht := by decide },
  { original := ⟨43543, by norm_num⟩, p := 527981, hp := Block43520.hp527981, r := 257608, t := 365619, hrt := by decide, hc1 := Block43520.hc1527981, hpExp := Block43520.hpExp527981, ht := by decide },
  { original := ⟨43544, by norm_num⟩, p := 527983, hp := Block43520.hp527983, r := 210343, t := 267995, hrt := by decide, hc1 := Block43520.hc1527983, hpExp := Block43520.hpExp527983, ht := by decide },
  { original := ⟨43545, by norm_num⟩, p := 527983, hp := Block43520.hp527983, r := 262320, t := 135080, hrt := by decide, hc1 := Block43520.hc1527983, hpExp := Block43520.hpExp527983, ht := by decide },
  { original := ⟨43546, by norm_num⟩, p := 527983, hp := Block43520.hp527983, r := 450066, t := 124908, hrt := by decide, hc1 := Block43520.hc1527983, hpExp := Block43520.hpExp527983, ht := by decide },
  { original := ⟨43547, by norm_num⟩, p := 527987, hp := Block43520.hp527987, r := 419371, t := 122444, hrt := by decide, hc1 := Block43520.hc1527987, hpExp := Block43520.hpExp527987, ht := by decide },
  { original := ⟨43548, by norm_num⟩, p := 527993, hp := Block43520.hp527993, r := 26889, t := 439711, hrt := by decide, hc1 := Block43520.hc1527993, hpExp := Block43520.hpExp527993, ht := by decide },
  { original := ⟨43549, by norm_num⟩, p := 528013, hp := Block43520.hp528013, r := 161871, t := 271252, hrt := by decide, hc1 := Block43520.hc1528013, hpExp := Block43520.hpExp528013, ht := by decide },
  { original := ⟨43550, by norm_num⟩, p := 528013, hp := Block43520.hp528013, r := 244631, t := 279858, hrt := by decide, hc1 := Block43520.hc1528013, hpExp := Block43520.hpExp528013, ht := by decide },
  { original := ⟨43551, by norm_num⟩, p := 528013, hp := Block43520.hp528013, r := 408156, t := 504916, hrt := by decide, hc1 := Block43520.hc1528013, hpExp := Block43520.hpExp528013, ht := by decide },
  { original := ⟨43552, by norm_num⟩, p := 528041, hp := Block43520.hp528041, r := 265965, t := 54994, hrt := by decide, hc1 := Block43520.hc1528041, hpExp := Block43520.hpExp528041, ht := by decide },
  { original := ⟨43553, by norm_num⟩, p := 528043, hp := Block43520.hp528043, r := 18057, t := 60626, hrt := by decide, hc1 := Block43520.hc1528043, hpExp := Block43520.hpExp528043, ht := by decide },
  { original := ⟨43554, by norm_num⟩, p := 528043, hp := Block43520.hp528043, r := 35578, t := 38012, hrt := by decide, hc1 := Block43520.hc1528043, hpExp := Block43520.hpExp528043, ht := by decide },
  { original := ⟨43555, by norm_num⟩, p := 528043, hp := Block43520.hp528043, r := 362813, t := 429405, hrt := by decide, hc1 := Block43520.hc1528043, hpExp := Block43520.hpExp528043, ht := by decide },
  { original := ⟨43556, by norm_num⟩, p := 528097, hp := Block43520.hp528097, r := 493937, t := 118984, hrt := by decide, hc1 := Block43520.hc1528097, hpExp := Block43520.hpExp528097, ht := by decide },
  { original := ⟨43557, by norm_num⟩, p := 528127, hp := Block43520.hp528127, r := 82922, t := 352276, hrt := by decide, hc1 := Block43520.hc1528127, hpExp := Block43520.hpExp528127, ht := by decide },
  { original := ⟨43558, by norm_num⟩, p := 528131, hp := Block43520.hp528131, r := 198964, t := 389683, hrt := by decide, hc1 := Block43520.hc1528131, hpExp := Block43520.hpExp528131, ht := by decide },
  { original := ⟨43559, by norm_num⟩, p := 528131, hp := Block43520.hp528131, r := 472510, t := 224176, hrt := by decide, hc1 := Block43520.hc1528131, hpExp := Block43520.hpExp528131, ht := by decide },
  { original := ⟨43560, by norm_num⟩, p := 528131, hp := Block43520.hp528131, r := 515895, t := 442403, hrt := by decide, hc1 := Block43520.hc1528131, hpExp := Block43520.hpExp528131, ht := by decide },
  { original := ⟨43561, by norm_num⟩, p := 528137, hp := Block43520.hp528137, r := 172207, t := 524300, hrt := by decide, hc1 := Block43520.hc1528137, hpExp := Block43520.hpExp528137, ht := by decide },
  { original := ⟨43562, by norm_num⟩, p := 528137, hp := Block43520.hp528137, r := 194384, t := 354984, hrt := by decide, hc1 := Block43520.hc1528137, hpExp := Block43520.hpExp528137, ht := by decide },
  { original := ⟨43563, by norm_num⟩, p := 528137, hp := Block43520.hp528137, r := 491860, t := 176990, hrt := by decide, hc1 := Block43520.hc1528137, hpExp := Block43520.hpExp528137, ht := by decide },
  { original := ⟨43564, by norm_num⟩, p := 528163, hp := Block43520.hp528163, r := 15933, t := 312526, hrt := by decide, hc1 := Block43520.hc1528163, hpExp := Block43520.hpExp528163, ht := by decide },
  { original := ⟨43565, by norm_num⟩, p := 528167, hp := Block43520.hp528167, r := 11375, t := 29964, hrt := by decide, hc1 := Block43520.hc1528167, hpExp := Block43520.hpExp528167, ht := by decide },
  { original := ⟨43566, by norm_num⟩, p := 528191, hp := Block43520.hp528191, r := 79389, t := 117092, hrt := by decide, hc1 := Block43520.hc1528191, hpExp := Block43520.hpExp528191, ht := by decide },
  { original := ⟨43567, by norm_num⟩, p := 528197, hp := Block43520.hp528197, r := 150920, t := 516750, hrt := by decide, hc1 := Block43520.hc1528197, hpExp := Block43520.hpExp528197, ht := by decide },
  { original := ⟨43568, by norm_num⟩, p := 528197, hp := Block43520.hp528197, r := 281548, t := 494088, hrt := by decide, hc1 := Block43520.hc1528197, hpExp := Block43520.hpExp528197, ht := by decide },
  { original := ⟨43569, by norm_num⟩, p := 528197, hp := Block43520.hp528197, r := 431232, t := 45556, hrt := by decide, hc1 := Block43520.hc1528197, hpExp := Block43520.hpExp528197, ht := by decide },
  { original := ⟨43570, by norm_num⟩, p := 528217, hp := Block43520.hp528217, r := 118052, t := 383102, hrt := by decide, hc1 := Block43520.hc1528217, hpExp := Block43520.hpExp528217, ht := by decide },
  { original := ⟨43571, by norm_num⟩, p := 528223, hp := Block43520.hp528223, r := 37631, t := 194079, hrt := by decide, hc1 := Block43520.hc1528223, hpExp := Block43520.hpExp528223, ht := by decide },
  { original := ⟨43572, by norm_num⟩, p := 528247, hp := Block43520.hp528247, r := 413362, t := 92570, hrt := by decide, hc1 := Block43520.hc1528247, hpExp := Block43520.hpExp528247, ht := by decide },
  { original := ⟨43573, by norm_num⟩, p := 528263, hp := Block43520.hp528263, r := 271055, t := 209953, hrt := by decide, hc1 := Block43520.hc1528263, hpExp := Block43520.hpExp528263, ht := by decide },
  { original := ⟨43574, by norm_num⟩, p := 528299, hp := Block43520.hp528299, r := 129162, t := 463073, hrt := by decide, hc1 := Block43520.hc1528299, hpExp := Block43520.hpExp528299, ht := by decide },
  { original := ⟨43575, by norm_num⟩, p := 528313, hp := Block43520.hp528313, r := 322462, t := 494952, hrt := by decide, hc1 := Block43520.hc1528313, hpExp := Block43520.hpExp528313, ht := by decide },
  { original := ⟨43576, by norm_num⟩, p := 528317, hp := Block43520.hp528317, r := 341816, t := 81894, hrt := by decide, hc1 := Block43520.hc1528317, hpExp := Block43520.hpExp528317, ht := by decide },
  { original := ⟨43577, by norm_num⟩, p := 528329, hp := Block43520.hp528329, r := 262390, t := 521675, hrt := by decide, hc1 := Block43520.hc1528329, hpExp := Block43520.hpExp528329, ht := by decide },
  { original := ⟨43578, by norm_num⟩, p := 528329, hp := Block43520.hp528329, r := 314305, t := 237578, hrt := by decide, hc1 := Block43520.hc1528329, hpExp := Block43520.hpExp528329, ht := by decide },
  { original := ⟨43579, by norm_num⟩, p := 528329, hp := Block43520.hp528329, r := 324874, t := 297405, hrt := by decide, hc1 := Block43520.hc1528329, hpExp := Block43520.hpExp528329, ht := by decide },
  { original := ⟨43580, by norm_num⟩, p := 528373, hp := Block43520.hp528373, r := 507737, t := 373485, hrt := by decide, hc1 := Block43520.hc1528373, hpExp := Block43520.hpExp528373, ht := by decide },
  { original := ⟨43581, by norm_num⟩, p := 528391, hp := Block43520.hp528391, r := 144156, t := 503247, hrt := by decide, hc1 := Block43520.hc1528391, hpExp := Block43520.hpExp528391, ht := by decide },
  { original := ⟨43582, by norm_num⟩, p := 528401, hp := Block43520.hp528401, r := 11094, t := 61874, hrt := by decide, hc1 := Block43520.hc1528401, hpExp := Block43520.hpExp528401, ht := by decide },
  { original := ⟨43583, by norm_num⟩, p := 528401, hp := Block43520.hp528401, r := 73192, t := 393482, hrt := by decide, hc1 := Block43520.hc1528401, hpExp := Block43520.hpExp528401, ht := by decide },
  { original := ⟨43584, by norm_num⟩, p := 528401, hp := Block43520.hp528401, r := 85621, t := 73045, hrt := by decide, hc1 := Block43520.hc1528401, hpExp := Block43520.hpExp528401, ht := by decide },
  { original := ⟨43585, by norm_num⟩, p := 528419, hp := Block43520.hp528419, r := 143015, t := 235050, hrt := by decide, hc1 := Block43520.hc1528419, hpExp := Block43520.hpExp528419, ht := by decide },
  { original := ⟨43586, by norm_num⟩, p := 528419, hp := Block43520.hp528419, r := 269854, t := 352718, hrt := by decide, hc1 := Block43520.hc1528419, hpExp := Block43520.hpExp528419, ht := by decide },
  { original := ⟨43587, by norm_num⟩, p := 528419, hp := Block43520.hp528419, r := 491251, t := 469070, hrt := by decide, hc1 := Block43520.hc1528419, hpExp := Block43520.hpExp528419, ht := by decide },
  { original := ⟨43588, by norm_num⟩, p := 528433, hp := Block43520.hp528433, r := 34879, t := 389790, hrt := by decide, hc1 := Block43520.hc1528433, hpExp := Block43520.hpExp528433, ht := by decide },
  { original := ⟨43589, by norm_num⟩, p := 528487, hp := Block43520.hp528487, r := 38605, t := 80070, hrt := by decide, hc1 := Block43520.hc1528487, hpExp := Block43520.hpExp528487, ht := by decide },
  { original := ⟨43590, by norm_num⟩, p := 528487, hp := Block43520.hp528487, r := 111157, t := 489808, hrt := by decide, hc1 := Block43520.hc1528487, hpExp := Block43520.hpExp528487, ht := by decide },
  { original := ⟨43591, by norm_num⟩, p := 528487, hp := Block43520.hp528487, r := 171600, t := 487096, hrt := by decide, hc1 := Block43520.hc1528487, hpExp := Block43520.hpExp528487, ht := by decide },
  { original := ⟨43592, by norm_num⟩, p := 528511, hp := Block43520.hp528511, r := 7940, t := 280871, hrt := by decide, hc1 := Block43520.hc1528511, hpExp := Block43520.hpExp528511, ht := by decide },
  { original := ⟨43593, by norm_num⟩, p := 528511, hp := Block43520.hp528511, r := 7996, t := 422391, hrt := by decide, hc1 := Block43520.hc1528511, hpExp := Block43520.hpExp528511, ht := by decide },
  { original := ⟨43594, by norm_num⟩, p := 528511, hp := Block43520.hp528511, r := 483808, t := 353760, hrt := by decide, hc1 := Block43520.hc1528511, hpExp := Block43520.hpExp528511, ht := by decide },
  { original := ⟨43595, by norm_num⟩, p := 528527, hp := Block43520.hp528527, r := 264367, t := 189368, hrt := by decide, hc1 := Block43520.hc1528527, hpExp := Block43520.hpExp528527, ht := by decide },
  { original := ⟨43596, by norm_num⟩, p := 528559, hp := Block43520.hp528559, r := 203761, t := 107404, hrt := by decide, hc1 := Block43520.hc1528559, hpExp := Block43520.hpExp528559, ht := by decide },
  { original := ⟨43597, by norm_num⟩, p := 528611, hp := Block43520.hp528611, r := 251264, t := 186202, hrt := by decide, hc1 := Block43520.hc1528611, hpExp := Block43520.hpExp528611, ht := by decide },
  { original := ⟨43598, by norm_num⟩, p := 528623, hp := Block43520.hp528623, r := 170682, t := 316447, hrt := by decide, hc1 := Block43520.hc1528623, hpExp := Block43520.hpExp528623, ht := by decide },
  { original := ⟨43599, by norm_num⟩, p := 528629, hp := Block43520.hp528629, r := 513808, t := 17864, hrt := by decide, hc1 := Block43520.hc1528629, hpExp := Block43520.hpExp528629, ht := by decide },
  { original := ⟨43600, by norm_num⟩, p := 528631, hp := Block43520.hp528631, r := 17860, t := 262070, hrt := by decide, hc1 := Block43520.hc1528631, hpExp := Block43520.hpExp528631, ht := by decide },
  { original := ⟨43601, by norm_num⟩, p := 528659, hp := Block43520.hp528659, r := 150070, t := 71390, hrt := by decide, hc1 := Block43520.hc1528659, hpExp := Block43520.hpExp528659, ht := by decide },
  { original := ⟨43602, by norm_num⟩, p := 528667, hp := Block43520.hp528667, r := 198937, t := 361726, hrt := by decide, hc1 := Block43520.hc1528667, hpExp := Block43520.hpExp528667, ht := by decide },
  { original := ⟨43603, by norm_num⟩, p := 528679, hp := Block43520.hp528679, r := 424713, t := 330663, hrt := by decide, hc1 := Block43520.hc1528679, hpExp := Block43520.hpExp528679, ht := by decide },
  { original := ⟨43604, by norm_num⟩, p := 528691, hp := Block43520.hp528691, r := 37244, t := 333789, hrt := by decide, hc1 := Block43520.hc1528691, hpExp := Block43520.hpExp528691, ht := by decide },
  { original := ⟨43605, by norm_num⟩, p := 528707, hp := Block43520.hp528707, r := 259793, t := 371422, hrt := by decide, hc1 := Block43520.hc1528707, hpExp := Block43520.hpExp528707, ht := by decide },
  { original := ⟨43606, by norm_num⟩, p := 528709, hp := Block43520.hp528709, r := 423992, t := 65034, hrt := by decide, hc1 := Block43520.hc1528709, hpExp := Block43520.hpExp528709, ht := by decide },
  { original := ⟨43607, by norm_num⟩, p := 528719, hp := Block43520.hp528719, r := 301855, t := 226253, hrt := by decide, hc1 := Block43520.hc1528719, hpExp := Block43520.hpExp528719, ht := by decide },
  { original := ⟨43608, by norm_num⟩, p := 528763, hp := Block43520.hp528763, r := 495269, t := 134309, hrt := by decide, hc1 := Block43520.hc1528763, hpExp := Block43520.hpExp528763, ht := by decide },
  { original := ⟨43609, by norm_num⟩, p := 528779, hp := Block43520.hp528779, r := 467557, t := 275518, hrt := by decide, hc1 := Block43520.hc1528779, hpExp := Block43520.hpExp528779, ht := by decide },
  { original := ⟨43610, by norm_num⟩, p := 528791, hp := Block43520.hp528791, r := 447542, t := 128341, hrt := by decide, hc1 := Block43520.hc1528791, hpExp := Block43520.hpExp528791, ht := by decide },
  { original := ⟨43611, by norm_num⟩, p := 528799, hp := Block43520.hp528799, r := 195657, t := 122982, hrt := by decide, hc1 := Block43520.hc1528799, hpExp := Block43520.hpExp528799, ht := by decide },
  { original := ⟨43612, by norm_num⟩, p := 528799, hp := Block43520.hp528799, r := 240888, t := 28424, hrt := by decide, hc1 := Block43520.hc1528799, hpExp := Block43520.hpExp528799, ht := by decide },
  { original := ⟨43613, by norm_num⟩, p := 528799, hp := Block43520.hp528799, r := 290860, t := 377393, hrt := by decide, hc1 := Block43520.hc1528799, hpExp := Block43520.hpExp528799, ht := by decide },
  { original := ⟨43614, by norm_num⟩, p := 528821, hp := Block43520.hp528821, r := 130387, t := 306733, hrt := by decide, hc1 := Block43520.hc1528821, hpExp := Block43520.hpExp528821, ht := by decide },
  { original := ⟨43615, by norm_num⟩, p := 528823, hp := Block43520.hp528823, r := 476930, t := 316247, hrt := by decide, hc1 := Block43520.hc1528823, hpExp := Block43520.hpExp528823, ht := by decide },
  { original := ⟨43616, by norm_num⟩, p := 528823, hp := Block43520.hp528823, r := 484974, t := 118634, hrt := by decide, hc1 := Block43520.hc1528823, hpExp := Block43520.hpExp528823, ht := by decide },
  { original := ⟨43617, by norm_num⟩, p := 528823, hp := Block43520.hp528823, r := 495736, t := 93942, hrt := by decide, hc1 := Block43520.hc1528823, hpExp := Block43520.hpExp528823, ht := by decide },
  { original := ⟨43618, by norm_num⟩, p := 528863, hp := Block43520.hp528863, r := 478220, t := 318056, hrt := by decide, hc1 := Block43520.hc1528863, hpExp := Block43520.hpExp528863, ht := by decide },
  { original := ⟨43619, by norm_num⟩, p := 528877, hp := Block43520.hp528877, r := 90090, t := 83602, hrt := by decide, hc1 := Block43520.hc1528877, hpExp := Block43520.hpExp528877, ht := by decide },
  { original := ⟨43620, by norm_num⟩, p := 528881, hp := Block43520.hp528881, r := 374254, t := 123824, hrt := by decide, hc1 := Block43520.hc1528881, hpExp := Block43520.hpExp528881, ht := by decide },
  { original := ⟨43621, by norm_num⟩, p := 528911, hp := Block43520.hp528911, r := 399997, t := 60294, hrt := by decide, hc1 := Block43520.hc1528911, hpExp := Block43520.hpExp528911, ht := by decide },
  { original := ⟨43622, by norm_num⟩, p := 528947, hp := Block43520.hp528947, r := 153740, t := 459522, hrt := by decide, hc1 := Block43520.hc1528947, hpExp := Block43520.hpExp528947, ht := by decide },
  { original := ⟨43623, by norm_num⟩, p := 528967, hp := Block43520.hp528967, r := 161497, t := 93564, hrt := by decide, hc1 := Block43520.hc1528967, hpExp := Block43520.hpExp528967, ht := by decide },
  { original := ⟨43624, by norm_num⟩, p := 528973, hp := Block43520.hp528973, r := 456764, t := 43929, hrt := by decide, hc1 := Block43520.hc1528973, hpExp := Block43520.hpExp528973, ht := by decide },
  { original := ⟨43625, by norm_num⟩, p := 529003, hp := Block43520.hp529003, r := 67588, t := 518021, hrt := by decide, hc1 := Block43520.hc1529003, hpExp := Block43520.hpExp529003, ht := by decide },
  { original := ⟨43626, by norm_num⟩, p := 529003, hp := Block43520.hp529003, r := 154559, t := 283574, hrt := by decide, hc1 := Block43520.hc1529003, hpExp := Block43520.hpExp529003, ht := by decide },
  { original := ⟨43627, by norm_num⟩, p := 529003, hp := Block43520.hp529003, r := 472657, t := 256411, hrt := by decide, hc1 := Block43520.hc1529003, hpExp := Block43520.hpExp529003, ht := by decide },
  { original := ⟨43628, by norm_num⟩, p := 529007, hp := Block43520.hp529007, r := 95358, t := 23289, hrt := by decide, hc1 := Block43520.hc1529007, hpExp := Block43520.hpExp529007, ht := by decide },
  { original := ⟨43629, by norm_num⟩, p := 529007, hp := Block43520.hp529007, r := 124914, t := 393782, hrt := by decide, hc1 := Block43520.hc1529007, hpExp := Block43520.hpExp529007, ht := by decide },
  { original := ⟨43630, by norm_num⟩, p := 529007, hp := Block43520.hp529007, r := 515727, t := 111936, hrt := by decide, hc1 := Block43520.hc1529007, hpExp := Block43520.hpExp529007, ht := by decide },
  { original := ⟨43631, by norm_num⟩, p := 529033, hp := Block43520.hp529033, r := 161832, t := 391916, hrt := by decide, hc1 := Block43520.hc1529033, hpExp := Block43520.hpExp529033, ht := by decide },
  { original := ⟨43632, by norm_num⟩, p := 529049, hp := Block43520.hp529049, r := 282803, t := 36746, hrt := by decide, hc1 := Block43520.hc1529049, hpExp := Block43520.hpExp529049, ht := by decide },
  { original := ⟨43633, by norm_num⟩, p := 529049, hp := Block43520.hp529049, r := 332149, t := 316826, hrt := by decide, hc1 := Block43520.hc1529049, hpExp := Block43520.hpExp529049, ht := by decide },
  { original := ⟨43634, by norm_num⟩, p := 529049, hp := Block43520.hp529049, r := 507369, t := 175477, hrt := by decide, hc1 := Block43520.hc1529049, hpExp := Block43520.hpExp529049, ht := by decide },
  { original := ⟨43635, by norm_num⟩, p := 529051, hp := Block43520.hp529051, r := 362155, t := 161603, hrt := by decide, hc1 := Block43520.hc1529051, hpExp := Block43520.hpExp529051, ht := by decide },
  { original := ⟨43636, by norm_num⟩, p := 529051, hp := Block43520.hp529051, r := 417674, t := 275009, hrt := by decide, hc1 := Block43520.hc1529051, hpExp := Block43520.hpExp529051, ht := by decide },
  { original := ⟨43637, by norm_num⟩, p := 529051, hp := Block43520.hp529051, r := 464087, t := 92439, hrt := by decide, hc1 := Block43520.hc1529051, hpExp := Block43520.hpExp529051, ht := by decide },
  { original := ⟨43638, by norm_num⟩, p := 529097, hp := Block43520.hp529097, r := 228113, t := 455286, hrt := by decide, hc1 := Block43520.hc1529097, hpExp := Block43520.hpExp529097, ht := by decide },
  { original := ⟨43639, by norm_num⟩, p := 529103, hp := Block43520.hp529103, r := 365953, t := 294572, hrt := by decide, hc1 := Block43520.hc1529103, hpExp := Block43520.hpExp529103, ht := by decide },
  { original := ⟨43640, by norm_num⟩, p := 529117, hp := Block43520.hp529117, r := 148989, t := 230447, hrt := by decide, hc1 := Block43520.hc1529117, hpExp := Block43520.hpExp529117, ht := by decide },
  { original := ⟨43641, by norm_num⟩, p := 529129, hp := Block43520.hp529129, r := 185641, t := 177190, hrt := by decide, hc1 := Block43520.hc1529129, hpExp := Block43520.hpExp529129, ht := by decide },
  { original := ⟨43642, by norm_num⟩, p := 529153, hp := Block43520.hp529153, r := 294713, t := 348829, hrt := by decide, hc1 := Block43520.hc1529153, hpExp := Block43520.hpExp529153, ht := by decide },
  { original := ⟨43643, by norm_num⟩, p := 529157, hp := Block43520.hp529157, r := 386606, t := 265234, hrt := by decide, hc1 := Block43520.hc1529157, hpExp := Block43520.hpExp529157, ht := by decide },
  { original := ⟨43644, by norm_num⟩, p := 529181, hp := Block43520.hp529181, r := 285864, t := 300536, hrt := by decide, hc1 := Block43520.hc1529181, hpExp := Block43520.hpExp529181, ht := by decide },
  { original := ⟨43645, by norm_num⟩, p := 529181, hp := Block43520.hp529181, r := 353380, t := 49505, hrt := by decide, hc1 := Block43520.hc1529181, hpExp := Block43520.hpExp529181, ht := by decide },
  { original := ⟨43646, by norm_num⟩, p := 529181, hp := Block43520.hp529181, r := 527325, t := 179140, hrt := by decide, hc1 := Block43520.hc1529181, hpExp := Block43520.hpExp529181, ht := by decide },
  { original := ⟨43647, by norm_num⟩, p := 529183, hp := Block43520.hp529183, r := 117050, t := 189657, hrt := by decide, hc1 := Block43520.hc1529183, hpExp := Block43520.hpExp529183, ht := by decide },
  { original := ⟨43648, by norm_num⟩, p := 529213, hp := Block43520.hp529213, r := 384860, t := 361430, hrt := by decide, hc1 := Block43520.hc1529213, hpExp := Block43520.hpExp529213, ht := by decide },
  { original := ⟨43649, by norm_num⟩, p := 529229, hp := Block43520.hp529229, r := 17419, t := 223610, hrt := by decide, hc1 := Block43520.hc1529229, hpExp := Block43520.hpExp529229, ht := by decide },
  { original := ⟨43650, by norm_num⟩, p := 529237, hp := Block43520.hp529237, r := 189611, t := 433769, hrt := by decide, hc1 := Block43520.hc1529237, hpExp := Block43520.hpExp529237, ht := by decide },
  { original := ⟨43651, by norm_num⟩, p := 529259, hp := Block43520.hp529259, r := 352835, t := 79672, hrt := by decide, hc1 := Block43520.hc1529259, hpExp := Block43520.hpExp529259, ht := by decide },
  { original := ⟨43652, by norm_num⟩, p := 529273, hp := Block43520.hp529273, r := 149557, t := 491186, hrt := by decide, hc1 := Block43520.hc1529273, hpExp := Block43520.hpExp529273, ht := by decide },
  { original := ⟨43653, by norm_num⟩, p := 529301, hp := Block43520.hp529301, r := 441127, t := 56820, hrt := by decide, hc1 := Block43520.hc1529301, hpExp := Block43520.hpExp529301, ht := by decide },
  { original := ⟨43654, by norm_num⟩, p := 529327, hp := Block43520.hp529327, r := 391176, t := 210378, hrt := by decide, hc1 := Block43520.hc1529327, hpExp := Block43520.hpExp529327, ht := by decide },
  { original := ⟨43655, by norm_num⟩, p := 529343, hp := Block43520.hp529343, r := 76464, t := 315289, hrt := by decide, hc1 := Block43520.hc1529343, hpExp := Block43520.hpExp529343, ht := by decide },
  { original := ⟨43656, by norm_num⟩, p := 529357, hp := Block43520.hp529357, r := 181368, t := 423183, hrt := by decide, hc1 := Block43520.hc1529357, hpExp := Block43520.hpExp529357, ht := by decide },
  { original := ⟨43657, by norm_num⟩, p := 529381, hp := Block43520.hp529381, r := 44717, t := 97030, hrt := by decide, hc1 := Block43520.hc1529381, hpExp := Block43520.hpExp529381, ht := by decide },
  { original := ⟨43658, by norm_num⟩, p := 529393, hp := Block43520.hp529393, r := 138443, t := 238955, hrt := by decide, hc1 := Block43520.hc1529393, hpExp := Block43520.hpExp529393, ht := by decide },
  { original := ⟨43659, by norm_num⟩, p := 529421, hp := Block43520.hp529421, r := 286489, t := 446546, hrt := by decide, hc1 := Block43520.hc1529421, hpExp := Block43520.hpExp529421, ht := by decide },
  { original := ⟨43660, by norm_num⟩, p := 529489, hp := Block43520.hp529489, r := 221875, t := 518162, hrt := by decide, hc1 := Block43520.hc1529489, hpExp := Block43520.hpExp529489, ht := by decide },
  { original := ⟨43661, by norm_num⟩, p := 529489, hp := Block43520.hp529489, r := 304212, t := 400438, hrt := by decide, hc1 := Block43520.hc1529489, hpExp := Block43520.hpExp529489, ht := by decide },
  { original := ⟨43662, by norm_num⟩, p := 529489, hp := Block43520.hp529489, r := 505404, t := 140378, hrt := by decide, hc1 := Block43520.hc1529489, hpExp := Block43520.hpExp529489, ht := by decide },
  { original := ⟨43663, by norm_num⟩, p := 529513, hp := Block43520.hp529513, r := 403827, t := 442694, hrt := by decide, hc1 := Block43520.hc1529513, hpExp := Block43520.hpExp529513, ht := by decide },
  { original := ⟨43664, by norm_num⟩, p := 529517, hp := Block43520.hp529517, r := 103211, t := 254430, hrt := by decide, hc1 := Block43520.hc1529517, hpExp := Block43520.hpExp529517, ht := by decide },
  { original := ⟨43665, by norm_num⟩, p := 529517, hp := Block43520.hp529517, r := 165918, t := 191095, hrt := by decide, hc1 := Block43520.hc1529517, hpExp := Block43520.hpExp529517, ht := by decide },
  { original := ⟨43666, by norm_num⟩, p := 529517, hp := Block43520.hp529517, r := 464896, t := 83992, hrt := by decide, hc1 := Block43520.hc1529517, hpExp := Block43520.hpExp529517, ht := by decide },
  { original := ⟨43667, by norm_num⟩, p := 529547, hp := Block43520.hp529547, r := 156832, t := 339069, hrt := by decide, hc1 := Block43520.hc1529547, hpExp := Block43520.hpExp529547, ht := by decide },
  { original := ⟨43668, by norm_num⟩, p := 529603, hp := Block43520.hp529603, r := 354815, t := 286589, hrt := by decide, hc1 := Block43520.hc1529603, hpExp := Block43520.hpExp529603, ht := by decide },
  { original := ⟨43669, by norm_num⟩, p := 529649, hp := Block43520.hp529649, r := 10152, t := 183395, hrt := by decide, hc1 := Block43520.hc1529649, hpExp := Block43520.hpExp529649, ht := by decide },
  { original := ⟨43670, by norm_num⟩, p := 529649, hp := Block43520.hp529649, r := 70542, t := 439279, hrt := by decide, hc1 := Block43520.hc1529649, hpExp := Block43520.hpExp529649, ht := by decide },
  { original := ⟨43671, by norm_num⟩, p := 529649, hp := Block43520.hp529649, r := 306366, t := 436624, hrt := by decide, hc1 := Block43520.hc1529649, hpExp := Block43520.hpExp529649, ht := by decide },
  { original := ⟨43672, by norm_num⟩, p := 529657, hp := Block43520.hp529657, r := 68284, t := 113870, hrt := by decide, hc1 := Block43520.hc1529657, hpExp := Block43520.hpExp529657, ht := by decide },
  { original := ⟨43673, by norm_num⟩, p := 529673, hp := Block43520.hp529673, r := 6655, t := 284353, hrt := by decide, hc1 := Block43520.hc1529673, hpExp := Block43520.hpExp529673, ht := by decide },
  { original := ⟨43674, by norm_num⟩, p := 529673, hp := Block43520.hp529673, r := 336803, t := 362723, hrt := by decide, hc1 := Block43520.hc1529673, hpExp := Block43520.hpExp529673, ht := by decide },
  { original := ⟨43675, by norm_num⟩, p := 529673, hp := Block43520.hp529673, r := 359045, t := 412270, hrt := by decide, hc1 := Block43520.hc1529673, hpExp := Block43520.hpExp529673, ht := by decide },
  { original := ⟨43676, by norm_num⟩, p := 529681, hp := Block43520.hp529681, r := 433981, t := 300663, hrt := by decide, hc1 := Block43520.hc1529681, hpExp := Block43520.hpExp529681, ht := by decide },
  { original := ⟨43677, by norm_num⟩, p := 529687, hp := Block43520.hp529687, r := 423186, t := 277083, hrt := by decide, hc1 := Block43520.hc1529687, hpExp := Block43520.hpExp529687, ht := by decide },
  { original := ⟨43678, by norm_num⟩, p := 529691, hp := Block43520.hp529691, r := 79934, t := 139849, hrt := by decide, hc1 := Block43520.hc1529691, hpExp := Block43520.hpExp529691, ht := by decide },
  { original := ⟨43679, by norm_num⟩, p := 529691, hp := Block43520.hp529691, r := 131114, t := 338417, hrt := by decide, hc1 := Block43520.hc1529691, hpExp := Block43520.hpExp529691, ht := by decide },
  { original := ⟨43680, by norm_num⟩, p := 529691, hp := Block43520.hp529691, r := 191972, t := 51425, hrt := by decide, hc1 := Block43520.hc1529691, hpExp := Block43520.hpExp529691, ht := by decide },
  { original := ⟨43681, by norm_num⟩, p := 529693, hp := Block43520.hp529693, r := 2301, t := 191610, hrt := by decide, hc1 := Block43520.hc1529693, hpExp := Block43520.hpExp529693, ht := by decide },
  { original := ⟨43682, by norm_num⟩, p := 529741, hp := Block43520.hp529741, r := 349370, t := 207988, hrt := by decide, hc1 := Block43520.hc1529741, hpExp := Block43520.hpExp529741, ht := by decide },
  { original := ⟨43683, by norm_num⟩, p := 529751, hp := Block43520.hp529751, r := 279010, t := 332072, hrt := by decide, hc1 := Block43520.hc1529751, hpExp := Block43520.hpExp529751, ht := by decide },
  { original := ⟨43684, by norm_num⟩, p := 529813, hp := Block43520.hp529813, r := 76129, t := 439017, hrt := by decide, hc1 := Block43520.hc1529813, hpExp := Block43520.hpExp529813, ht := by decide },
  { original := ⟨43685, by norm_num⟩, p := 529829, hp := Block43520.hp529829, r := 190907, t := 491852, hrt := by decide, hc1 := Block43520.hc1529829, hpExp := Block43520.hpExp529829, ht := by decide },
  { original := ⟨43686, by norm_num⟩, p := 529847, hp := Block43520.hp529847, r := 406941, t := 97903, hrt := by decide, hc1 := Block43520.hc1529847, hpExp := Block43520.hpExp529847, ht := by decide },
  { original := ⟨43687, by norm_num⟩, p := 529871, hp := Block43520.hp529871, r := 62507, t := 435159, hrt := by decide, hc1 := Block43520.hc1529871, hpExp := Block43520.hpExp529871, ht := by decide },
  { original := ⟨43688, by norm_num⟩, p := 529933, hp := Block43520.hp529933, r := 150117, t := 208083, hrt := by decide, hc1 := Block43520.hc1529933, hpExp := Block43520.hpExp529933, ht := by decide },
  { original := ⟨43689, by norm_num⟩, p := 529939, hp := Block43520.hp529939, r := 159956, t := 528795, hrt := by decide, hc1 := Block43520.hc1529939, hpExp := Block43520.hpExp529939, ht := by decide },
  { original := ⟨43690, by norm_num⟩, p := 529957, hp := Block43520.hp529957, r := 320939, t := 439844, hrt := by decide, hc1 := Block43520.hc1529957, hpExp := Block43520.hpExp529957, ht := by decide },
  { original := ⟨43691, by norm_num⟩, p := 529961, hp := Block43520.hp529961, r := 248237, t := 202197, hrt := by decide, hc1 := Block43520.hc1529961, hpExp := Block43520.hpExp529961, ht := by decide },
  { original := ⟨43692, by norm_num⟩, p := 529961, hp := Block43520.hp529961, r := 277713, t := 284785, hrt := by decide, hc1 := Block43520.hc1529961, hpExp := Block43520.hpExp529961, ht := by decide },
  { original := ⟨43693, by norm_num⟩, p := 529961, hp := Block43520.hp529961, r := 478710, t := 42979, hrt := by decide, hc1 := Block43520.hc1529961, hpExp := Block43520.hpExp529961, ht := by decide },
  { original := ⟨43694, by norm_num⟩, p := 529973, hp := Block43520.hp529973, r := 91555, t := 476608, hrt := by decide, hc1 := Block43520.hc1529973, hpExp := Block43520.hpExp529973, ht := by decide },
  { original := ⟨43695, by norm_num⟩, p := 529979, hp := Block43520.hp529979, r := 358020, t := 152269, hrt := by decide, hc1 := Block43520.hc1529979, hpExp := Block43520.hpExp529979, ht := by decide },
  { original := ⟨43696, by norm_num⟩, p := 530021, hp := Block43520.hp530021, r := 139055, t := 74911, hrt := by decide, hc1 := Block43520.hc1530021, hpExp := Block43520.hpExp530021, ht := by decide },
  { original := ⟨43697, by norm_num⟩, p := 530021, hp := Block43520.hp530021, r := 502100, t := 97375, hrt := by decide, hc1 := Block43520.hc1530021, hpExp := Block43520.hpExp530021, ht := by decide },
  { original := ⟨43698, by norm_num⟩, p := 530021, hp := Block43520.hp530021, r := 517792, t := 357735, hrt := by decide, hc1 := Block43520.hc1530021, hpExp := Block43520.hpExp530021, ht := by decide },
  { original := ⟨43699, by norm_num⟩, p := 530027, hp := Block43520.hp530027, r := 204355, t := 325481, hrt := by decide, hc1 := Block43520.hc1530027, hpExp := Block43520.hpExp530027, ht := by decide },
  { original := ⟨43700, by norm_num⟩, p := 530041, hp := Block43520.hp530041, r := 389495, t := 47764, hrt := by decide, hc1 := Block43520.hc1530041, hpExp := Block43520.hpExp530041, ht := by decide },
  { original := ⟨43701, by norm_num⟩, p := 530063, hp := Block43520.hp530063, r := 130406, t := 15424, hrt := by decide, hc1 := Block43520.hc1530063, hpExp := Block43520.hpExp530063, ht := by decide },
  { original := ⟨43702, by norm_num⟩, p := 530093, hp := Block43520.hp530093, r := 48020, t := 359478, hrt := by decide, hc1 := Block43520.hc1530093, hpExp := Block43520.hpExp530093, ht := by decide },
  { original := ⟨43703, by norm_num⟩, p := 530129, hp := Block43520.hp530129, r := 87712, t := 247342, hrt := by decide, hc1 := Block43520.hc1530129, hpExp := Block43520.hpExp530129, ht := by decide },
  { original := ⟨43704, by norm_num⟩, p := 530129, hp := Block43520.hp530129, r := 248360, t := 276077, hrt := by decide, hc1 := Block43520.hc1530129, hpExp := Block43520.hpExp530129, ht := by decide },
  { original := ⟨43705, by norm_num⟩, p := 530129, hp := Block43520.hp530129, r := 506113, t := 6710, hrt := by decide, hc1 := Block43520.hc1530129, hpExp := Block43520.hpExp530129, ht := by decide },
  { original := ⟨43706, by norm_num⟩, p := 530137, hp := Block43520.hp530137, r := 254273, t := 387839, hrt := by decide, hc1 := Block43520.hc1530137, hpExp := Block43520.hpExp530137, ht := by decide },
  { original := ⟨43707, by norm_num⟩, p := 530137, hp := Block43520.hp530137, r := 274747, t := 382443, hrt := by decide, hc1 := Block43520.hc1530137, hpExp := Block43520.hpExp530137, ht := by decide },
  { original := ⟨43708, by norm_num⟩, p := 530137, hp := Block43520.hp530137, r := 482290, t := 289992, hrt := by decide, hc1 := Block43520.hc1530137, hpExp := Block43520.hpExp530137, ht := by decide },
  { original := ⟨43709, by norm_num⟩, p := 530143, hp := Block43520.hp530143, r := 214164, t := 21942, hrt := by decide, hc1 := Block43520.hc1530143, hpExp := Block43520.hpExp530143, ht := by decide },
  { original := ⟨43710, by norm_num⟩, p := 530143, hp := Block43520.hp530143, r := 271149, t := 496580, hrt := by decide, hc1 := Block43520.hc1530143, hpExp := Block43520.hpExp530143, ht := by decide },
  { original := ⟨43711, by norm_num⟩, p := 530143, hp := Block43520.hp530143, r := 364734, t := 11621, hrt := by decide, hc1 := Block43520.hc1530143, hpExp := Block43520.hpExp530143, ht := by decide },
  { original := ⟨43712, by norm_num⟩, p := 530183, hp := Block43520.hp530183, r := 309211, t := 178113, hrt := by decide, hc1 := Block43520.hc1530183, hpExp := Block43520.hpExp530183, ht := by decide },
  { original := ⟨43713, by norm_num⟩, p := 530197, hp := Block43520.hp530197, r := 74977, t := 185888, hrt := by decide, hc1 := Block43520.hc1530197, hpExp := Block43520.hpExp530197, ht := by decide },
  { original := ⟨43714, by norm_num⟩, p := 530203, hp := Block43520.hp530203, r := 129787, t := 14939, hrt := by decide, hc1 := Block43520.hc1530203, hpExp := Block43520.hpExp530203, ht := by decide },
  { original := ⟨43715, by norm_num⟩, p := 530209, hp := Block43520.hp530209, r := 490515, t := 14073, hrt := by decide, hc1 := Block43520.hc1530209, hpExp := Block43520.hpExp530209, ht := by decide },
  { original := ⟨43716, by norm_num⟩, p := 530261, hp := Block43520.hp530261, r := 66593, t := 466800, hrt := by decide, hc1 := Block43520.hc1530261, hpExp := Block43520.hpExp530261, ht := by decide },
  { original := ⟨43717, by norm_num⟩, p := 530261, hp := Block43520.hp530261, r := 322916, t := 199345, hrt := by decide, hc1 := Block43520.hc1530261, hpExp := Block43520.hpExp530261, ht := by decide },
  { original := ⟨43718, by norm_num⟩, p := 530261, hp := Block43520.hp530261, r := 476310, t := 394377, hrt := by decide, hc1 := Block43520.hc1530261, hpExp := Block43520.hpExp530261, ht := by decide },
  { original := ⟨43719, by norm_num⟩, p := 530279, hp := Block43520.hp530279, r := 146027, t := 53436, hrt := by decide, hc1 := Block43520.hc1530279, hpExp := Block43520.hpExp530279, ht := by decide },
  { original := ⟨43720, by norm_num⟩, p := 530297, hp := Block43520.hp530297, r := 523343, t := 478969, hrt := by decide, hc1 := Block43520.hc1530297, hpExp := Block43520.hpExp530297, ht := by decide },
  { original := ⟨43721, by norm_num⟩, p := 530303, hp := Block43520.hp530303, r := 131172, t := 346081, hrt := by decide, hc1 := Block43520.hc1530303, hpExp := Block43520.hpExp530303, ht := by decide },
  { original := ⟨43722, by norm_num⟩, p := 530303, hp := Block43520.hp530303, r := 487013, t := 198199, hrt := by decide, hc1 := Block43520.hc1530303, hpExp := Block43520.hpExp530303, ht := by decide },
  { original := ⟨43723, by norm_num⟩, p := 530303, hp := Block43520.hp530303, r := 528629, t := 516326, hrt := by decide, hc1 := Block43520.hc1530303, hpExp := Block43520.hpExp530303, ht := by decide },
  { original := ⟨43724, by norm_num⟩, p := 530329, hp := Block43520.hp530329, r := 299652, t := 292623, hrt := by decide, hc1 := Block43520.hc1530329, hpExp := Block43520.hpExp530329, ht := by decide },
  { original := ⟨43725, by norm_num⟩, p := 530339, hp := Block43520.hp530339, r := 205135, t := 160766, hrt := by decide, hc1 := Block43520.hc1530339, hpExp := Block43520.hpExp530339, ht := by decide },
  { original := ⟨43726, by norm_num⟩, p := 530353, hp := Block43520.hp530353, r := 176383, t := 489850, hrt := by decide, hc1 := Block43520.hc1530353, hpExp := Block43520.hpExp530353, ht := by decide },
  { original := ⟨43727, by norm_num⟩, p := 530353, hp := Block43520.hp530353, r := 282089, t := 92960, hrt := by decide, hc1 := Block43520.hc1530353, hpExp := Block43520.hpExp530353, ht := by decide },
  { original := ⟨43728, by norm_num⟩, p := 530353, hp := Block43520.hp530353, r := 410210, t := 477896, hrt := by decide, hc1 := Block43520.hc1530353, hpExp := Block43520.hpExp530353, ht := by decide },
  { original := ⟨43729, by norm_num⟩, p := 530389, hp := Block43520.hp530389, r := 286666, t := 319008, hrt := by decide, hc1 := Block43520.hc1530389, hpExp := Block43520.hpExp530389, ht := by decide },
  { original := ⟨43730, by norm_num⟩, p := 530393, hp := Block43520.hp530393, r := 487665, t := 333255, hrt := by decide, hc1 := Block43520.hc1530393, hpExp := Block43520.hpExp530393, ht := by decide },
  { original := ⟨43731, by norm_num⟩, p := 530429, hp := Block43520.hp530429, r := 374885, t := 120749, hrt := by decide, hc1 := Block43520.hc1530429, hpExp := Block43520.hpExp530429, ht := by decide },
  { original := ⟨43732, by norm_num⟩, p := 530447, hp := Block43520.hp530447, r := 401297, t := 530021, hrt := by decide, hc1 := Block43520.hc1530447, hpExp := Block43520.hpExp530447, ht := by decide },
  { original := ⟨43733, by norm_num⟩, p := 530501, hp := Block43520.hp530501, r := 145937, t := 196962, hrt := by decide, hc1 := Block43520.hc1530501, hpExp := Block43520.hpExp530501, ht := by decide },
  { original := ⟨43734, by norm_num⟩, p := 530507, hp := Block43520.hp530507, r := 42261, t := 337257, hrt := by decide, hc1 := Block43520.hc1530507, hpExp := Block43520.hpExp530507, ht := by decide },
  { original := ⟨43735, by norm_num⟩, p := 530507, hp := Block43520.hp530507, r := 225736, t := 196186, hrt := by decide, hc1 := Block43520.hc1530507, hpExp := Block43520.hpExp530507, ht := by decide },
  { original := ⟨43736, by norm_num⟩, p := 530507, hp := Block43520.hp530507, r := 239135, t := 527571, hrt := by decide, hc1 := Block43520.hc1530507, hpExp := Block43520.hpExp530507, ht := by decide },
  { original := ⟨43737, by norm_num⟩, p := 530513, hp := Block43520.hp530513, r := 228021, t := 481164, hrt := by decide, hc1 := Block43520.hc1530513, hpExp := Block43520.hpExp530513, ht := by decide },
  { original := ⟨43738, by norm_num⟩, p := 530531, hp := Block43520.hp530531, r := 200815, t := 70629, hrt := by decide, hc1 := Block43520.hc1530531, hpExp := Block43520.hpExp530531, ht := by decide },
  { original := ⟨43739, by norm_num⟩, p := 530533, hp := Block43520.hp530533, r := 134605, t := 102340, hrt := by decide, hc1 := Block43520.hc1530533, hpExp := Block43520.hpExp530533, ht := by decide },
  { original := ⟨43740, by norm_num⟩, p := 530539, hp := Block43520.hp530539, r := 107, t := 170379, hrt := by decide, hc1 := Block43520.hc1530539, hpExp := Block43520.hpExp530539, ht := by decide },
  { original := ⟨43741, by norm_num⟩, p := 530539, hp := Block43520.hp530539, r := 91481, t := 177874, hrt := by decide, hc1 := Block43520.hc1530539, hpExp := Block43520.hpExp530539, ht := by decide },
  { original := ⟨43742, by norm_num⟩, p := 530539, hp := Block43520.hp530539, r := 187599, t := 182286, hrt := by decide, hc1 := Block43520.hc1530539, hpExp := Block43520.hpExp530539, ht := by decide },
  { original := ⟨43743, by norm_num⟩, p := 530549, hp := Block43520.hp530549, r := 269771, t := 341983, hrt := by decide, hc1 := Block43520.hc1530549, hpExp := Block43520.hpExp530549, ht := by decide },
  { original := ⟨43744, by norm_num⟩, p := 530567, hp := Block43520.hp530567, r := 398974, t := 111260, hrt := by decide, hc1 := Block43520.hc1530567, hpExp := Block43520.hpExp530567, ht := by decide },
  { original := ⟨43745, by norm_num⟩, p := 530597, hp := Block43520.hp530597, r := 344209, t := 93332, hrt := by decide, hc1 := Block43520.hc1530597, hpExp := Block43520.hpExp530597, ht := by decide },
  { original := ⟨43746, by norm_num⟩, p := 530599, hp := Block43520.hp530599, r := 1484, t := 54924, hrt := by decide, hc1 := Block43520.hc1530599, hpExp := Block43520.hpExp530599, ht := by decide },
  { original := ⟨43747, by norm_num⟩, p := 530609, hp := Block43520.hp530609, r := 47857, t := 429603, hrt := by decide, hc1 := Block43520.hc1530609, hpExp := Block43520.hpExp530609, ht := by decide },
  { original := ⟨43748, by norm_num⟩, p := 530609, hp := Block43520.hp530609, r := 70860, t := 436220, hrt := by decide, hc1 := Block43520.hc1530609, hpExp := Block43520.hpExp530609, ht := by decide },
  { original := ⟨43749, by norm_num⟩, p := 530609, hp := Block43520.hp530609, r := 335542, t := 195395, hrt := by decide, hc1 := Block43520.hc1530609, hpExp := Block43520.hpExp530609, ht := by decide },
  { original := ⟨43750, by norm_num⟩, p := 530653, hp := Block43520.hp530653, r := 17811, t := 279760, hrt := by decide, hc1 := Block43520.hc1530653, hpExp := Block43520.hpExp530653, ht := by decide },
  { original := ⟨43751, by norm_num⟩, p := 530659, hp := Block43520.hp530659, r := 29150, t := 157215, hrt := by decide, hc1 := Block43520.hc1530659, hpExp := Block43520.hpExp530659, ht := by decide },
  { original := ⟨43752, by norm_num⟩, p := 530669, hp := Block43520.hp530669, r := 64666, t := 182362, hrt := by decide, hc1 := Block43520.hc1530669, hpExp := Block43520.hpExp530669, ht := by decide },
  { original := ⟨43753, by norm_num⟩, p := 530693, hp := Block43520.hp530693, r := 16637, t := 440487, hrt := by decide, hc1 := Block43520.hc1530693, hpExp := Block43520.hpExp530693, ht := by decide },
  { original := ⟨43754, by norm_num⟩, p := 530693, hp := Block43520.hp530693, r := 145928, t := 29466, hrt := by decide, hc1 := Block43520.hc1530693, hpExp := Block43520.hpExp530693, ht := by decide },
  { original := ⟨43755, by norm_num⟩, p := 530693, hp := Block43520.hp530693, r := 278030, t := 60740, hrt := by decide, hc1 := Block43520.hc1530693, hpExp := Block43520.hpExp530693, ht := by decide },
  { original := ⟨43756, by norm_num⟩, p := 530701, hp := Block43520.hp530701, r := 166357, t := 134369, hrt := by decide, hc1 := Block43520.hc1530701, hpExp := Block43520.hpExp530701, ht := by decide },
  { original := ⟨43757, by norm_num⟩, p := 530701, hp := Block43520.hp530701, r := 169613, t := 273058, hrt := by decide, hc1 := Block43520.hc1530701, hpExp := Block43520.hpExp530701, ht := by decide },
  { original := ⟨43758, by norm_num⟩, p := 530701, hp := Block43520.hp530701, r := 315225, t := 123274, hrt := by decide, hc1 := Block43520.hc1530701, hpExp := Block43520.hpExp530701, ht := by decide },
  { original := ⟨43759, by norm_num⟩, p := 530731, hp := Block43520.hp530731, r := 229314, t := 10269, hrt := by decide, hc1 := Block43520.hc1530731, hpExp := Block43520.hpExp530731, ht := by decide },
  { original := ⟨43760, by norm_num⟩, p := 530741, hp := Block43520.hp530741, r := 37384, t := 111021, hrt := by decide, hc1 := Block43520.hc1530741, hpExp := Block43520.hpExp530741, ht := by decide },
  { original := ⟨43761, by norm_num⟩, p := 530741, hp := Block43520.hp530741, r := 154067, t := 485874, hrt := by decide, hc1 := Block43520.hc1530741, hpExp := Block43520.hpExp530741, ht := by decide },
  { original := ⟨43762, by norm_num⟩, p := 530741, hp := Block43520.hp530741, r := 298801, t := 464587, hrt := by decide, hc1 := Block43520.hc1530741, hpExp := Block43520.hpExp530741, ht := by decide },
  { original := ⟨43763, by norm_num⟩, p := 530743, hp := Block43520.hp530743, r := 517460, t := 6355, hrt := by decide, hc1 := Block43520.hc1530743, hpExp := Block43520.hpExp530743, ht := by decide },
  { original := ⟨43764, by norm_num⟩, p := 530753, hp := Block43520.hp530753, r := 230348, t := 297985, hrt := by decide, hc1 := Block43520.hc1530753, hpExp := Block43520.hpExp530753, ht := by decide },
  { original := ⟨43765, by norm_num⟩, p := 530797, hp := Block43520.hp530797, r := 182890, t := 203989, hrt := by decide, hc1 := Block43520.hc1530797, hpExp := Block43520.hpExp530797, ht := by decide },
  { original := ⟨43766, by norm_num⟩, p := 530807, hp := Block43520.hp530807, r := 501892, t := 47521, hrt := by decide, hc1 := Block43520.hc1530807, hpExp := Block43520.hpExp530807, ht := by decide },
  { original := ⟨43767, by norm_num⟩, p := 530833, hp := Block43520.hp530833, r := 154799, t := 140914, hrt := by decide, hc1 := Block43520.hc1530833, hpExp := Block43520.hpExp530833, ht := by decide },
  { original := ⟨43768, by norm_num⟩, p := 530837, hp := Block43520.hp530837, r := 337930, t := 170078, hrt := by decide, hc1 := Block43520.hc1530837, hpExp := Block43520.hpExp530837, ht := by decide },
  { original := ⟨43769, by norm_num⟩, p := 530861, hp := Block43520.hp530861, r := 179159, t := 222523, hrt := by decide, hc1 := Block43520.hc1530861, hpExp := Block43520.hpExp530861, ht := by decide },
  { original := ⟨43770, by norm_num⟩, p := 530861, hp := Block43520.hp530861, r := 423294, t := 236041, hrt := by decide, hc1 := Block43520.hc1530861, hpExp := Block43520.hpExp530861, ht := by decide },
  { original := ⟨43771, by norm_num⟩, p := 530861, hp := Block43520.hp530861, r := 525264, t := 72297, hrt := by decide, hc1 := Block43520.hc1530861, hpExp := Block43520.hpExp530861, ht := by decide },
  { original := ⟨43772, by norm_num⟩, p := 530911, hp := Block43520.hp530911, r := 225968, t := 520139, hrt := by decide, hc1 := Block43520.hc1530911, hpExp := Block43520.hpExp530911, ht := by decide },
  { original := ⟨43773, by norm_num⟩, p := 530911, hp := Block43520.hp530911, r := 234113, t := 498745, hrt := by decide, hc1 := Block43520.hc1530911, hpExp := Block43520.hpExp530911, ht := by decide },
  { original := ⟨43774, by norm_num⟩, p := 530911, hp := Block43520.hp530911, r := 234207, t := 42938, hrt := by decide, hc1 := Block43520.hc1530911, hpExp := Block43520.hpExp530911, ht := by decide },
  { original := ⟨43775, by norm_num⟩, p := 530983, hp := Block43520.hp530983, r := 425157, t := 192661, hrt := by decide, hc1 := Block43520.hc1530983, hpExp := Block43520.hpExp530983, ht := by decide },
  { original := ⟨43776, by norm_num⟩, p := 531071, hp := Block43520.hp531071, r := 189770, t := 420125, hrt := by decide, hc1 := Block43520.hc1531071, hpExp := Block43520.hpExp531071, ht := by decide },
  { original := ⟨43777, by norm_num⟩, p := 531079, hp := Block43520.hp531079, r := 255189, t := 453500, hrt := by decide, hc1 := Block43520.hc1531079, hpExp := Block43520.hpExp531079, ht := by decide },
  { original := ⟨43778, by norm_num⟩, p := 531101, hp := Block43520.hp531101, r := 30907, t := 83165, hrt := by decide, hc1 := Block43520.hc1531101, hpExp := Block43520.hpExp531101, ht := by decide },
  { original := ⟨43779, by norm_num⟩, p := 531103, hp := Block43520.hp531103, r := 109759, t := 465484, hrt := by decide, hc1 := Block43520.hc1531103, hpExp := Block43520.hpExp531103, ht := by decide },
  { original := ⟨43780, by norm_num⟩, p := 531121, hp := Block43520.hp531121, r := 79412, t := 401941, hrt := by decide, hc1 := Block43520.hc1531121, hpExp := Block43520.hpExp531121, ht := by decide },
  { original := ⟨43781, by norm_num⟩, p := 531121, hp := Block43520.hp531121, r := 304799, t := 39341, hrt := by decide, hc1 := Block43520.hc1531121, hpExp := Block43520.hpExp531121, ht := by decide },
  { original := ⟨43782, by norm_num⟩, p := 531121, hp := Block43520.hp531121, r := 333474, t := 89839, hrt := by decide, hc1 := Block43520.hc1531121, hpExp := Block43520.hpExp531121, ht := by decide },
  { original := ⟨43783, by norm_num⟩, p := 531133, hp := Block43520.hp531133, r := 51664, t := 263287, hrt := by decide, hc1 := Block43520.hc1531133, hpExp := Block43520.hpExp531133, ht := by decide },
  { original := ⟨43784, by norm_num⟩, p := 531143, hp := Block43520.hp531143, r := 227766, t := 90254, hrt := by decide, hc1 := Block43520.hc1531143, hpExp := Block43520.hpExp531143, ht := by decide },
  { original := ⟨43785, by norm_num⟩, p := 531163, hp := Block43520.hp531163, r := 267082, t := 154506, hrt := by decide, hc1 := Block43520.hc1531163, hpExp := Block43520.hpExp531163, ht := by decide },
  { original := ⟨43786, by norm_num⟩, p := 531163, hp := Block43520.hp531163, r := 322364, t := 124891, hrt := by decide, hc1 := Block43520.hc1531163, hpExp := Block43520.hpExp531163, ht := by decide },
  { original := ⟨43787, by norm_num⟩, p := 531163, hp := Block43520.hp531163, r := 465673, t := 251766, hrt := by decide, hc1 := Block43520.hc1531163, hpExp := Block43520.hpExp531163, ht := by decide },
  { original := ⟨43788, by norm_num⟩, p := 531169, hp := Block43520.hp531169, r := 117655, t := 471245, hrt := by decide, hc1 := Block43520.hc1531169, hpExp := Block43520.hpExp531169, ht := by decide },
  { original := ⟨43789, by norm_num⟩, p := 531169, hp := Block43520.hp531169, r := 219401, t := 114374, hrt := by decide, hc1 := Block43520.hc1531169, hpExp := Block43520.hpExp531169, ht := by decide },
  { original := ⟨43790, by norm_num⟩, p := 531169, hp := Block43520.hp531169, r := 480477, t := 476719, hrt := by decide, hc1 := Block43520.hc1531169, hpExp := Block43520.hpExp531169, ht := by decide },
  { original := ⟨43791, by norm_num⟩, p := 531173, hp := Block43520.hp531173, r := 222337, t := 339364, hrt := by decide, hc1 := Block43520.hc1531173, hpExp := Block43520.hpExp531173, ht := by decide },
  { original := ⟨43792, by norm_num⟩, p := 531173, hp := Block43520.hp531173, r := 429473, t := 445922, hrt := by decide, hc1 := Block43520.hc1531173, hpExp := Block43520.hpExp531173, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime43520 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert43520 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert43520_original : CertSeq 43520 cert43520 := by intro i; fin_cases i <;> rfl

theorem cert43520_rawRoot (i : Fin 256) : rawEval (cert43520 i).p (cert43520 i).r = 0 := by
  exact cert_rawRoot (cert43520 i)

@[simp] theorem prime43520_absNorm (i : Fin 256) :
    (prime43520 i).asIdeal.absNorm = (cert43520 i).p := by
  simp [prime43520]

@[simp] theorem prime43520_inertiaDeg (i : Fin 256) :
    (prime43520 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime43520]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert43520_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert43520_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime43520_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime43520_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
