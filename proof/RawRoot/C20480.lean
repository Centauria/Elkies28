import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block20480
theorem hp230719 : Nat.Prime 230719 := by norm_num
theorem hc1230719 : (K28Cubic.c1 : ZMod 230719) ≠ 0 := by decide
theorem hpExp230719 : ¬ 230719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 230719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp230767 : Nat.Prime 230767 := by norm_num
theorem hc1230767 : (K28Cubic.c1 : ZMod 230767) ≠ 0 := by decide
theorem hpExp230767 : ¬ 230767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 230767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp230771 : Nat.Prime 230771 := by norm_num
theorem hc1230771 : (K28Cubic.c1 : ZMod 230771) ≠ 0 := by decide
theorem hpExp230771 : ¬ 230771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 230771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp230773 : Nat.Prime 230773 := by norm_num
theorem hc1230773 : (K28Cubic.c1 : ZMod 230773) ≠ 0 := by decide
theorem hpExp230773 : ¬ 230773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 230773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp230819 : Nat.Prime 230819 := by norm_num
theorem hc1230819 : (K28Cubic.c1 : ZMod 230819) ≠ 0 := by decide
theorem hpExp230819 : ¬ 230819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 230819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp230849 : Nat.Prime 230849 := by norm_num
theorem hc1230849 : (K28Cubic.c1 : ZMod 230849) ≠ 0 := by decide
theorem hpExp230849 : ¬ 230849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 230849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp230861 : Nat.Prime 230861 := by norm_num
theorem hc1230861 : (K28Cubic.c1 : ZMod 230861) ≠ 0 := by decide
theorem hpExp230861 : ¬ 230861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 230861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp230863 : Nat.Prime 230863 := by norm_num
theorem hc1230863 : (K28Cubic.c1 : ZMod 230863) ≠ 0 := by decide
theorem hpExp230863 : ¬ 230863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 230863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp230891 : Nat.Prime 230891 := by norm_num
theorem hc1230891 : (K28Cubic.c1 : ZMod 230891) ≠ 0 := by decide
theorem hpExp230891 : ¬ 230891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 230891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp230933 : Nat.Prime 230933 := by norm_num
theorem hc1230933 : (K28Cubic.c1 : ZMod 230933) ≠ 0 := by decide
theorem hpExp230933 : ¬ 230933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 230933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp230939 : Nat.Prime 230939 := by norm_num
theorem hc1230939 : (K28Cubic.c1 : ZMod 230939) ≠ 0 := by decide
theorem hpExp230939 : ¬ 230939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 230939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp230941 : Nat.Prime 230941 := by norm_num
theorem hc1230941 : (K28Cubic.c1 : ZMod 230941) ≠ 0 := by decide
theorem hpExp230941 : ¬ 230941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 230941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp230959 : Nat.Prime 230959 := by norm_num
theorem hc1230959 : (K28Cubic.c1 : ZMod 230959) ≠ 0 := by decide
theorem hpExp230959 : ¬ 230959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 230959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp230999 : Nat.Prime 230999 := by norm_num
theorem hc1230999 : (K28Cubic.c1 : ZMod 230999) ≠ 0 := by decide
theorem hpExp230999 : ¬ 230999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 230999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp231019 : Nat.Prime 231019 := by norm_num
theorem hc1231019 : (K28Cubic.c1 : ZMod 231019) ≠ 0 := by decide
theorem hpExp231019 : ¬ 231019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 231019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp231031 : Nat.Prime 231031 := by norm_num
theorem hc1231031 : (K28Cubic.c1 : ZMod 231031) ≠ 0 := by decide
theorem hpExp231031 : ¬ 231031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 231031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp231041 : Nat.Prime 231041 := by norm_num
theorem hc1231041 : (K28Cubic.c1 : ZMod 231041) ≠ 0 := by decide
theorem hpExp231041 : ¬ 231041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 231041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp231053 : Nat.Prime 231053 := by norm_num
theorem hc1231053 : (K28Cubic.c1 : ZMod 231053) ≠ 0 := by decide
theorem hpExp231053 : ¬ 231053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 231053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp231067 : Nat.Prime 231067 := by norm_num
theorem hc1231067 : (K28Cubic.c1 : ZMod 231067) ≠ 0 := by decide
theorem hpExp231067 : ¬ 231067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 231067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp231079 : Nat.Prime 231079 := by norm_num
theorem hc1231079 : (K28Cubic.c1 : ZMod 231079) ≠ 0 := by decide
theorem hpExp231079 : ¬ 231079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 231079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp231107 : Nat.Prime 231107 := by norm_num
theorem hc1231107 : (K28Cubic.c1 : ZMod 231107) ≠ 0 := by decide
theorem hpExp231107 : ¬ 231107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 231107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp231169 : Nat.Prime 231169 := by norm_num
theorem hc1231169 : (K28Cubic.c1 : ZMod 231169) ≠ 0 := by decide
theorem hpExp231169 : ¬ 231169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 231169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp231241 : Nat.Prime 231241 := by norm_num
theorem hc1231241 : (K28Cubic.c1 : ZMod 231241) ≠ 0 := by decide
theorem hpExp231241 : ¬ 231241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 231241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp231271 : Nat.Prime 231271 := by norm_num
theorem hc1231271 : (K28Cubic.c1 : ZMod 231271) ≠ 0 := by decide
theorem hpExp231271 : ¬ 231271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 231271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp231293 : Nat.Prime 231293 := by norm_num
theorem hc1231293 : (K28Cubic.c1 : ZMod 231293) ≠ 0 := by decide
theorem hpExp231293 : ¬ 231293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 231293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp231299 : Nat.Prime 231299 := by norm_num
theorem hc1231299 : (K28Cubic.c1 : ZMod 231299) ≠ 0 := by decide
theorem hpExp231299 : ¬ 231299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 231299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp231331 : Nat.Prime 231331 := by norm_num
theorem hc1231331 : (K28Cubic.c1 : ZMod 231331) ≠ 0 := by decide
theorem hpExp231331 : ¬ 231331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 231331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp231347 : Nat.Prime 231347 := by norm_num
theorem hc1231347 : (K28Cubic.c1 : ZMod 231347) ≠ 0 := by decide
theorem hpExp231347 : ¬ 231347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 231347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp231349 : Nat.Prime 231349 := by norm_num
theorem hc1231349 : (K28Cubic.c1 : ZMod 231349) ≠ 0 := by decide
theorem hpExp231349 : ¬ 231349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 231349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp231359 : Nat.Prime 231359 := by norm_num
theorem hc1231359 : (K28Cubic.c1 : ZMod 231359) ≠ 0 := by decide
theorem hpExp231359 : ¬ 231359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 231359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp231367 : Nat.Prime 231367 := by norm_num
theorem hc1231367 : (K28Cubic.c1 : ZMod 231367) ≠ 0 := by decide
theorem hpExp231367 : ¬ 231367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 231367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp231379 : Nat.Prime 231379 := by norm_num
theorem hc1231379 : (K28Cubic.c1 : ZMod 231379) ≠ 0 := by decide
theorem hpExp231379 : ¬ 231379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 231379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp231419 : Nat.Prime 231419 := by norm_num
theorem hc1231419 : (K28Cubic.c1 : ZMod 231419) ≠ 0 := by decide
theorem hpExp231419 : ¬ 231419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 231419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp231431 : Nat.Prime 231431 := by norm_num
theorem hc1231431 : (K28Cubic.c1 : ZMod 231431) ≠ 0 := by decide
theorem hpExp231431 : ¬ 231431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 231431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp231433 : Nat.Prime 231433 := by norm_num
theorem hc1231433 : (K28Cubic.c1 : ZMod 231433) ≠ 0 := by decide
theorem hpExp231433 : ¬ 231433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 231433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp231443 : Nat.Prime 231443 := by norm_num
theorem hc1231443 : (K28Cubic.c1 : ZMod 231443) ≠ 0 := by decide
theorem hpExp231443 : ¬ 231443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 231443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp231461 : Nat.Prime 231461 := by norm_num
theorem hc1231461 : (K28Cubic.c1 : ZMod 231461) ≠ 0 := by decide
theorem hpExp231461 : ¬ 231461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 231461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp231463 : Nat.Prime 231463 := by norm_num
theorem hc1231463 : (K28Cubic.c1 : ZMod 231463) ≠ 0 := by decide
theorem hpExp231463 : ¬ 231463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 231463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp231479 : Nat.Prime 231479 := by norm_num
theorem hc1231479 : (K28Cubic.c1 : ZMod 231479) ≠ 0 := by decide
theorem hpExp231479 : ¬ 231479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 231479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp231481 : Nat.Prime 231481 := by norm_num
theorem hc1231481 : (K28Cubic.c1 : ZMod 231481) ≠ 0 := by decide
theorem hpExp231481 : ¬ 231481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 231481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp231503 : Nat.Prime 231503 := by norm_num
theorem hc1231503 : (K28Cubic.c1 : ZMod 231503) ≠ 0 := by decide
theorem hpExp231503 : ¬ 231503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 231503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp231529 : Nat.Prime 231529 := by norm_num
theorem hc1231529 : (K28Cubic.c1 : ZMod 231529) ≠ 0 := by decide
theorem hpExp231529 : ¬ 231529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 231529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp231533 : Nat.Prime 231533 := by norm_num
theorem hc1231533 : (K28Cubic.c1 : ZMod 231533) ≠ 0 := by decide
theorem hpExp231533 : ¬ 231533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 231533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp231547 : Nat.Prime 231547 := by norm_num
theorem hc1231547 : (K28Cubic.c1 : ZMod 231547) ≠ 0 := by decide
theorem hpExp231547 : ¬ 231547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 231547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp231551 : Nat.Prime 231551 := by norm_num
theorem hc1231551 : (K28Cubic.c1 : ZMod 231551) ≠ 0 := by decide
theorem hpExp231551 : ¬ 231551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 231551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp231559 : Nat.Prime 231559 := by norm_num
theorem hc1231559 : (K28Cubic.c1 : ZMod 231559) ≠ 0 := by decide
theorem hpExp231559 : ¬ 231559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 231559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp231589 : Nat.Prime 231589 := by norm_num
theorem hc1231589 : (K28Cubic.c1 : ZMod 231589) ≠ 0 := by decide
theorem hpExp231589 : ¬ 231589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 231589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp231599 : Nat.Prime 231599 := by norm_num
theorem hc1231599 : (K28Cubic.c1 : ZMod 231599) ≠ 0 := by decide
theorem hpExp231599 : ¬ 231599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 231599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp231611 : Nat.Prime 231611 := by norm_num
theorem hc1231611 : (K28Cubic.c1 : ZMod 231611) ≠ 0 := by decide
theorem hpExp231611 : ¬ 231611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 231611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp231613 : Nat.Prime 231613 := by norm_num
theorem hc1231613 : (K28Cubic.c1 : ZMod 231613) ≠ 0 := by decide
theorem hpExp231613 : ¬ 231613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 231613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp231631 : Nat.Prime 231631 := by norm_num
theorem hc1231631 : (K28Cubic.c1 : ZMod 231631) ≠ 0 := by decide
theorem hpExp231631 : ¬ 231631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 231631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp231643 : Nat.Prime 231643 := by norm_num
theorem hc1231643 : (K28Cubic.c1 : ZMod 231643) ≠ 0 := by decide
theorem hpExp231643 : ¬ 231643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 231643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp231709 : Nat.Prime 231709 := by norm_num
theorem hc1231709 : (K28Cubic.c1 : ZMod 231709) ≠ 0 := by decide
theorem hpExp231709 : ¬ 231709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 231709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp231779 : Nat.Prime 231779 := by norm_num
theorem hc1231779 : (K28Cubic.c1 : ZMod 231779) ≠ 0 := by decide
theorem hpExp231779 : ¬ 231779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 231779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp231799 : Nat.Prime 231799 := by norm_num
theorem hc1231799 : (K28Cubic.c1 : ZMod 231799) ≠ 0 := by decide
theorem hpExp231799 : ¬ 231799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 231799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp231809 : Nat.Prime 231809 := by norm_num
theorem hc1231809 : (K28Cubic.c1 : ZMod 231809) ≠ 0 := by decide
theorem hpExp231809 : ¬ 231809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 231809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp231821 : Nat.Prime 231821 := by norm_num
theorem hc1231821 : (K28Cubic.c1 : ZMod 231821) ≠ 0 := by decide
theorem hpExp231821 : ¬ 231821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 231821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp231823 : Nat.Prime 231823 := by norm_num
theorem hc1231823 : (K28Cubic.c1 : ZMod 231823) ≠ 0 := by decide
theorem hpExp231823 : ¬ 231823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 231823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp231827 : Nat.Prime 231827 := by norm_num
theorem hc1231827 : (K28Cubic.c1 : ZMod 231827) ≠ 0 := by decide
theorem hpExp231827 : ¬ 231827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 231827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp231859 : Nat.Prime 231859 := by norm_num
theorem hc1231859 : (K28Cubic.c1 : ZMod 231859) ≠ 0 := by decide
theorem hpExp231859 : ¬ 231859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 231859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp231893 : Nat.Prime 231893 := by norm_num
theorem hc1231893 : (K28Cubic.c1 : ZMod 231893) ≠ 0 := by decide
theorem hpExp231893 : ¬ 231893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 231893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp231923 : Nat.Prime 231923 := by norm_num
theorem hc1231923 : (K28Cubic.c1 : ZMod 231923) ≠ 0 := by decide
theorem hpExp231923 : ¬ 231923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 231923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp231947 : Nat.Prime 231947 := by norm_num
theorem hc1231947 : (K28Cubic.c1 : ZMod 231947) ≠ 0 := by decide
theorem hpExp231947 : ¬ 231947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 231947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp231961 : Nat.Prime 231961 := by norm_num
theorem hc1231961 : (K28Cubic.c1 : ZMod 231961) ≠ 0 := by decide
theorem hpExp231961 : ¬ 231961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 231961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp232003 : Nat.Prime 232003 := by norm_num
theorem hc1232003 : (K28Cubic.c1 : ZMod 232003) ≠ 0 := by decide
theorem hpExp232003 : ¬ 232003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 232003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp232007 : Nat.Prime 232007 := by norm_num
theorem hc1232007 : (K28Cubic.c1 : ZMod 232007) ≠ 0 := by decide
theorem hpExp232007 : ¬ 232007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 232007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp232049 : Nat.Prime 232049 := by norm_num
theorem hc1232049 : (K28Cubic.c1 : ZMod 232049) ≠ 0 := by decide
theorem hpExp232049 : ¬ 232049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 232049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp232051 : Nat.Prime 232051 := by norm_num
theorem hc1232051 : (K28Cubic.c1 : ZMod 232051) ≠ 0 := by decide
theorem hpExp232051 : ¬ 232051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 232051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp232073 : Nat.Prime 232073 := by norm_num
theorem hc1232073 : (K28Cubic.c1 : ZMod 232073) ≠ 0 := by decide
theorem hpExp232073 : ¬ 232073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 232073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp232079 : Nat.Prime 232079 := by norm_num
theorem hc1232079 : (K28Cubic.c1 : ZMod 232079) ≠ 0 := by decide
theorem hpExp232079 : ¬ 232079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 232079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp232081 : Nat.Prime 232081 := by norm_num
theorem hc1232081 : (K28Cubic.c1 : ZMod 232081) ≠ 0 := by decide
theorem hpExp232081 : ¬ 232081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 232081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp232109 : Nat.Prime 232109 := by norm_num
theorem hc1232109 : (K28Cubic.c1 : ZMod 232109) ≠ 0 := by decide
theorem hpExp232109 : ¬ 232109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 232109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp232117 : Nat.Prime 232117 := by norm_num
theorem hc1232117 : (K28Cubic.c1 : ZMod 232117) ≠ 0 := by decide
theorem hpExp232117 : ¬ 232117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 232117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp232129 : Nat.Prime 232129 := by norm_num
theorem hc1232129 : (K28Cubic.c1 : ZMod 232129) ≠ 0 := by decide
theorem hpExp232129 : ¬ 232129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 232129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp232153 : Nat.Prime 232153 := by norm_num
theorem hc1232153 : (K28Cubic.c1 : ZMod 232153) ≠ 0 := by decide
theorem hpExp232153 : ¬ 232153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 232153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp232171 : Nat.Prime 232171 := by norm_num
theorem hc1232171 : (K28Cubic.c1 : ZMod 232171) ≠ 0 := by decide
theorem hpExp232171 : ¬ 232171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 232171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp232187 : Nat.Prime 232187 := by norm_num
theorem hc1232187 : (K28Cubic.c1 : ZMod 232187) ≠ 0 := by decide
theorem hpExp232187 : ¬ 232187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 232187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp232189 : Nat.Prime 232189 := by norm_num
theorem hc1232189 : (K28Cubic.c1 : ZMod 232189) ≠ 0 := by decide
theorem hpExp232189 : ¬ 232189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 232189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp232207 : Nat.Prime 232207 := by norm_num
theorem hc1232207 : (K28Cubic.c1 : ZMod 232207) ≠ 0 := by decide
theorem hpExp232207 : ¬ 232207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 232207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp232217 : Nat.Prime 232217 := by norm_num
theorem hc1232217 : (K28Cubic.c1 : ZMod 232217) ≠ 0 := by decide
theorem hpExp232217 : ¬ 232217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 232217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp232259 : Nat.Prime 232259 := by norm_num
theorem hc1232259 : (K28Cubic.c1 : ZMod 232259) ≠ 0 := by decide
theorem hpExp232259 : ¬ 232259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 232259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp232303 : Nat.Prime 232303 := by norm_num
theorem hc1232303 : (K28Cubic.c1 : ZMod 232303) ≠ 0 := by decide
theorem hpExp232303 : ¬ 232303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 232303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp232307 : Nat.Prime 232307 := by norm_num
theorem hc1232307 : (K28Cubic.c1 : ZMod 232307) ≠ 0 := by decide
theorem hpExp232307 : ¬ 232307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 232307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp232333 : Nat.Prime 232333 := by norm_num
theorem hc1232333 : (K28Cubic.c1 : ZMod 232333) ≠ 0 := by decide
theorem hpExp232333 : ¬ 232333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 232333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp232357 : Nat.Prime 232357 := by norm_num
theorem hc1232357 : (K28Cubic.c1 : ZMod 232357) ≠ 0 := by decide
theorem hpExp232357 : ¬ 232357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 232357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp232363 : Nat.Prime 232363 := by norm_num
theorem hc1232363 : (K28Cubic.c1 : ZMod 232363) ≠ 0 := by decide
theorem hpExp232363 : ¬ 232363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 232363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp232367 : Nat.Prime 232367 := by norm_num
theorem hc1232367 : (K28Cubic.c1 : ZMod 232367) ≠ 0 := by decide
theorem hpExp232367 : ¬ 232367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 232367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp232409 : Nat.Prime 232409 := by norm_num
theorem hc1232409 : (K28Cubic.c1 : ZMod 232409) ≠ 0 := by decide
theorem hpExp232409 : ¬ 232409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 232409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp232411 : Nat.Prime 232411 := by norm_num
theorem hc1232411 : (K28Cubic.c1 : ZMod 232411) ≠ 0 := by decide
theorem hpExp232411 : ¬ 232411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 232411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp232417 : Nat.Prime 232417 := by norm_num
theorem hc1232417 : (K28Cubic.c1 : ZMod 232417) ≠ 0 := by decide
theorem hpExp232417 : ¬ 232417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 232417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp232439 : Nat.Prime 232439 := by norm_num
theorem hc1232439 : (K28Cubic.c1 : ZMod 232439) ≠ 0 := by decide
theorem hpExp232439 : ¬ 232439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 232439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp232457 : Nat.Prime 232457 := by norm_num
theorem hc1232457 : (K28Cubic.c1 : ZMod 232457) ≠ 0 := by decide
theorem hpExp232457 : ¬ 232457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 232457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp232459 : Nat.Prime 232459 := by norm_num
theorem hc1232459 : (K28Cubic.c1 : ZMod 232459) ≠ 0 := by decide
theorem hpExp232459 : ¬ 232459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 232459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp232487 : Nat.Prime 232487 := by norm_num
theorem hc1232487 : (K28Cubic.c1 : ZMod 232487) ≠ 0 := by decide
theorem hpExp232487 : ¬ 232487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 232487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp232499 : Nat.Prime 232499 := by norm_num
theorem hc1232499 : (K28Cubic.c1 : ZMod 232499) ≠ 0 := by decide
theorem hpExp232499 : ¬ 232499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 232499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp232513 : Nat.Prime 232513 := by norm_num
theorem hc1232513 : (K28Cubic.c1 : ZMod 232513) ≠ 0 := by decide
theorem hpExp232513 : ¬ 232513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 232513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp232523 : Nat.Prime 232523 := by norm_num
theorem hc1232523 : (K28Cubic.c1 : ZMod 232523) ≠ 0 := by decide
theorem hpExp232523 : ¬ 232523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 232523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp232567 : Nat.Prime 232567 := by norm_num
theorem hc1232567 : (K28Cubic.c1 : ZMod 232567) ≠ 0 := by decide
theorem hpExp232567 : ¬ 232567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 232567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp232571 : Nat.Prime 232571 := by norm_num
theorem hc1232571 : (K28Cubic.c1 : ZMod 232571) ≠ 0 := by decide
theorem hpExp232571 : ¬ 232571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 232571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp232621 : Nat.Prime 232621 := by norm_num
theorem hc1232621 : (K28Cubic.c1 : ZMod 232621) ≠ 0 := by decide
theorem hpExp232621 : ¬ 232621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 232621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp232633 : Nat.Prime 232633 := by norm_num
theorem hc1232633 : (K28Cubic.c1 : ZMod 232633) ≠ 0 := by decide
theorem hpExp232633 : ¬ 232633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 232633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp232669 : Nat.Prime 232669 := by norm_num
theorem hc1232669 : (K28Cubic.c1 : ZMod 232669) ≠ 0 := by decide
theorem hpExp232669 : ¬ 232669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 232669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp232699 : Nat.Prime 232699 := by norm_num
theorem hc1232699 : (K28Cubic.c1 : ZMod 232699) ≠ 0 := by decide
theorem hpExp232699 : ¬ 232699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 232699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp232709 : Nat.Prime 232709 := by norm_num
theorem hc1232709 : (K28Cubic.c1 : ZMod 232709) ≠ 0 := by decide
theorem hpExp232709 : ¬ 232709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 232709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp232711 : Nat.Prime 232711 := by norm_num
theorem hc1232711 : (K28Cubic.c1 : ZMod 232711) ≠ 0 := by decide
theorem hpExp232711 : ¬ 232711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 232711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp232751 : Nat.Prime 232751 := by norm_num
theorem hc1232751 : (K28Cubic.c1 : ZMod 232751) ≠ 0 := by decide
theorem hpExp232751 : ¬ 232751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 232751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp232753 : Nat.Prime 232753 := by norm_num
theorem hc1232753 : (K28Cubic.c1 : ZMod 232753) ≠ 0 := by decide
theorem hpExp232753 : ¬ 232753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 232753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp232777 : Nat.Prime 232777 := by norm_num
theorem hc1232777 : (K28Cubic.c1 : ZMod 232777) ≠ 0 := by decide
theorem hpExp232777 : ¬ 232777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 232777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp232801 : Nat.Prime 232801 := by norm_num
theorem hc1232801 : (K28Cubic.c1 : ZMod 232801) ≠ 0 := by decide
theorem hpExp232801 : ¬ 232801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 232801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp232811 : Nat.Prime 232811 := by norm_num
theorem hc1232811 : (K28Cubic.c1 : ZMod 232811) ≠ 0 := by decide
theorem hpExp232811 : ¬ 232811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 232811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp232819 : Nat.Prime 232819 := by norm_num
theorem hc1232819 : (K28Cubic.c1 : ZMod 232819) ≠ 0 := by decide
theorem hpExp232819 : ¬ 232819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 232819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp232823 : Nat.Prime 232823 := by norm_num
theorem hc1232823 : (K28Cubic.c1 : ZMod 232823) ≠ 0 := by decide
theorem hpExp232823 : ¬ 232823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 232823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp232847 : Nat.Prime 232847 := by norm_num
theorem hc1232847 : (K28Cubic.c1 : ZMod 232847) ≠ 0 := by decide
theorem hpExp232847 : ¬ 232847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 232847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp232861 : Nat.Prime 232861 := by norm_num
theorem hc1232861 : (K28Cubic.c1 : ZMod 232861) ≠ 0 := by decide
theorem hpExp232861 : ¬ 232861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 232861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp232877 : Nat.Prime 232877 := by norm_num
theorem hc1232877 : (K28Cubic.c1 : ZMod 232877) ≠ 0 := by decide
theorem hpExp232877 : ¬ 232877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 232877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp232891 : Nat.Prime 232891 := by norm_num
theorem hc1232891 : (K28Cubic.c1 : ZMod 232891) ≠ 0 := by decide
theorem hpExp232891 : ¬ 232891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 232891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp232907 : Nat.Prime 232907 := by norm_num
theorem hc1232907 : (K28Cubic.c1 : ZMod 232907) ≠ 0 := by decide
theorem hpExp232907 : ¬ 232907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 232907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp232919 : Nat.Prime 232919 := by norm_num
theorem hc1232919 : (K28Cubic.c1 : ZMod 232919) ≠ 0 := by decide
theorem hpExp232919 : ¬ 232919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 232919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp232937 : Nat.Prime 232937 := by norm_num
theorem hc1232937 : (K28Cubic.c1 : ZMod 232937) ≠ 0 := by decide
theorem hpExp232937 : ¬ 232937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 232937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp232987 : Nat.Prime 232987 := by norm_num
theorem hc1232987 : (K28Cubic.c1 : ZMod 232987) ≠ 0 := by decide
theorem hpExp232987 : ¬ 232987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 232987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp233021 : Nat.Prime 233021 := by norm_num
theorem hc1233021 : (K28Cubic.c1 : ZMod 233021) ≠ 0 := by decide
theorem hpExp233021 : ¬ 233021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 233021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp233069 : Nat.Prime 233069 := by norm_num
theorem hc1233069 : (K28Cubic.c1 : ZMod 233069) ≠ 0 := by decide
theorem hpExp233069 : ¬ 233069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 233069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp233083 : Nat.Prime 233083 := by norm_num
theorem hc1233083 : (K28Cubic.c1 : ZMod 233083) ≠ 0 := by decide
theorem hpExp233083 : ¬ 233083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 233083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp233113 : Nat.Prime 233113 := by norm_num
theorem hc1233113 : (K28Cubic.c1 : ZMod 233113) ≠ 0 := by decide
theorem hpExp233113 : ¬ 233113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 233113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp233141 : Nat.Prime 233141 := by norm_num
theorem hc1233141 : (K28Cubic.c1 : ZMod 233141) ≠ 0 := by decide
theorem hpExp233141 : ¬ 233141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 233141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp233143 : Nat.Prime 233143 := by norm_num
theorem hc1233143 : (K28Cubic.c1 : ZMod 233143) ≠ 0 := by decide
theorem hpExp233143 : ¬ 233143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 233143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp233159 : Nat.Prime 233159 := by norm_num
theorem hc1233159 : (K28Cubic.c1 : ZMod 233159) ≠ 0 := by decide
theorem hpExp233159 : ¬ 233159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 233159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp233161 : Nat.Prime 233161 := by norm_num
theorem hc1233161 : (K28Cubic.c1 : ZMod 233161) ≠ 0 := by decide
theorem hpExp233161 : ¬ 233161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 233161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp233173 : Nat.Prime 233173 := by norm_num
theorem hc1233173 : (K28Cubic.c1 : ZMod 233173) ≠ 0 := by decide
theorem hpExp233173 : ¬ 233173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 233173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp233239 : Nat.Prime 233239 := by norm_num
theorem hc1233239 : (K28Cubic.c1 : ZMod 233239) ≠ 0 := by decide
theorem hpExp233239 : ¬ 233239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 233239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp233251 : Nat.Prime 233251 := by norm_num
theorem hc1233251 : (K28Cubic.c1 : ZMod 233251) ≠ 0 := by decide
theorem hpExp233251 : ¬ 233251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 233251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp233267 : Nat.Prime 233267 := by norm_num
theorem hc1233267 : (K28Cubic.c1 : ZMod 233267) ≠ 0 := by decide
theorem hpExp233267 : ¬ 233267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 233267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp233279 : Nat.Prime 233279 := by norm_num
theorem hc1233279 : (K28Cubic.c1 : ZMod 233279) ≠ 0 := by decide
theorem hpExp233279 : ¬ 233279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 233279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp233293 : Nat.Prime 233293 := by norm_num
theorem hc1233293 : (K28Cubic.c1 : ZMod 233293) ≠ 0 := by decide
theorem hpExp233293 : ¬ 233293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 233293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp233297 : Nat.Prime 233297 := by norm_num
theorem hc1233297 : (K28Cubic.c1 : ZMod 233297) ≠ 0 := by decide
theorem hpExp233297 : ¬ 233297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 233297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp233323 : Nat.Prime 233323 := by norm_num
theorem hc1233323 : (K28Cubic.c1 : ZMod 233323) ≠ 0 := by decide
theorem hpExp233323 : ¬ 233323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 233323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp233329 : Nat.Prime 233329 := by norm_num
theorem hc1233329 : (K28Cubic.c1 : ZMod 233329) ≠ 0 := by decide
theorem hpExp233329 : ¬ 233329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 233329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp233347 : Nat.Prime 233347 := by norm_num
theorem hc1233347 : (K28Cubic.c1 : ZMod 233347) ≠ 0 := by decide
theorem hpExp233347 : ¬ 233347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 233347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp233371 : Nat.Prime 233371 := by norm_num
theorem hc1233371 : (K28Cubic.c1 : ZMod 233371) ≠ 0 := by decide
theorem hpExp233371 : ¬ 233371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 233371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp233407 : Nat.Prime 233407 := by norm_num
theorem hc1233407 : (K28Cubic.c1 : ZMod 233407) ≠ 0 := by decide
theorem hpExp233407 : ¬ 233407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 233407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp233417 : Nat.Prime 233417 := by norm_num
theorem hc1233417 : (K28Cubic.c1 : ZMod 233417) ≠ 0 := by decide
theorem hpExp233417 : ¬ 233417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 233417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp233419 : Nat.Prime 233419 := by norm_num
theorem hc1233419 : (K28Cubic.c1 : ZMod 233419) ≠ 0 := by decide
theorem hpExp233419 : ¬ 233419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 233419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp233423 : Nat.Prime 233423 := by norm_num
theorem hc1233423 : (K28Cubic.c1 : ZMod 233423) ≠ 0 := by decide
theorem hpExp233423 : ¬ 233423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 233423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp233437 : Nat.Prime 233437 := by norm_num
theorem hc1233437 : (K28Cubic.c1 : ZMod 233437) ≠ 0 := by decide
theorem hpExp233437 : ¬ 233437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 233437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp233477 : Nat.Prime 233477 := by norm_num
theorem hc1233477 : (K28Cubic.c1 : ZMod 233477) ≠ 0 := by decide
theorem hpExp233477 : ¬ 233477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 233477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp233489 : Nat.Prime 233489 := by norm_num
theorem hc1233489 : (K28Cubic.c1 : ZMod 233489) ≠ 0 := by decide
theorem hpExp233489 : ¬ 233489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 233489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp233509 : Nat.Prime 233509 := by norm_num
theorem hc1233509 : (K28Cubic.c1 : ZMod 233509) ≠ 0 := by decide
theorem hpExp233509 : ¬ 233509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 233509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp233549 : Nat.Prime 233549 := by norm_num
theorem hc1233549 : (K28Cubic.c1 : ZMod 233549) ≠ 0 := by decide
theorem hpExp233549 : ¬ 233549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 233549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp233551 : Nat.Prime 233551 := by norm_num
theorem hc1233551 : (K28Cubic.c1 : ZMod 233551) ≠ 0 := by decide
theorem hpExp233551 : ¬ 233551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 233551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp233557 : Nat.Prime 233557 := by norm_num
theorem hc1233557 : (K28Cubic.c1 : ZMod 233557) ≠ 0 := by decide
theorem hpExp233557 : ¬ 233557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 233557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp233591 : Nat.Prime 233591 := by norm_num
theorem hc1233591 : (K28Cubic.c1 : ZMod 233591) ≠ 0 := by decide
theorem hpExp233591 : ¬ 233591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 233591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp233599 : Nat.Prime 233599 := by norm_num
theorem hc1233599 : (K28Cubic.c1 : ZMod 233599) ≠ 0 := by decide
theorem hpExp233599 : ¬ 233599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 233599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp233609 : Nat.Prime 233609 := by norm_num
theorem hc1233609 : (K28Cubic.c1 : ZMod 233609) ≠ 0 := by decide
theorem hpExp233609 : ¬ 233609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 233609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp233617 : Nat.Prime 233617 := by norm_num
theorem hc1233617 : (K28Cubic.c1 : ZMod 233617) ≠ 0 := by decide
theorem hpExp233617 : ¬ 233617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 233617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp233663 : Nat.Prime 233663 := by norm_num
theorem hc1233663 : (K28Cubic.c1 : ZMod 233663) ≠ 0 := by decide
theorem hpExp233663 : ¬ 233663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 233663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp233669 : Nat.Prime 233669 := by norm_num
theorem hc1233669 : (K28Cubic.c1 : ZMod 233669) ≠ 0 := by decide
theorem hpExp233669 : ¬ 233669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 233669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp233683 : Nat.Prime 233683 := by norm_num
theorem hc1233683 : (K28Cubic.c1 : ZMod 233683) ≠ 0 := by decide
theorem hpExp233683 : ¬ 233683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 233683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp233687 : Nat.Prime 233687 := by norm_num
theorem hc1233687 : (K28Cubic.c1 : ZMod 233687) ≠ 0 := by decide
theorem hpExp233687 : ¬ 233687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 233687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp233689 : Nat.Prime 233689 := by norm_num
theorem hc1233689 : (K28Cubic.c1 : ZMod 233689) ≠ 0 := by decide
theorem hpExp233689 : ¬ 233689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 233689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp233693 : Nat.Prime 233693 := by norm_num
theorem hc1233693 : (K28Cubic.c1 : ZMod 233693) ≠ 0 := by decide
theorem hpExp233693 : ¬ 233693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 233693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp233743 : Nat.Prime 233743 := by norm_num
theorem hc1233743 : (K28Cubic.c1 : ZMod 233743) ≠ 0 := by decide
theorem hpExp233743 : ¬ 233743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 233743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp233777 : Nat.Prime 233777 := by norm_num
theorem hc1233777 : (K28Cubic.c1 : ZMod 233777) ≠ 0 := by decide
theorem hpExp233777 : ¬ 233777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 233777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp233851 : Nat.Prime 233851 := by norm_num
theorem hc1233851 : (K28Cubic.c1 : ZMod 233851) ≠ 0 := by decide
theorem hpExp233851 : ¬ 233851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 233851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp233861 : Nat.Prime 233861 := by norm_num
theorem hc1233861 : (K28Cubic.c1 : ZMod 233861) ≠ 0 := by decide
theorem hpExp233861 : ¬ 233861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 233861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp233879 : Nat.Prime 233879 := by norm_num
theorem hc1233879 : (K28Cubic.c1 : ZMod 233879) ≠ 0 := by decide
theorem hpExp233879 : ¬ 233879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 233879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp233881 : Nat.Prime 233881 := by norm_num
theorem hc1233881 : (K28Cubic.c1 : ZMod 233881) ≠ 0 := by decide
theorem hpExp233881 : ¬ 233881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 233881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp233911 : Nat.Prime 233911 := by norm_num
theorem hc1233911 : (K28Cubic.c1 : ZMod 233911) ≠ 0 := by decide
theorem hpExp233911 : ¬ 233911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 233911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp233923 : Nat.Prime 233923 := by norm_num
theorem hc1233923 : (K28Cubic.c1 : ZMod 233923) ≠ 0 := by decide
theorem hpExp233923 : ¬ 233923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 233923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp233939 : Nat.Prime 233939 := by norm_num
theorem hc1233939 : (K28Cubic.c1 : ZMod 233939) ≠ 0 := by decide
theorem hpExp233939 : ¬ 233939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 233939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp233969 : Nat.Prime 233969 := by norm_num
theorem hc1233969 : (K28Cubic.c1 : ZMod 233969) ≠ 0 := by decide
theorem hpExp233969 : ¬ 233969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 233969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp233993 : Nat.Prime 233993 := by norm_num
theorem hc1233993 : (K28Cubic.c1 : ZMod 233993) ≠ 0 := by decide
theorem hpExp233993 : ¬ 233993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 233993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp234007 : Nat.Prime 234007 := by norm_num
theorem hc1234007 : (K28Cubic.c1 : ZMod 234007) ≠ 0 := by decide
theorem hpExp234007 : ¬ 234007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 234007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp234029 : Nat.Prime 234029 := by norm_num
theorem hc1234029 : (K28Cubic.c1 : ZMod 234029) ≠ 0 := by decide
theorem hpExp234029 : ¬ 234029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 234029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp234043 : Nat.Prime 234043 := by norm_num
theorem hc1234043 : (K28Cubic.c1 : ZMod 234043) ≠ 0 := by decide
theorem hpExp234043 : ¬ 234043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 234043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp234067 : Nat.Prime 234067 := by norm_num
theorem hc1234067 : (K28Cubic.c1 : ZMod 234067) ≠ 0 := by decide
theorem hpExp234067 : ¬ 234067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 234067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp234083 : Nat.Prime 234083 := by norm_num
theorem hc1234083 : (K28Cubic.c1 : ZMod 234083) ≠ 0 := by decide
theorem hpExp234083 : ¬ 234083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 234083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp234089 : Nat.Prime 234089 := by norm_num
theorem hc1234089 : (K28Cubic.c1 : ZMod 234089) ≠ 0 := by decide
theorem hpExp234089 : ¬ 234089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 234089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp234103 : Nat.Prime 234103 := by norm_num
theorem hc1234103 : (K28Cubic.c1 : ZMod 234103) ≠ 0 := by decide
theorem hpExp234103 : ¬ 234103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 234103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp234121 : Nat.Prime 234121 := by norm_num
theorem hc1234121 : (K28Cubic.c1 : ZMod 234121) ≠ 0 := by decide
theorem hpExp234121 : ¬ 234121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 234121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp234131 : Nat.Prime 234131 := by norm_num
theorem hc1234131 : (K28Cubic.c1 : ZMod 234131) ≠ 0 := by decide
theorem hpExp234131 : ¬ 234131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 234131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block20480

/-- Raw-root certificates 20480 through 20735; original columns are stored explicitly. -/
def cert20480 : Fin 256 → RootCert := ![
  { original := ⟨20497, by norm_num⟩, p := 230719, hp := Block20480.hp230719, r := 229379, t := 225893, hrt := by decide, hc1 := Block20480.hc1230719, hpExp := Block20480.hpExp230719, ht := by decide },
  { original := ⟨20498, by norm_num⟩, p := 230767, hp := Block20480.hp230767, r := 81372, t := 33436, hrt := by decide, hc1 := Block20480.hc1230767, hpExp := Block20480.hpExp230767, ht := by decide },
  { original := ⟨20499, by norm_num⟩, p := 230771, hp := Block20480.hp230771, r := 115444, t := 76539, hrt := by decide, hc1 := Block20480.hc1230771, hpExp := Block20480.hpExp230771, ht := by decide },
  { original := ⟨20500, by norm_num⟩, p := 230773, hp := Block20480.hp230773, r := 104192, t := 94855, hrt := by decide, hc1 := Block20480.hc1230773, hpExp := Block20480.hpExp230773, ht := by decide },
  { original := ⟨20501, by norm_num⟩, p := 230773, hp := Block20480.hp230773, r := 104472, t := 143361, hrt := by decide, hc1 := Block20480.hc1230773, hpExp := Block20480.hpExp230773, ht := by decide },
  { original := ⟨20502, by norm_num⟩, p := 230773, hp := Block20480.hp230773, r := 182616, t := 223330, hrt := by decide, hc1 := Block20480.hc1230773, hpExp := Block20480.hpExp230773, ht := by decide },
  { original := ⟨20503, by norm_num⟩, p := 230819, hp := Block20480.hp230819, r := 150000, t := 174816, hrt := by decide, hc1 := Block20480.hc1230819, hpExp := Block20480.hpExp230819, ht := by decide },
  { original := ⟨20504, by norm_num⟩, p := 230849, hp := Block20480.hp230849, r := 208414, t := 160976, hrt := by decide, hc1 := Block20480.hc1230849, hpExp := Block20480.hpExp230849, ht := by decide },
  { original := ⟨20505, by norm_num⟩, p := 230861, hp := Block20480.hp230861, r := 190629, t := 217531, hrt := by decide, hc1 := Block20480.hc1230861, hpExp := Block20480.hpExp230861, ht := by decide },
  { original := ⟨20506, by norm_num⟩, p := 230863, hp := Block20480.hp230863, r := 169127, t := 63112, hrt := by decide, hc1 := Block20480.hc1230863, hpExp := Block20480.hpExp230863, ht := by decide },
  { original := ⟨20507, by norm_num⟩, p := 230891, hp := Block20480.hp230891, r := 11609, t := 193979, hrt := by decide, hc1 := Block20480.hc1230891, hpExp := Block20480.hpExp230891, ht := by decide },
  { original := ⟨20508, by norm_num⟩, p := 230933, hp := Block20480.hp230933, r := 157814, t := 130078, hrt := by decide, hc1 := Block20480.hc1230933, hpExp := Block20480.hpExp230933, ht := by decide },
  { original := ⟨20509, by norm_num⟩, p := 230939, hp := Block20480.hp230939, r := 154056, t := 174221, hrt := by decide, hc1 := Block20480.hc1230939, hpExp := Block20480.hpExp230939, ht := by decide },
  { original := ⟨20510, by norm_num⟩, p := 230941, hp := Block20480.hp230941, r := 42128, t := 51027, hrt := by decide, hc1 := Block20480.hc1230941, hpExp := Block20480.hpExp230941, ht := by decide },
  { original := ⟨20511, by norm_num⟩, p := 230959, hp := Block20480.hp230959, r := 105146, t := 16372, hrt := by decide, hc1 := Block20480.hc1230959, hpExp := Block20480.hpExp230959, ht := by decide },
  { original := ⟨20512, by norm_num⟩, p := 230959, hp := Block20480.hp230959, r := 198687, t := 87075, hrt := by decide, hc1 := Block20480.hc1230959, hpExp := Block20480.hpExp230959, ht := by decide },
  { original := ⟨20513, by norm_num⟩, p := 230959, hp := Block20480.hp230959, r := 219598, t := 127512, hrt := by decide, hc1 := Block20480.hc1230959, hpExp := Block20480.hpExp230959, ht := by decide },
  { original := ⟨20514, by norm_num⟩, p := 230999, hp := Block20480.hp230999, r := 7886, t := 180481, hrt := by decide, hc1 := Block20480.hc1230999, hpExp := Block20480.hpExp230999, ht := by decide },
  { original := ⟨20515, by norm_num⟩, p := 230999, hp := Block20480.hp230999, r := 36683, t := 35152, hrt := by decide, hc1 := Block20480.hc1230999, hpExp := Block20480.hpExp230999, ht := by decide },
  { original := ⟨20516, by norm_num⟩, p := 230999, hp := Block20480.hp230999, r := 131195, t := 15366, hrt := by decide, hc1 := Block20480.hc1230999, hpExp := Block20480.hpExp230999, ht := by decide },
  { original := ⟨20517, by norm_num⟩, p := 231019, hp := Block20480.hp231019, r := 63107, t := 178445, hrt := by decide, hc1 := Block20480.hc1231019, hpExp := Block20480.hpExp231019, ht := by decide },
  { original := ⟨20518, by norm_num⟩, p := 231019, hp := Block20480.hp231019, r := 89821, t := 222082, hrt := by decide, hc1 := Block20480.hc1231019, hpExp := Block20480.hpExp231019, ht := by decide },
  { original := ⟨20519, by norm_num⟩, p := 231019, hp := Block20480.hp231019, r := 94439, t := 61511, hrt := by decide, hc1 := Block20480.hc1231019, hpExp := Block20480.hpExp231019, ht := by decide },
  { original := ⟨20520, by norm_num⟩, p := 231031, hp := Block20480.hp231031, r := 178709, t := 220500, hrt := by decide, hc1 := Block20480.hc1231031, hpExp := Block20480.hpExp231031, ht := by decide },
  { original := ⟨20521, by norm_num⟩, p := 231041, hp := Block20480.hp231041, r := 188660, t := 129765, hrt := by decide, hc1 := Block20480.hc1231041, hpExp := Block20480.hpExp231041, ht := by decide },
  { original := ⟨20522, by norm_num⟩, p := 231053, hp := Block20480.hp231053, r := 102109, t := 133063, hrt := by decide, hc1 := Block20480.hc1231053, hpExp := Block20480.hpExp231053, ht := by decide },
  { original := ⟨20523, by norm_num⟩, p := 231053, hp := Block20480.hp231053, r := 158656, t := 4644, hrt := by decide, hc1 := Block20480.hc1231053, hpExp := Block20480.hpExp231053, ht := by decide },
  { original := ⟨20524, by norm_num⟩, p := 231053, hp := Block20480.hp231053, r := 224776, t := 93346, hrt := by decide, hc1 := Block20480.hc1231053, hpExp := Block20480.hpExp231053, ht := by decide },
  { original := ⟨20525, by norm_num⟩, p := 231067, hp := Block20480.hp231067, r := 136199, t := 53585, hrt := by decide, hc1 := Block20480.hc1231067, hpExp := Block20480.hpExp231067, ht := by decide },
  { original := ⟨20526, by norm_num⟩, p := 231079, hp := Block20480.hp231079, r := 15382, t := 90646, hrt := by decide, hc1 := Block20480.hc1231079, hpExp := Block20480.hpExp231079, ht := by decide },
  { original := ⟨20527, by norm_num⟩, p := 231107, hp := Block20480.hp231107, r := 154695, t := 206084, hrt := by decide, hc1 := Block20480.hc1231107, hpExp := Block20480.hpExp231107, ht := by decide },
  { original := ⟨20528, by norm_num⟩, p := 231169, hp := Block20480.hp231169, r := 93350, t := 36053, hrt := by decide, hc1 := Block20480.hc1231169, hpExp := Block20480.hpExp231169, ht := by decide },
  { original := ⟨20529, by norm_num⟩, p := 231241, hp := Block20480.hp231241, r := 74647, t := 71405, hrt := by decide, hc1 := Block20480.hc1231241, hpExp := Block20480.hpExp231241, ht := by decide },
  { original := ⟨20530, by norm_num⟩, p := 231271, hp := Block20480.hp231271, r := 47706, t := 97732, hrt := by decide, hc1 := Block20480.hc1231271, hpExp := Block20480.hpExp231271, ht := by decide },
  { original := ⟨20531, by norm_num⟩, p := 231293, hp := Block20480.hp231293, r := 114056, t := 11448, hrt := by decide, hc1 := Block20480.hc1231293, hpExp := Block20480.hpExp231293, ht := by decide },
  { original := ⟨20532, by norm_num⟩, p := 231299, hp := Block20480.hp231299, r := 12867, t := 187735, hrt := by decide, hc1 := Block20480.hc1231299, hpExp := Block20480.hpExp231299, ht := by decide },
  { original := ⟨20533, by norm_num⟩, p := 231299, hp := Block20480.hp231299, r := 23004, t := 221043, hrt := by decide, hc1 := Block20480.hc1231299, hpExp := Block20480.hpExp231299, ht := by decide },
  { original := ⟨20534, by norm_num⟩, p := 231299, hp := Block20480.hp231299, r := 104281, t := 53820, hrt := by decide, hc1 := Block20480.hc1231299, hpExp := Block20480.hpExp231299, ht := by decide },
  { original := ⟨20535, by norm_num⟩, p := 231331, hp := Block20480.hp231331, r := 94141, t := 35282, hrt := by decide, hc1 := Block20480.hc1231331, hpExp := Block20480.hpExp231331, ht := by decide },
  { original := ⟨20536, by norm_num⟩, p := 231347, hp := Block20480.hp231347, r := 131422, t := 158429, hrt := by decide, hc1 := Block20480.hc1231347, hpExp := Block20480.hpExp231347, ht := by decide },
  { original := ⟨20537, by norm_num⟩, p := 231349, hp := Block20480.hp231349, r := 131747, t := 229672, hrt := by decide, hc1 := Block20480.hc1231349, hpExp := Block20480.hpExp231349, ht := by decide },
  { original := ⟨20538, by norm_num⟩, p := 231359, hp := Block20480.hp231359, r := 217002, t := 173418, hrt := by decide, hc1 := Block20480.hc1231359, hpExp := Block20480.hpExp231359, ht := by decide },
  { original := ⟨20539, by norm_num⟩, p := 231367, hp := Block20480.hp231367, r := 73010, t := 200996, hrt := by decide, hc1 := Block20480.hc1231367, hpExp := Block20480.hpExp231367, ht := by decide },
  { original := ⟨20540, by norm_num⟩, p := 231367, hp := Block20480.hp231367, r := 89376, t := 46351, hrt := by decide, hc1 := Block20480.hc1231367, hpExp := Block20480.hpExp231367, ht := by decide },
  { original := ⟨20541, by norm_num⟩, p := 231367, hp := Block20480.hp231367, r := 156254, t := 215387, hrt := by decide, hc1 := Block20480.hc1231367, hpExp := Block20480.hpExp231367, ht := by decide },
  { original := ⟨20542, by norm_num⟩, p := 231379, hp := Block20480.hp231379, r := 125893, t := 199519, hrt := by decide, hc1 := Block20480.hc1231379, hpExp := Block20480.hpExp231379, ht := by decide },
  { original := ⟨20543, by norm_num⟩, p := 231419, hp := Block20480.hp231419, r := 114463, t := 75339, hrt := by decide, hc1 := Block20480.hc1231419, hpExp := Block20480.hpExp231419, ht := by decide },
  { original := ⟨20544, by norm_num⟩, p := 231431, hp := Block20480.hp231431, r := 99266, t := 147898, hrt := by decide, hc1 := Block20480.hc1231431, hpExp := Block20480.hpExp231431, ht := by decide },
  { original := ⟨20545, by norm_num⟩, p := 231433, hp := Block20480.hp231433, r := 210329, t := 53603, hrt := by decide, hc1 := Block20480.hc1231433, hpExp := Block20480.hpExp231433, ht := by decide },
  { original := ⟨20546, by norm_num⟩, p := 231443, hp := Block20480.hp231443, r := 218303, t := 48923, hrt := by decide, hc1 := Block20480.hc1231443, hpExp := Block20480.hpExp231443, ht := by decide },
  { original := ⟨20547, by norm_num⟩, p := 231461, hp := Block20480.hp231461, r := 117040, t := 23464, hrt := by decide, hc1 := Block20480.hc1231461, hpExp := Block20480.hpExp231461, ht := by decide },
  { original := ⟨20548, by norm_num⟩, p := 231461, hp := Block20480.hp231461, r := 148964, t := 106763, hrt := by decide, hc1 := Block20480.hc1231461, hpExp := Block20480.hpExp231461, ht := by decide },
  { original := ⟨20549, by norm_num⟩, p := 231461, hp := Block20480.hp231461, r := 203405, t := 101234, hrt := by decide, hc1 := Block20480.hc1231461, hpExp := Block20480.hpExp231461, ht := by decide },
  { original := ⟨20550, by norm_num⟩, p := 231463, hp := Block20480.hp231463, r := 185766, t := 209151, hrt := by decide, hc1 := Block20480.hc1231463, hpExp := Block20480.hpExp231463, ht := by decide },
  { original := ⟨20551, by norm_num⟩, p := 231479, hp := Block20480.hp231479, r := 143558, t := 129137, hrt := by decide, hc1 := Block20480.hc1231479, hpExp := Block20480.hpExp231479, ht := by decide },
  { original := ⟨20552, by norm_num⟩, p := 231479, hp := Block20480.hp231479, r := 170477, t := 221895, hrt := by decide, hc1 := Block20480.hc1231479, hpExp := Block20480.hpExp231479, ht := by decide },
  { original := ⟨20553, by norm_num⟩, p := 231479, hp := Block20480.hp231479, r := 196851, t := 111926, hrt := by decide, hc1 := Block20480.hc1231479, hpExp := Block20480.hpExp231479, ht := by decide },
  { original := ⟨20554, by norm_num⟩, p := 231481, hp := Block20480.hp231481, r := 128807, t := 9694, hrt := by decide, hc1 := Block20480.hc1231481, hpExp := Block20480.hpExp231481, ht := by decide },
  { original := ⟨20555, by norm_num⟩, p := 231503, hp := Block20480.hp231503, r := 58125, t := 107538, hrt := by decide, hc1 := Block20480.hc1231503, hpExp := Block20480.hpExp231503, ht := by decide },
  { original := ⟨20556, by norm_num⟩, p := 231529, hp := Block20480.hp231529, r := 107630, t := 95407, hrt := by decide, hc1 := Block20480.hc1231529, hpExp := Block20480.hpExp231529, ht := by decide },
  { original := ⟨20557, by norm_num⟩, p := 231529, hp := Block20480.hp231529, r := 152924, t := 98549, hrt := by decide, hc1 := Block20480.hc1231529, hpExp := Block20480.hpExp231529, ht := by decide },
  { original := ⟨20558, by norm_num⟩, p := 231529, hp := Block20480.hp231529, r := 156702, t := 37573, hrt := by decide, hc1 := Block20480.hc1231529, hpExp := Block20480.hpExp231529, ht := by decide },
  { original := ⟨20559, by norm_num⟩, p := 231533, hp := Block20480.hp231533, r := 111574, t := 221655, hrt := by decide, hc1 := Block20480.hc1231533, hpExp := Block20480.hpExp231533, ht := by decide },
  { original := ⟨20560, by norm_num⟩, p := 231547, hp := Block20480.hp231547, r := 21630, t := 155999, hrt := by decide, hc1 := Block20480.hc1231547, hpExp := Block20480.hpExp231547, ht := by decide },
  { original := ⟨20561, by norm_num⟩, p := 231547, hp := Block20480.hp231547, r := 67714, t := 77007, hrt := by decide, hc1 := Block20480.hc1231547, hpExp := Block20480.hpExp231547, ht := by decide },
  { original := ⟨20562, by norm_num⟩, p := 231547, hp := Block20480.hp231547, r := 75197, t := 230088, hrt := by decide, hc1 := Block20480.hc1231547, hpExp := Block20480.hpExp231547, ht := by decide },
  { original := ⟨20563, by norm_num⟩, p := 231551, hp := Block20480.hp231551, r := 93590, t := 29418, hrt := by decide, hc1 := Block20480.hc1231551, hpExp := Block20480.hpExp231551, ht := by decide },
  { original := ⟨20564, by norm_num⟩, p := 231559, hp := Block20480.hp231559, r := 223338, t := 124837, hrt := by decide, hc1 := Block20480.hc1231559, hpExp := Block20480.hpExp231559, ht := by decide },
  { original := ⟨20565, by norm_num⟩, p := 231589, hp := Block20480.hp231589, r := 9368, t := 136121, hrt := by decide, hc1 := Block20480.hc1231589, hpExp := Block20480.hpExp231589, ht := by decide },
  { original := ⟨20566, by norm_num⟩, p := 231599, hp := Block20480.hp231599, r := 97337, t := 170239, hrt := by decide, hc1 := Block20480.hc1231599, hpExp := Block20480.hpExp231599, ht := by decide },
  { original := ⟨20567, by norm_num⟩, p := 231611, hp := Block20480.hp231611, r := 138195, t := 73668, hrt := by decide, hc1 := Block20480.hc1231611, hpExp := Block20480.hpExp231611, ht := by decide },
  { original := ⟨20568, by norm_num⟩, p := 231613, hp := Block20480.hp231613, r := 194219, t := 139905, hrt := by decide, hc1 := Block20480.hc1231613, hpExp := Block20480.hpExp231613, ht := by decide },
  { original := ⟨20569, by norm_num⟩, p := 231631, hp := Block20480.hp231631, r := 158480, t := 75232, hrt := by decide, hc1 := Block20480.hc1231631, hpExp := Block20480.hpExp231631, ht := by decide },
  { original := ⟨20570, by norm_num⟩, p := 231643, hp := Block20480.hp231643, r := 140029, t := 155570, hrt := by decide, hc1 := Block20480.hc1231643, hpExp := Block20480.hpExp231643, ht := by decide },
  { original := ⟨20571, by norm_num⟩, p := 231709, hp := Block20480.hp231709, r := 179422, t := 50611, hrt := by decide, hc1 := Block20480.hc1231709, hpExp := Block20480.hpExp231709, ht := by decide },
  { original := ⟨20572, by norm_num⟩, p := 231779, hp := Block20480.hp231779, r := 103751, t := 205611, hrt := by decide, hc1 := Block20480.hc1231779, hpExp := Block20480.hpExp231779, ht := by decide },
  { original := ⟨20573, by norm_num⟩, p := 231779, hp := Block20480.hp231779, r := 182309, t := 31321, hrt := by decide, hc1 := Block20480.hc1231779, hpExp := Block20480.hpExp231779, ht := by decide },
  { original := ⟨20574, by norm_num⟩, p := 231779, hp := Block20480.hp231779, r := 188698, t := 226626, hrt := by decide, hc1 := Block20480.hc1231779, hpExp := Block20480.hpExp231779, ht := by decide },
  { original := ⟨20575, by norm_num⟩, p := 231799, hp := Block20480.hp231799, r := 108695, t := 23416, hrt := by decide, hc1 := Block20480.hc1231799, hpExp := Block20480.hpExp231799, ht := by decide },
  { original := ⟨20576, by norm_num⟩, p := 231809, hp := Block20480.hp231809, r := 190779, t := 169696, hrt := by decide, hc1 := Block20480.hc1231809, hpExp := Block20480.hpExp231809, ht := by decide },
  { original := ⟨20577, by norm_num⟩, p := 231821, hp := Block20480.hp231821, r := 207741, t := 165250, hrt := by decide, hc1 := Block20480.hc1231821, hpExp := Block20480.hpExp231821, ht := by decide },
  { original := ⟨20578, by norm_num⟩, p := 231823, hp := Block20480.hp231823, r := 83178, t := 139779, hrt := by decide, hc1 := Block20480.hc1231823, hpExp := Block20480.hpExp231823, ht := by decide },
  { original := ⟨20579, by norm_num⟩, p := 231823, hp := Block20480.hp231823, r := 127627, t := 177640, hrt := by decide, hc1 := Block20480.hc1231823, hpExp := Block20480.hpExp231823, ht := by decide },
  { original := ⟨20580, by norm_num⟩, p := 231823, hp := Block20480.hp231823, r := 211016, t := 146227, hrt := by decide, hc1 := Block20480.hc1231823, hpExp := Block20480.hpExp231823, ht := by decide },
  { original := ⟨20581, by norm_num⟩, p := 231827, hp := Block20480.hp231827, r := 214066, t := 71774, hrt := by decide, hc1 := Block20480.hc1231827, hpExp := Block20480.hpExp231827, ht := by decide },
  { original := ⟨20582, by norm_num⟩, p := 231859, hp := Block20480.hp231859, r := 167893, t := 169334, hrt := by decide, hc1 := Block20480.hc1231859, hpExp := Block20480.hpExp231859, ht := by decide },
  { original := ⟨20583, by norm_num⟩, p := 231893, hp := Block20480.hp231893, r := 117687, t := 141501, hrt := by decide, hc1 := Block20480.hc1231893, hpExp := Block20480.hpExp231893, ht := by decide },
  { original := ⟨20584, by norm_num⟩, p := 231923, hp := Block20480.hp231923, r := 85278, t := 183167, hrt := by decide, hc1 := Block20480.hc1231923, hpExp := Block20480.hpExp231923, ht := by decide },
  { original := ⟨20585, by norm_num⟩, p := 231947, hp := Block20480.hp231947, r := 183073, t := 48643, hrt := by decide, hc1 := Block20480.hc1231947, hpExp := Block20480.hpExp231947, ht := by decide },
  { original := ⟨20586, by norm_num⟩, p := 231961, hp := Block20480.hp231961, r := 32495, t := 162260, hrt := by decide, hc1 := Block20480.hc1231961, hpExp := Block20480.hpExp231961, ht := by decide },
  { original := ⟨20587, by norm_num⟩, p := 232003, hp := Block20480.hp232003, r := 25785, t := 98003, hrt := by decide, hc1 := Block20480.hc1232003, hpExp := Block20480.hpExp232003, ht := by decide },
  { original := ⟨20588, by norm_num⟩, p := 232007, hp := Block20480.hp232007, r := 203909, t := 64948, hrt := by decide, hc1 := Block20480.hc1232007, hpExp := Block20480.hpExp232007, ht := by decide },
  { original := ⟨20589, by norm_num⟩, p := 232049, hp := Block20480.hp232049, r := 93037, t := 138846, hrt := by decide, hc1 := Block20480.hc1232049, hpExp := Block20480.hpExp232049, ht := by decide },
  { original := ⟨20590, by norm_num⟩, p := 232051, hp := Block20480.hp232051, r := 189619, t := 176719, hrt := by decide, hc1 := Block20480.hc1232051, hpExp := Block20480.hpExp232051, ht := by decide },
  { original := ⟨20591, by norm_num⟩, p := 232073, hp := Block20480.hp232073, r := 176715, t := 13698, hrt := by decide, hc1 := Block20480.hc1232073, hpExp := Block20480.hpExp232073, ht := by decide },
  { original := ⟨20592, by norm_num⟩, p := 232079, hp := Block20480.hp232079, r := 69258, t := 126450, hrt := by decide, hc1 := Block20480.hc1232079, hpExp := Block20480.hpExp232079, ht := by decide },
  { original := ⟨20593, by norm_num⟩, p := 232081, hp := Block20480.hp232081, r := 164397, t := 186452, hrt := by decide, hc1 := Block20480.hc1232081, hpExp := Block20480.hpExp232081, ht := by decide },
  { original := ⟨20594, by norm_num⟩, p := 232109, hp := Block20480.hp232109, r := 66922, t := 143021, hrt := by decide, hc1 := Block20480.hc1232109, hpExp := Block20480.hpExp232109, ht := by decide },
  { original := ⟨20595, by norm_num⟩, p := 232117, hp := Block20480.hp232117, r := 1441, t := 139255, hrt := by decide, hc1 := Block20480.hc1232117, hpExp := Block20480.hpExp232117, ht := by decide },
  { original := ⟨20596, by norm_num⟩, p := 232117, hp := Block20480.hp232117, r := 4706, t := 72330, hrt := by decide, hc1 := Block20480.hc1232117, hpExp := Block20480.hpExp232117, ht := by decide },
  { original := ⟨20597, by norm_num⟩, p := 232117, hp := Block20480.hp232117, r := 150960, t := 20532, hrt := by decide, hc1 := Block20480.hc1232117, hpExp := Block20480.hpExp232117, ht := by decide },
  { original := ⟨20598, by norm_num⟩, p := 232129, hp := Block20480.hp232129, r := 212184, t := 27256, hrt := by decide, hc1 := Block20480.hc1232129, hpExp := Block20480.hpExp232129, ht := by decide },
  { original := ⟨20599, by norm_num⟩, p := 232153, hp := Block20480.hp232153, r := 41493, t := 72495, hrt := by decide, hc1 := Block20480.hc1232153, hpExp := Block20480.hpExp232153, ht := by decide },
  { original := ⟨20600, by norm_num⟩, p := 232171, hp := Block20480.hp232171, r := 122610, t := 157854, hrt := by decide, hc1 := Block20480.hc1232171, hpExp := Block20480.hpExp232171, ht := by decide },
  { original := ⟨20601, by norm_num⟩, p := 232187, hp := Block20480.hp232187, r := 58828, t := 55970, hrt := by decide, hc1 := Block20480.hc1232187, hpExp := Block20480.hpExp232187, ht := by decide },
  { original := ⟨20602, by norm_num⟩, p := 232187, hp := Block20480.hp232187, r := 96143, t := 114242, hrt := by decide, hc1 := Block20480.hc1232187, hpExp := Block20480.hpExp232187, ht := by decide },
  { original := ⟨20603, by norm_num⟩, p := 232187, hp := Block20480.hp232187, r := 146775, t := 61975, hrt := by decide, hc1 := Block20480.hc1232187, hpExp := Block20480.hpExp232187, ht := by decide },
  { original := ⟨20604, by norm_num⟩, p := 232189, hp := Block20480.hp232189, r := 177463, t := 99484, hrt := by decide, hc1 := Block20480.hc1232189, hpExp := Block20480.hpExp232189, ht := by decide },
  { original := ⟨20605, by norm_num⟩, p := 232207, hp := Block20480.hp232207, r := 224222, t := 123242, hrt := by decide, hc1 := Block20480.hc1232207, hpExp := Block20480.hpExp232207, ht := by decide },
  { original := ⟨20606, by norm_num⟩, p := 232217, hp := Block20480.hp232217, r := 228438, t := 107226, hrt := by decide, hc1 := Block20480.hc1232217, hpExp := Block20480.hpExp232217, ht := by decide },
  { original := ⟨20607, by norm_num⟩, p := 232259, hp := Block20480.hp232259, r := 101098, t := 232048, hrt := by decide, hc1 := Block20480.hc1232259, hpExp := Block20480.hpExp232259, ht := by decide },
  { original := ⟨20608, by norm_num⟩, p := 232259, hp := Block20480.hp232259, r := 154148, t := 24798, hrt := by decide, hc1 := Block20480.hc1232259, hpExp := Block20480.hpExp232259, ht := by decide },
  { original := ⟨20609, by norm_num⟩, p := 232259, hp := Block20480.hp232259, r := 223383, t := 207672, hrt := by decide, hc1 := Block20480.hc1232259, hpExp := Block20480.hpExp232259, ht := by decide },
  { original := ⟨20610, by norm_num⟩, p := 232303, hp := Block20480.hp232303, r := 161924, t := 197700, hrt := by decide, hc1 := Block20480.hc1232303, hpExp := Block20480.hpExp232303, ht := by decide },
  { original := ⟨20611, by norm_num⟩, p := 232307, hp := Block20480.hp232307, r := 147194, t := 85005, hrt := by decide, hc1 := Block20480.hc1232307, hpExp := Block20480.hpExp232307, ht := by decide },
  { original := ⟨20612, by norm_num⟩, p := 232333, hp := Block20480.hp232333, r := 9752, t := 179584, hrt := by decide, hc1 := Block20480.hc1232333, hpExp := Block20480.hpExp232333, ht := by decide },
  { original := ⟨20613, by norm_num⟩, p := 232357, hp := Block20480.hp232357, r := 140388, t := 46848, hrt := by decide, hc1 := Block20480.hc1232357, hpExp := Block20480.hpExp232357, ht := by decide },
  { original := ⟨20614, by norm_num⟩, p := 232363, hp := Block20480.hp232363, r := 26992, t := 35156, hrt := by decide, hc1 := Block20480.hc1232363, hpExp := Block20480.hpExp232363, ht := by decide },
  { original := ⟨20615, by norm_num⟩, p := 232367, hp := Block20480.hp232367, r := 14753, t := 115091, hrt := by decide, hc1 := Block20480.hc1232367, hpExp := Block20480.hpExp232367, ht := by decide },
  { original := ⟨20616, by norm_num⟩, p := 232409, hp := Block20480.hp232409, r := 207069, t := 137704, hrt := by decide, hc1 := Block20480.hc1232409, hpExp := Block20480.hpExp232409, ht := by decide },
  { original := ⟨20617, by norm_num⟩, p := 232411, hp := Block20480.hp232411, r := 42578, t := 147397, hrt := by decide, hc1 := Block20480.hc1232411, hpExp := Block20480.hpExp232411, ht := by decide },
  { original := ⟨20618, by norm_num⟩, p := 232417, hp := Block20480.hp232417, r := 121391, t := 34969, hrt := by decide, hc1 := Block20480.hc1232417, hpExp := Block20480.hpExp232417, ht := by decide },
  { original := ⟨20619, by norm_num⟩, p := 232439, hp := Block20480.hp232439, r := 40686, t := 55361, hrt := by decide, hc1 := Block20480.hc1232439, hpExp := Block20480.hpExp232439, ht := by decide },
  { original := ⟨20620, by norm_num⟩, p := 232439, hp := Block20480.hp232439, r := 63420, t := 67805, hrt := by decide, hc1 := Block20480.hc1232439, hpExp := Block20480.hpExp232439, ht := by decide },
  { original := ⟨20621, by norm_num⟩, p := 232439, hp := Block20480.hp232439, r := 132902, t := 109273, hrt := by decide, hc1 := Block20480.hc1232439, hpExp := Block20480.hpExp232439, ht := by decide },
  { original := ⟨20622, by norm_num⟩, p := 232457, hp := Block20480.hp232457, r := 39913, t := 103520, hrt := by decide, hc1 := Block20480.hc1232457, hpExp := Block20480.hpExp232457, ht := by decide },
  { original := ⟨20623, by norm_num⟩, p := 232457, hp := Block20480.hp232457, r := 168172, t := 230414, hrt := by decide, hc1 := Block20480.hc1232457, hpExp := Block20480.hpExp232457, ht := by decide },
  { original := ⟨20624, by norm_num⟩, p := 232457, hp := Block20480.hp232457, r := 212491, t := 130980, hrt := by decide, hc1 := Block20480.hc1232457, hpExp := Block20480.hpExp232457, ht := by decide },
  { original := ⟨20625, by norm_num⟩, p := 232459, hp := Block20480.hp232459, r := 78109, t := 80705, hrt := by decide, hc1 := Block20480.hc1232459, hpExp := Block20480.hpExp232459, ht := by decide },
  { original := ⟨20626, by norm_num⟩, p := 232487, hp := Block20480.hp232487, r := 99811, t := 75531, hrt := by decide, hc1 := Block20480.hc1232487, hpExp := Block20480.hpExp232487, ht := by decide },
  { original := ⟨20627, by norm_num⟩, p := 232487, hp := Block20480.hp232487, r := 159582, t := 65430, hrt := by decide, hc1 := Block20480.hc1232487, hpExp := Block20480.hpExp232487, ht := by decide },
  { original := ⟨20628, by norm_num⟩, p := 232487, hp := Block20480.hp232487, r := 230239, t := 91526, hrt := by decide, hc1 := Block20480.hc1232487, hpExp := Block20480.hpExp232487, ht := by decide },
  { original := ⟨20629, by norm_num⟩, p := 232499, hp := Block20480.hp232499, r := 137409, t := 206979, hrt := by decide, hc1 := Block20480.hc1232499, hpExp := Block20480.hpExp232499, ht := by decide },
  { original := ⟨20630, by norm_num⟩, p := 232513, hp := Block20480.hp232513, r := 78356, t := 119989, hrt := by decide, hc1 := Block20480.hc1232513, hpExp := Block20480.hpExp232513, ht := by decide },
  { original := ⟨20631, by norm_num⟩, p := 232513, hp := Block20480.hp232513, r := 82483, t := 216621, hrt := by decide, hc1 := Block20480.hc1232513, hpExp := Block20480.hpExp232513, ht := by decide },
  { original := ⟨20632, by norm_num⟩, p := 232513, hp := Block20480.hp232513, r := 97395, t := 128416, hrt := by decide, hc1 := Block20480.hc1232513, hpExp := Block20480.hpExp232513, ht := by decide },
  { original := ⟨20633, by norm_num⟩, p := 232523, hp := Block20480.hp232523, r := 20697, t := 33764, hrt := by decide, hc1 := Block20480.hc1232523, hpExp := Block20480.hpExp232523, ht := by decide },
  { original := ⟨20634, by norm_num⟩, p := 232523, hp := Block20480.hp232523, r := 103598, t := 120522, hrt := by decide, hc1 := Block20480.hc1232523, hpExp := Block20480.hpExp232523, ht := by decide },
  { original := ⟨20635, by norm_num⟩, p := 232523, hp := Block20480.hp232523, r := 148799, t := 78237, hrt := by decide, hc1 := Block20480.hc1232523, hpExp := Block20480.hpExp232523, ht := by decide },
  { original := ⟨20636, by norm_num⟩, p := 232567, hp := Block20480.hp232567, r := 62501, t := 145323, hrt := by decide, hc1 := Block20480.hc1232567, hpExp := Block20480.hpExp232567, ht := by decide },
  { original := ⟨20637, by norm_num⟩, p := 232571, hp := Block20480.hp232571, r := 119202, t := 162522, hrt := by decide, hc1 := Block20480.hc1232571, hpExp := Block20480.hpExp232571, ht := by decide },
  { original := ⟨20638, by norm_num⟩, p := 232621, hp := Block20480.hp232621, r := 63335, t := 67268, hrt := by decide, hc1 := Block20480.hc1232621, hpExp := Block20480.hpExp232621, ht := by decide },
  { original := ⟨20639, by norm_num⟩, p := 232633, hp := Block20480.hp232633, r := 27773, t := 22337, hrt := by decide, hc1 := Block20480.hc1232633, hpExp := Block20480.hpExp232633, ht := by decide },
  { original := ⟨20640, by norm_num⟩, p := 232669, hp := Block20480.hp232669, r := 176862, t := 121710, hrt := by decide, hc1 := Block20480.hc1232669, hpExp := Block20480.hpExp232669, ht := by decide },
  { original := ⟨20641, by norm_num⟩, p := 232699, hp := Block20480.hp232699, r := 159516, t := 131132, hrt := by decide, hc1 := Block20480.hc1232699, hpExp := Block20480.hpExp232699, ht := by decide },
  { original := ⟨20642, by norm_num⟩, p := 232709, hp := Block20480.hp232709, r := 16732, t := 148836, hrt := by decide, hc1 := Block20480.hc1232709, hpExp := Block20480.hpExp232709, ht := by decide },
  { original := ⟨20643, by norm_num⟩, p := 232709, hp := Block20480.hp232709, r := 75789, t := 157336, hrt := by decide, hc1 := Block20480.hc1232709, hpExp := Block20480.hpExp232709, ht := by decide },
  { original := ⟨20644, by norm_num⟩, p := 232709, hp := Block20480.hp232709, r := 200486, t := 159246, hrt := by decide, hc1 := Block20480.hc1232709, hpExp := Block20480.hpExp232709, ht := by decide },
  { original := ⟨20645, by norm_num⟩, p := 232711, hp := Block20480.hp232711, r := 190925, t := 145355, hrt := by decide, hc1 := Block20480.hc1232711, hpExp := Block20480.hpExp232711, ht := by decide },
  { original := ⟨20646, by norm_num⟩, p := 232751, hp := Block20480.hp232751, r := 40205, t := 97914, hrt := by decide, hc1 := Block20480.hc1232751, hpExp := Block20480.hpExp232751, ht := by decide },
  { original := ⟨20647, by norm_num⟩, p := 232753, hp := Block20480.hp232753, r := 169534, t := 111408, hrt := by decide, hc1 := Block20480.hc1232753, hpExp := Block20480.hpExp232753, ht := by decide },
  { original := ⟨20648, by norm_num⟩, p := 232777, hp := Block20480.hp232777, r := 115572, t := 49657, hrt := by decide, hc1 := Block20480.hc1232777, hpExp := Block20480.hpExp232777, ht := by decide },
  { original := ⟨20649, by norm_num⟩, p := 232801, hp := Block20480.hp232801, r := 9924, t := 170568, hrt := by decide, hc1 := Block20480.hc1232801, hpExp := Block20480.hpExp232801, ht := by decide },
  { original := ⟨20650, by norm_num⟩, p := 232801, hp := Block20480.hp232801, r := 32225, t := 215097, hrt := by decide, hc1 := Block20480.hc1232801, hpExp := Block20480.hpExp232801, ht := by decide },
  { original := ⟨20651, by norm_num⟩, p := 232801, hp := Block20480.hp232801, r := 119646, t := 79937, hrt := by decide, hc1 := Block20480.hc1232801, hpExp := Block20480.hpExp232801, ht := by decide },
  { original := ⟨20652, by norm_num⟩, p := 232811, hp := Block20480.hp232811, r := 176671, t := 228569, hrt := by decide, hc1 := Block20480.hc1232811, hpExp := Block20480.hpExp232811, ht := by decide },
  { original := ⟨20653, by norm_num⟩, p := 232819, hp := Block20480.hp232819, r := 204485, t := 126491, hrt := by decide, hc1 := Block20480.hc1232819, hpExp := Block20480.hpExp232819, ht := by decide },
  { original := ⟨20654, by norm_num⟩, p := 232823, hp := Block20480.hp232823, r := 101597, t := 129832, hrt := by decide, hc1 := Block20480.hc1232823, hpExp := Block20480.hpExp232823, ht := by decide },
  { original := ⟨20655, by norm_num⟩, p := 232847, hp := Block20480.hp232847, r := 125801, t := 148273, hrt := by decide, hc1 := Block20480.hc1232847, hpExp := Block20480.hpExp232847, ht := by decide },
  { original := ⟨20656, by norm_num⟩, p := 232861, hp := Block20480.hp232861, r := 72178, t := 48272, hrt := by decide, hc1 := Block20480.hc1232861, hpExp := Block20480.hpExp232861, ht := by decide },
  { original := ⟨20657, by norm_num⟩, p := 232877, hp := Block20480.hp232877, r := 168730, t := 112835, hrt := by decide, hc1 := Block20480.hc1232877, hpExp := Block20480.hpExp232877, ht := by decide },
  { original := ⟨20658, by norm_num⟩, p := 232891, hp := Block20480.hp232891, r := 132256, t := 101112, hrt := by decide, hc1 := Block20480.hc1232891, hpExp := Block20480.hpExp232891, ht := by decide },
  { original := ⟨20659, by norm_num⟩, p := 232907, hp := Block20480.hp232907, r := 186307, t := 57986, hrt := by decide, hc1 := Block20480.hc1232907, hpExp := Block20480.hpExp232907, ht := by decide },
  { original := ⟨20660, by norm_num⟩, p := 232919, hp := Block20480.hp232919, r := 28649, t := 49727, hrt := by decide, hc1 := Block20480.hc1232919, hpExp := Block20480.hpExp232919, ht := by decide },
  { original := ⟨20661, by norm_num⟩, p := 232919, hp := Block20480.hp232919, r := 30504, t := 84105, hrt := by decide, hc1 := Block20480.hc1232919, hpExp := Block20480.hpExp232919, ht := by decide },
  { original := ⟨20662, by norm_num⟩, p := 232919, hp := Block20480.hp232919, r := 135109, t := 99087, hrt := by decide, hc1 := Block20480.hc1232919, hpExp := Block20480.hpExp232919, ht := by decide },
  { original := ⟨20663, by norm_num⟩, p := 232937, hp := Block20480.hp232937, r := 46613, t := 126933, hrt := by decide, hc1 := Block20480.hc1232937, hpExp := Block20480.hpExp232937, ht := by decide },
  { original := ⟨20664, by norm_num⟩, p := 232937, hp := Block20480.hp232937, r := 179215, t := 23995, hrt := by decide, hc1 := Block20480.hc1232937, hpExp := Block20480.hpExp232937, ht := by decide },
  { original := ⟨20665, by norm_num⟩, p := 232937, hp := Block20480.hp232937, r := 192301, t := 82009, hrt := by decide, hc1 := Block20480.hc1232937, hpExp := Block20480.hpExp232937, ht := by decide },
  { original := ⟨20666, by norm_num⟩, p := 232987, hp := Block20480.hp232987, r := 27230, t := 103833, hrt := by decide, hc1 := Block20480.hc1232987, hpExp := Block20480.hpExp232987, ht := by decide },
  { original := ⟨20667, by norm_num⟩, p := 232987, hp := Block20480.hp232987, r := 32160, t := 153198, hrt := by decide, hc1 := Block20480.hc1232987, hpExp := Block20480.hpExp232987, ht := by decide },
  { original := ⟨20668, by norm_num⟩, p := 232987, hp := Block20480.hp232987, r := 149206, t := 208943, hrt := by decide, hc1 := Block20480.hc1232987, hpExp := Block20480.hpExp232987, ht := by decide },
  { original := ⟨20669, by norm_num⟩, p := 233021, hp := Block20480.hp233021, r := 126244, t := 28664, hrt := by decide, hc1 := Block20480.hc1233021, hpExp := Block20480.hpExp233021, ht := by decide },
  { original := ⟨20670, by norm_num⟩, p := 233069, hp := Block20480.hp233069, r := 18268, t := 206243, hrt := by decide, hc1 := Block20480.hc1233069, hpExp := Block20480.hpExp233069, ht := by decide },
  { original := ⟨20671, by norm_num⟩, p := 233069, hp := Block20480.hp233069, r := 122848, t := 63938, hrt := by decide, hc1 := Block20480.hc1233069, hpExp := Block20480.hpExp233069, ht := by decide },
  { original := ⟨20672, by norm_num⟩, p := 233069, hp := Block20480.hp233069, r := 165418, t := 195957, hrt := by decide, hc1 := Block20480.hc1233069, hpExp := Block20480.hpExp233069, ht := by decide },
  { original := ⟨20673, by norm_num⟩, p := 233083, hp := Block20480.hp233083, r := 118280, t := 51018, hrt := by decide, hc1 := Block20480.hc1233083, hpExp := Block20480.hpExp233083, ht := by decide },
  { original := ⟨20674, by norm_num⟩, p := 233083, hp := Block20480.hp233083, r := 120820, t := 79210, hrt := by decide, hc1 := Block20480.hc1233083, hpExp := Block20480.hpExp233083, ht := by decide },
  { original := ⟨20675, by norm_num⟩, p := 233083, hp := Block20480.hp233083, r := 166703, t := 102855, hrt := by decide, hc1 := Block20480.hc1233083, hpExp := Block20480.hpExp233083, ht := by decide },
  { original := ⟨20676, by norm_num⟩, p := 233113, hp := Block20480.hp233113, r := 191842, t := 134757, hrt := by decide, hc1 := Block20480.hc1233113, hpExp := Block20480.hpExp233113, ht := by decide },
  { original := ⟨20677, by norm_num⟩, p := 233141, hp := Block20480.hp233141, r := 13762, t := 171686, hrt := by decide, hc1 := Block20480.hc1233141, hpExp := Block20480.hpExp233141, ht := by decide },
  { original := ⟨20678, by norm_num⟩, p := 233141, hp := Block20480.hp233141, r := 112365, t := 31103, hrt := by decide, hc1 := Block20480.hc1233141, hpExp := Block20480.hpExp233141, ht := by decide },
  { original := ⟨20679, by norm_num⟩, p := 233141, hp := Block20480.hp233141, r := 145955, t := 30352, hrt := by decide, hc1 := Block20480.hc1233141, hpExp := Block20480.hpExp233141, ht := by decide },
  { original := ⟨20680, by norm_num⟩, p := 233143, hp := Block20480.hp233143, r := 66247, t := 44773, hrt := by decide, hc1 := Block20480.hc1233143, hpExp := Block20480.hpExp233143, ht := by decide },
  { original := ⟨20681, by norm_num⟩, p := 233159, hp := Block20480.hp233159, r := 202515, t := 180511, hrt := by decide, hc1 := Block20480.hc1233159, hpExp := Block20480.hpExp233159, ht := by decide },
  { original := ⟨20682, by norm_num⟩, p := 233161, hp := Block20480.hp233161, r := 160373, t := 166332, hrt := by decide, hc1 := Block20480.hc1233161, hpExp := Block20480.hpExp233161, ht := by decide },
  { original := ⟨20683, by norm_num⟩, p := 233161, hp := Block20480.hp233161, r := 165290, t := 160511, hrt := by decide, hc1 := Block20480.hc1233161, hpExp := Block20480.hpExp233161, ht := by decide },
  { original := ⟨20684, by norm_num⟩, p := 233161, hp := Block20480.hp233161, r := 178890, t := 139479, hrt := by decide, hc1 := Block20480.hc1233161, hpExp := Block20480.hpExp233161, ht := by decide },
  { original := ⟨20685, by norm_num⟩, p := 233173, hp := Block20480.hp233173, r := 13451, t := 45193, hrt := by decide, hc1 := Block20480.hc1233173, hpExp := Block20480.hpExp233173, ht := by decide },
  { original := ⟨20686, by norm_num⟩, p := 233239, hp := Block20480.hp233239, r := 55142, t := 166921, hrt := by decide, hc1 := Block20480.hc1233239, hpExp := Block20480.hpExp233239, ht := by decide },
  { original := ⟨20687, by norm_num⟩, p := 233251, hp := Block20480.hp233251, r := 177817, t := 36259, hrt := by decide, hc1 := Block20480.hc1233251, hpExp := Block20480.hpExp233251, ht := by decide },
  { original := ⟨20688, by norm_num⟩, p := 233267, hp := Block20480.hp233267, r := 60726, t := 31076, hrt := by decide, hc1 := Block20480.hc1233267, hpExp := Block20480.hpExp233267, ht := by decide },
  { original := ⟨20689, by norm_num⟩, p := 233279, hp := Block20480.hp233279, r := 130379, t := 72564, hrt := by decide, hc1 := Block20480.hc1233279, hpExp := Block20480.hpExp233279, ht := by decide },
  { original := ⟨20690, by norm_num⟩, p := 233293, hp := Block20480.hp233293, r := 4421, t := 168929, hrt := by decide, hc1 := Block20480.hc1233293, hpExp := Block20480.hpExp233293, ht := by decide },
  { original := ⟨20691, by norm_num⟩, p := 233293, hp := Block20480.hp233293, r := 90456, t := 1222, hrt := by decide, hc1 := Block20480.hc1233293, hpExp := Block20480.hpExp233293, ht := by decide },
  { original := ⟨20692, by norm_num⟩, p := 233293, hp := Block20480.hp233293, r := 228666, t := 63142, hrt := by decide, hc1 := Block20480.hc1233293, hpExp := Block20480.hpExp233293, ht := by decide },
  { original := ⟨20693, by norm_num⟩, p := 233297, hp := Block20480.hp233297, r := 137952, t := 191943, hrt := by decide, hc1 := Block20480.hc1233297, hpExp := Block20480.hpExp233297, ht := by decide },
  { original := ⟨20694, by norm_num⟩, p := 233323, hp := Block20480.hp233323, r := 65909, t := 207659, hrt := by decide, hc1 := Block20480.hc1233323, hpExp := Block20480.hpExp233323, ht := by decide },
  { original := ⟨20695, by norm_num⟩, p := 233329, hp := Block20480.hp233329, r := 194946, t := 199525, hrt := by decide, hc1 := Block20480.hc1233329, hpExp := Block20480.hpExp233329, ht := by decide },
  { original := ⟨20696, by norm_num⟩, p := 233347, hp := Block20480.hp233347, r := 69425, t := 205329, hrt := by decide, hc1 := Block20480.hc1233347, hpExp := Block20480.hpExp233347, ht := by decide },
  { original := ⟨20697, by norm_num⟩, p := 233371, hp := Block20480.hp233371, r := 84852, t := 23451, hrt := by decide, hc1 := Block20480.hc1233371, hpExp := Block20480.hpExp233371, ht := by decide },
  { original := ⟨20698, by norm_num⟩, p := 233407, hp := Block20480.hp233407, r := 212492, t := 86604, hrt := by decide, hc1 := Block20480.hc1233407, hpExp := Block20480.hpExp233407, ht := by decide },
  { original := ⟨20699, by norm_num⟩, p := 233417, hp := Block20480.hp233417, r := 39851, t := 216348, hrt := by decide, hc1 := Block20480.hc1233417, hpExp := Block20480.hpExp233417, ht := by decide },
  { original := ⟨20700, by norm_num⟩, p := 233419, hp := Block20480.hp233419, r := 214986, t := 46936, hrt := by decide, hc1 := Block20480.hc1233419, hpExp := Block20480.hpExp233419, ht := by decide },
  { original := ⟨20701, by norm_num⟩, p := 233423, hp := Block20480.hp233423, r := 109979, t := 211939, hrt := by decide, hc1 := Block20480.hc1233423, hpExp := Block20480.hpExp233423, ht := by decide },
  { original := ⟨20702, by norm_num⟩, p := 233437, hp := Block20480.hp233437, r := 100964, t := 83618, hrt := by decide, hc1 := Block20480.hc1233437, hpExp := Block20480.hpExp233437, ht := by decide },
  { original := ⟨20703, by norm_num⟩, p := 233477, hp := Block20480.hp233477, r := 23038, t := 201383, hrt := by decide, hc1 := Block20480.hc1233477, hpExp := Block20480.hpExp233477, ht := by decide },
  { original := ⟨20704, by norm_num⟩, p := 233489, hp := Block20480.hp233489, r := 142933, t := 232307, hrt := by decide, hc1 := Block20480.hc1233489, hpExp := Block20480.hpExp233489, ht := by decide },
  { original := ⟨20705, by norm_num⟩, p := 233509, hp := Block20480.hp233509, r := 164113, t := 95607, hrt := by decide, hc1 := Block20480.hc1233509, hpExp := Block20480.hpExp233509, ht := by decide },
  { original := ⟨20706, by norm_num⟩, p := 233549, hp := Block20480.hp233549, r := 14193, t := 208947, hrt := by decide, hc1 := Block20480.hc1233549, hpExp := Block20480.hpExp233549, ht := by decide },
  { original := ⟨20707, by norm_num⟩, p := 233549, hp := Block20480.hp233549, r := 180097, t := 9298, hrt := by decide, hc1 := Block20480.hc1233549, hpExp := Block20480.hpExp233549, ht := by decide },
  { original := ⟨20708, by norm_num⟩, p := 233549, hp := Block20480.hp233549, r := 191054, t := 15304, hrt := by decide, hc1 := Block20480.hc1233549, hpExp := Block20480.hpExp233549, ht := by decide },
  { original := ⟨20709, by norm_num⟩, p := 233551, hp := Block20480.hp233551, r := 170259, t := 225305, hrt := by decide, hc1 := Block20480.hc1233551, hpExp := Block20480.hpExp233551, ht := by decide },
  { original := ⟨20710, by norm_num⟩, p := 233557, hp := Block20480.hp233557, r := 173149, t := 141622, hrt := by decide, hc1 := Block20480.hc1233557, hpExp := Block20480.hpExp233557, ht := by decide },
  { original := ⟨20711, by norm_num⟩, p := 233591, hp := Block20480.hp233591, r := 103020, t := 209039, hrt := by decide, hc1 := Block20480.hc1233591, hpExp := Block20480.hpExp233591, ht := by decide },
  { original := ⟨20712, by norm_num⟩, p := 233591, hp := Block20480.hp233591, r := 104256, t := 197794, hrt := by decide, hc1 := Block20480.hc1233591, hpExp := Block20480.hpExp233591, ht := by decide },
  { original := ⟨20713, by norm_num⟩, p := 233591, hp := Block20480.hp233591, r := 116559, t := 60349, hrt := by decide, hc1 := Block20480.hc1233591, hpExp := Block20480.hpExp233591, ht := by decide },
  { original := ⟨20714, by norm_num⟩, p := 233599, hp := Block20480.hp233599, r := 75349, t := 103348, hrt := by decide, hc1 := Block20480.hc1233599, hpExp := Block20480.hpExp233599, ht := by decide },
  { original := ⟨20715, by norm_num⟩, p := 233609, hp := Block20480.hp233609, r := 34712, t := 178732, hrt := by decide, hc1 := Block20480.hc1233609, hpExp := Block20480.hpExp233609, ht := by decide },
  { original := ⟨20716, by norm_num⟩, p := 233609, hp := Block20480.hp233609, r := 101374, t := 59882, hrt := by decide, hc1 := Block20480.hc1233609, hpExp := Block20480.hpExp233609, ht := by decide },
  { original := ⟨20717, by norm_num⟩, p := 233609, hp := Block20480.hp233609, r := 201815, t := 228604, hrt := by decide, hc1 := Block20480.hc1233609, hpExp := Block20480.hpExp233609, ht := by decide },
  { original := ⟨20718, by norm_num⟩, p := 233617, hp := Block20480.hp233617, r := 144741, t := 71073, hrt := by decide, hc1 := Block20480.hc1233617, hpExp := Block20480.hpExp233617, ht := by decide },
  { original := ⟨20719, by norm_num⟩, p := 233663, hp := Block20480.hp233663, r := 27676, t := 148365, hrt := by decide, hc1 := Block20480.hc1233663, hpExp := Block20480.hpExp233663, ht := by decide },
  { original := ⟨20720, by norm_num⟩, p := 233669, hp := Block20480.hp233669, r := 185699, t := 198878, hrt := by decide, hc1 := Block20480.hc1233669, hpExp := Block20480.hpExp233669, ht := by decide },
  { original := ⟨20721, by norm_num⟩, p := 233683, hp := Block20480.hp233683, r := 24114, t := 231878, hrt := by decide, hc1 := Block20480.hc1233683, hpExp := Block20480.hpExp233683, ht := by decide },
  { original := ⟨20722, by norm_num⟩, p := 233683, hp := Block20480.hp233683, r := 44455, t := 193438, hrt := by decide, hc1 := Block20480.hc1233683, hpExp := Block20480.hpExp233683, ht := by decide },
  { original := ⟨20723, by norm_num⟩, p := 233683, hp := Block20480.hp233683, r := 92247, t := 42050, hrt := by decide, hc1 := Block20480.hc1233683, hpExp := Block20480.hpExp233683, ht := by decide },
  { original := ⟨20724, by norm_num⟩, p := 233687, hp := Block20480.hp233687, r := 48929, t := 195704, hrt := by decide, hc1 := Block20480.hc1233687, hpExp := Block20480.hpExp233687, ht := by decide },
  { original := ⟨20725, by norm_num⟩, p := 233687, hp := Block20480.hp233687, r := 106356, t := 142831, hrt := by decide, hc1 := Block20480.hc1233687, hpExp := Block20480.hpExp233687, ht := by decide },
  { original := ⟨20726, by norm_num⟩, p := 233687, hp := Block20480.hp233687, r := 205003, t := 128839, hrt := by decide, hc1 := Block20480.hc1233687, hpExp := Block20480.hpExp233687, ht := by decide },
  { original := ⟨20727, by norm_num⟩, p := 233689, hp := Block20480.hp233689, r := 155913, t := 18711, hrt := by decide, hc1 := Block20480.hc1233689, hpExp := Block20480.hpExp233689, ht := by decide },
  { original := ⟨20728, by norm_num⟩, p := 233693, hp := Block20480.hp233693, r := 70291, t := 159884, hrt := by decide, hc1 := Block20480.hc1233693, hpExp := Block20480.hpExp233693, ht := by decide },
  { original := ⟨20729, by norm_num⟩, p := 233743, hp := Block20480.hp233743, r := 118349, t := 170721, hrt := by decide, hc1 := Block20480.hc1233743, hpExp := Block20480.hpExp233743, ht := by decide },
  { original := ⟨20730, by norm_num⟩, p := 233777, hp := Block20480.hp233777, r := 164280, t := 12597, hrt := by decide, hc1 := Block20480.hc1233777, hpExp := Block20480.hpExp233777, ht := by decide },
  { original := ⟨20731, by norm_num⟩, p := 233851, hp := Block20480.hp233851, r := 114215, t := 125647, hrt := by decide, hc1 := Block20480.hc1233851, hpExp := Block20480.hpExp233851, ht := by decide },
  { original := ⟨20732, by norm_num⟩, p := 233861, hp := Block20480.hp233861, r := 98680, t := 5513, hrt := by decide, hc1 := Block20480.hc1233861, hpExp := Block20480.hpExp233861, ht := by decide },
  { original := ⟨20733, by norm_num⟩, p := 233879, hp := Block20480.hp233879, r := 53320, t := 214563, hrt := by decide, hc1 := Block20480.hc1233879, hpExp := Block20480.hpExp233879, ht := by decide },
  { original := ⟨20734, by norm_num⟩, p := 233881, hp := Block20480.hp233881, r := 33698, t := 7095, hrt := by decide, hc1 := Block20480.hc1233881, hpExp := Block20480.hpExp233881, ht := by decide },
  { original := ⟨20735, by norm_num⟩, p := 233911, hp := Block20480.hp233911, r := 137398, t := 225921, hrt := by decide, hc1 := Block20480.hc1233911, hpExp := Block20480.hpExp233911, ht := by decide },
  { original := ⟨20736, by norm_num⟩, p := 233923, hp := Block20480.hp233923, r := 122448, t := 60970, hrt := by decide, hc1 := Block20480.hc1233923, hpExp := Block20480.hpExp233923, ht := by decide },
  { original := ⟨20737, by norm_num⟩, p := 233939, hp := Block20480.hp233939, r := 35333, t := 57736, hrt := by decide, hc1 := Block20480.hc1233939, hpExp := Block20480.hpExp233939, ht := by decide },
  { original := ⟨20738, by norm_num⟩, p := 233969, hp := Block20480.hp233969, r := 114004, t := 3976, hrt := by decide, hc1 := Block20480.hc1233969, hpExp := Block20480.hpExp233969, ht := by decide },
  { original := ⟨20739, by norm_num⟩, p := 233993, hp := Block20480.hp233993, r := 19862, t := 217649, hrt := by decide, hc1 := Block20480.hc1233993, hpExp := Block20480.hpExp233993, ht := by decide },
  { original := ⟨20740, by norm_num⟩, p := 233993, hp := Block20480.hp233993, r := 114305, t := 6828, hrt := by decide, hc1 := Block20480.hc1233993, hpExp := Block20480.hpExp233993, ht := by decide },
  { original := ⟨20741, by norm_num⟩, p := 233993, hp := Block20480.hp233993, r := 170702, t := 9516, hrt := by decide, hc1 := Block20480.hc1233993, hpExp := Block20480.hpExp233993, ht := by decide },
  { original := ⟨20742, by norm_num⟩, p := 234007, hp := Block20480.hp234007, r := 30675, t := 161339, hrt := by decide, hc1 := Block20480.hc1234007, hpExp := Block20480.hpExp234007, ht := by decide },
  { original := ⟨20743, by norm_num⟩, p := 234029, hp := Block20480.hp234029, r := 7992, t := 74945, hrt := by decide, hc1 := Block20480.hc1234029, hpExp := Block20480.hpExp234029, ht := by decide },
  { original := ⟨20744, by norm_num⟩, p := 234043, hp := Block20480.hp234043, r := 153591, t := 121506, hrt := by decide, hc1 := Block20480.hc1234043, hpExp := Block20480.hpExp234043, ht := by decide },
  { original := ⟨20745, by norm_num⟩, p := 234067, hp := Block20480.hp234067, r := 111037, t := 150917, hrt := by decide, hc1 := Block20480.hc1234067, hpExp := Block20480.hpExp234067, ht := by decide },
  { original := ⟨20746, by norm_num⟩, p := 234083, hp := Block20480.hp234083, r := 141065, t := 194853, hrt := by decide, hc1 := Block20480.hc1234083, hpExp := Block20480.hpExp234083, ht := by decide },
  { original := ⟨20747, by norm_num⟩, p := 234089, hp := Block20480.hp234089, r := 7374, t := 201178, hrt := by decide, hc1 := Block20480.hc1234089, hpExp := Block20480.hpExp234089, ht := by decide },
  { original := ⟨20748, by norm_num⟩, p := 234103, hp := Block20480.hp234103, r := 6879, t := 205118, hrt := by decide, hc1 := Block20480.hc1234103, hpExp := Block20480.hpExp234103, ht := by decide },
  { original := ⟨20749, by norm_num⟩, p := 234103, hp := Block20480.hp234103, r := 102200, t := 161846, hrt := by decide, hc1 := Block20480.hc1234103, hpExp := Block20480.hpExp234103, ht := by decide },
  { original := ⟨20750, by norm_num⟩, p := 234103, hp := Block20480.hp234103, r := 149378, t := 101242, hrt := by decide, hc1 := Block20480.hc1234103, hpExp := Block20480.hpExp234103, ht := by decide },
  { original := ⟨20751, by norm_num⟩, p := 234121, hp := Block20480.hp234121, r := 8250, t := 130658, hrt := by decide, hc1 := Block20480.hc1234121, hpExp := Block20480.hpExp234121, ht := by decide },
  { original := ⟨20752, by norm_num⟩, p := 234131, hp := Block20480.hp234131, r := 96727, t := 79388, hrt := by decide, hc1 := Block20480.hc1234131, hpExp := Block20480.hpExp234131, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime20480 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert20480 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert20480_original : CertSeq 20480 cert20480 := by intro i; fin_cases i <;> rfl

theorem cert20480_rawRoot (i : Fin 256) : rawEval (cert20480 i).p (cert20480 i).r = 0 := by
  exact cert_rawRoot (cert20480 i)

@[simp] theorem prime20480_absNorm (i : Fin 256) :
    (prime20480 i).asIdeal.absNorm = (cert20480 i).p := by
  simp [prime20480]

@[simp] theorem prime20480_inertiaDeg (i : Fin 256) :
    (prime20480 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime20480]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert20480_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert20480_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime20480_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime20480_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
