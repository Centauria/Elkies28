import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block70400
theorem hp889877 : Nat.Prime 889877 := by norm_num
theorem hc1889877 : (K28Cubic.c1 : ZMod 889877) ≠ 0 := by decide
theorem hpExp889877 : ¬ 889877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 889877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp889879 : Nat.Prime 889879 := by norm_num
theorem hc1889879 : (K28Cubic.c1 : ZMod 889879) ≠ 0 := by decide
theorem hpExp889879 : ¬ 889879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 889879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp889891 : Nat.Prime 889891 := by norm_num
theorem hc1889891 : (K28Cubic.c1 : ZMod 889891) ≠ 0 := by decide
theorem hpExp889891 : ¬ 889891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 889891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp889901 : Nat.Prime 889901 := by norm_num
theorem hc1889901 : (K28Cubic.c1 : ZMod 889901) ≠ 0 := by decide
theorem hpExp889901 : ¬ 889901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 889901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp889909 : Nat.Prime 889909 := by norm_num
theorem hc1889909 : (K28Cubic.c1 : ZMod 889909) ≠ 0 := by decide
theorem hpExp889909 : ¬ 889909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 889909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp889921 : Nat.Prime 889921 := by norm_num
theorem hc1889921 : (K28Cubic.c1 : ZMod 889921) ≠ 0 := by decide
theorem hpExp889921 : ¬ 889921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 889921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp889937 : Nat.Prime 889937 := by norm_num
theorem hc1889937 : (K28Cubic.c1 : ZMod 889937) ≠ 0 := by decide
theorem hpExp889937 : ¬ 889937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 889937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp889951 : Nat.Prime 889951 := by norm_num
theorem hc1889951 : (K28Cubic.c1 : ZMod 889951) ≠ 0 := by decide
theorem hpExp889951 : ¬ 889951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 889951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp889957 : Nat.Prime 889957 := by norm_num
theorem hc1889957 : (K28Cubic.c1 : ZMod 889957) ≠ 0 := by decide
theorem hpExp889957 : ¬ 889957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 889957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp889997 : Nat.Prime 889997 := by norm_num
theorem hc1889997 : (K28Cubic.c1 : ZMod 889997) ≠ 0 := by decide
theorem hpExp889997 : ¬ 889997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 889997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp890003 : Nat.Prime 890003 := by norm_num
theorem hc1890003 : (K28Cubic.c1 : ZMod 890003) ≠ 0 := by decide
theorem hpExp890003 : ¬ 890003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 890003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp890011 : Nat.Prime 890011 := by norm_num
theorem hc1890011 : (K28Cubic.c1 : ZMod 890011) ≠ 0 := by decide
theorem hpExp890011 : ¬ 890011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 890011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp890053 : Nat.Prime 890053 := by norm_num
theorem hc1890053 : (K28Cubic.c1 : ZMod 890053) ≠ 0 := by decide
theorem hpExp890053 : ¬ 890053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 890053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp890063 : Nat.Prime 890063 := by norm_num
theorem hc1890063 : (K28Cubic.c1 : ZMod 890063) ≠ 0 := by decide
theorem hpExp890063 : ¬ 890063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 890063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp890107 : Nat.Prime 890107 := by norm_num
theorem hc1890107 : (K28Cubic.c1 : ZMod 890107) ≠ 0 := by decide
theorem hpExp890107 : ¬ 890107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 890107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp890117 : Nat.Prime 890117 := by norm_num
theorem hc1890117 : (K28Cubic.c1 : ZMod 890117) ≠ 0 := by decide
theorem hpExp890117 : ¬ 890117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 890117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp890129 : Nat.Prime 890129 := by norm_num
theorem hc1890129 : (K28Cubic.c1 : ZMod 890129) ≠ 0 := by decide
theorem hpExp890129 : ¬ 890129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 890129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp890147 : Nat.Prime 890147 := by norm_num
theorem hc1890147 : (K28Cubic.c1 : ZMod 890147) ≠ 0 := by decide
theorem hpExp890147 : ¬ 890147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 890147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp890159 : Nat.Prime 890159 := by norm_num
theorem hc1890159 : (K28Cubic.c1 : ZMod 890159) ≠ 0 := by decide
theorem hpExp890159 : ¬ 890159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 890159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp890177 : Nat.Prime 890177 := by norm_num
theorem hc1890177 : (K28Cubic.c1 : ZMod 890177) ≠ 0 := by decide
theorem hpExp890177 : ¬ 890177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 890177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp890231 : Nat.Prime 890231 := by norm_num
theorem hc1890231 : (K28Cubic.c1 : ZMod 890231) ≠ 0 := by decide
theorem hpExp890231 : ¬ 890231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 890231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp890287 : Nat.Prime 890287 := by norm_num
theorem hc1890287 : (K28Cubic.c1 : ZMod 890287) ≠ 0 := by decide
theorem hpExp890287 : ¬ 890287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 890287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp890291 : Nat.Prime 890291 := by norm_num
theorem hc1890291 : (K28Cubic.c1 : ZMod 890291) ≠ 0 := by decide
theorem hpExp890291 : ¬ 890291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 890291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp890303 : Nat.Prime 890303 := by norm_num
theorem hc1890303 : (K28Cubic.c1 : ZMod 890303) ≠ 0 := by decide
theorem hpExp890303 : ¬ 890303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 890303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp890333 : Nat.Prime 890333 := by norm_num
theorem hc1890333 : (K28Cubic.c1 : ZMod 890333) ≠ 0 := by decide
theorem hpExp890333 : ¬ 890333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 890333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp890371 : Nat.Prime 890371 := by norm_num
theorem hc1890371 : (K28Cubic.c1 : ZMod 890371) ≠ 0 := by decide
theorem hpExp890371 : ¬ 890371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 890371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp890419 : Nat.Prime 890419 := by norm_num
theorem hc1890419 : (K28Cubic.c1 : ZMod 890419) ≠ 0 := by decide
theorem hpExp890419 : ¬ 890419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 890419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp890429 : Nat.Prime 890429 := by norm_num
theorem hc1890429 : (K28Cubic.c1 : ZMod 890429) ≠ 0 := by decide
theorem hpExp890429 : ¬ 890429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 890429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp890437 : Nat.Prime 890437 := by norm_num
theorem hc1890437 : (K28Cubic.c1 : ZMod 890437) ≠ 0 := by decide
theorem hpExp890437 : ¬ 890437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 890437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp890441 : Nat.Prime 890441 := by norm_num
theorem hc1890441 : (K28Cubic.c1 : ZMod 890441) ≠ 0 := by decide
theorem hpExp890441 : ¬ 890441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 890441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp890467 : Nat.Prime 890467 := by norm_num
theorem hc1890467 : (K28Cubic.c1 : ZMod 890467) ≠ 0 := by decide
theorem hpExp890467 : ¬ 890467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 890467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp890543 : Nat.Prime 890543 := by norm_num
theorem hc1890543 : (K28Cubic.c1 : ZMod 890543) ≠ 0 := by decide
theorem hpExp890543 : ¬ 890543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 890543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp890551 : Nat.Prime 890551 := by norm_num
theorem hc1890551 : (K28Cubic.c1 : ZMod 890551) ≠ 0 := by decide
theorem hpExp890551 : ¬ 890551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 890551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp890597 : Nat.Prime 890597 := by norm_num
theorem hc1890597 : (K28Cubic.c1 : ZMod 890597) ≠ 0 := by decide
theorem hpExp890597 : ¬ 890597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 890597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp890609 : Nat.Prime 890609 := by norm_num
theorem hc1890609 : (K28Cubic.c1 : ZMod 890609) ≠ 0 := by decide
theorem hpExp890609 : ¬ 890609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 890609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp890657 : Nat.Prime 890657 := by norm_num
theorem hc1890657 : (K28Cubic.c1 : ZMod 890657) ≠ 0 := by decide
theorem hpExp890657 : ¬ 890657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 890657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp890671 : Nat.Prime 890671 := by norm_num
theorem hc1890671 : (K28Cubic.c1 : ZMod 890671) ≠ 0 := by decide
theorem hpExp890671 : ¬ 890671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 890671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp890683 : Nat.Prime 890683 := by norm_num
theorem hc1890683 : (K28Cubic.c1 : ZMod 890683) ≠ 0 := by decide
theorem hpExp890683 : ¬ 890683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 890683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp890711 : Nat.Prime 890711 := by norm_num
theorem hc1890711 : (K28Cubic.c1 : ZMod 890711) ≠ 0 := by decide
theorem hpExp890711 : ¬ 890711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 890711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp890737 : Nat.Prime 890737 := by norm_num
theorem hc1890737 : (K28Cubic.c1 : ZMod 890737) ≠ 0 := by decide
theorem hpExp890737 : ¬ 890737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 890737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp890761 : Nat.Prime 890761 := by norm_num
theorem hc1890761 : (K28Cubic.c1 : ZMod 890761) ≠ 0 := by decide
theorem hpExp890761 : ¬ 890761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 890761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp890803 : Nat.Prime 890803 := by norm_num
theorem hc1890803 : (K28Cubic.c1 : ZMod 890803) ≠ 0 := by decide
theorem hpExp890803 : ¬ 890803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 890803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp890821 : Nat.Prime 890821 := by norm_num
theorem hc1890821 : (K28Cubic.c1 : ZMod 890821) ≠ 0 := by decide
theorem hpExp890821 : ¬ 890821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 890821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp890833 : Nat.Prime 890833 := by norm_num
theorem hc1890833 : (K28Cubic.c1 : ZMod 890833) ≠ 0 := by decide
theorem hpExp890833 : ¬ 890833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 890833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp890867 : Nat.Prime 890867 := by norm_num
theorem hc1890867 : (K28Cubic.c1 : ZMod 890867) ≠ 0 := by decide
theorem hpExp890867 : ¬ 890867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 890867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp890881 : Nat.Prime 890881 := by norm_num
theorem hc1890881 : (K28Cubic.c1 : ZMod 890881) ≠ 0 := by decide
theorem hpExp890881 : ¬ 890881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 890881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp890887 : Nat.Prime 890887 := by norm_num
theorem hc1890887 : (K28Cubic.c1 : ZMod 890887) ≠ 0 := by decide
theorem hpExp890887 : ¬ 890887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 890887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp890893 : Nat.Prime 890893 := by norm_num
theorem hc1890893 : (K28Cubic.c1 : ZMod 890893) ≠ 0 := by decide
theorem hpExp890893 : ¬ 890893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 890893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp890963 : Nat.Prime 890963 := by norm_num
theorem hc1890963 : (K28Cubic.c1 : ZMod 890963) ≠ 0 := by decide
theorem hpExp890963 : ¬ 890963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 890963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp890969 : Nat.Prime 890969 := by norm_num
theorem hc1890969 : (K28Cubic.c1 : ZMod 890969) ≠ 0 := by decide
theorem hpExp890969 : ¬ 890969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 890969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp890999 : Nat.Prime 890999 := by norm_num
theorem hc1890999 : (K28Cubic.c1 : ZMod 890999) ≠ 0 := by decide
theorem hpExp890999 : ¬ 890999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 890999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp891001 : Nat.Prime 891001 := by norm_num
theorem hc1891001 : (K28Cubic.c1 : ZMod 891001) ≠ 0 := by decide
theorem hpExp891001 : ¬ 891001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 891001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp891017 : Nat.Prime 891017 := by norm_num
theorem hc1891017 : (K28Cubic.c1 : ZMod 891017) ≠ 0 := by decide
theorem hpExp891017 : ¬ 891017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 891017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp891047 : Nat.Prime 891047 := by norm_num
theorem hc1891047 : (K28Cubic.c1 : ZMod 891047) ≠ 0 := by decide
theorem hpExp891047 : ¬ 891047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 891047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp891061 : Nat.Prime 891061 := by norm_num
theorem hc1891061 : (K28Cubic.c1 : ZMod 891061) ≠ 0 := by decide
theorem hpExp891061 : ¬ 891061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 891061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp891091 : Nat.Prime 891091 := by norm_num
theorem hc1891091 : (K28Cubic.c1 : ZMod 891091) ≠ 0 := by decide
theorem hpExp891091 : ¬ 891091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 891091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp891103 : Nat.Prime 891103 := by norm_num
theorem hc1891103 : (K28Cubic.c1 : ZMod 891103) ≠ 0 := by decide
theorem hpExp891103 : ¬ 891103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 891103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp891133 : Nat.Prime 891133 := by norm_num
theorem hc1891133 : (K28Cubic.c1 : ZMod 891133) ≠ 0 := by decide
theorem hpExp891133 : ¬ 891133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 891133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp891161 : Nat.Prime 891161 := by norm_num
theorem hc1891161 : (K28Cubic.c1 : ZMod 891161) ≠ 0 := by decide
theorem hpExp891161 : ¬ 891161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 891161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp891173 : Nat.Prime 891173 := by norm_num
theorem hc1891173 : (K28Cubic.c1 : ZMod 891173) ≠ 0 := by decide
theorem hpExp891173 : ¬ 891173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 891173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp891179 : Nat.Prime 891179 := by norm_num
theorem hc1891179 : (K28Cubic.c1 : ZMod 891179) ≠ 0 := by decide
theorem hpExp891179 : ¬ 891179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 891179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp891239 : Nat.Prime 891239 := by norm_num
theorem hc1891239 : (K28Cubic.c1 : ZMod 891239) ≠ 0 := by decide
theorem hpExp891239 : ¬ 891239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 891239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp891277 : Nat.Prime 891277 := by norm_num
theorem hc1891277 : (K28Cubic.c1 : ZMod 891277) ≠ 0 := by decide
theorem hpExp891277 : ¬ 891277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 891277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp891287 : Nat.Prime 891287 := by norm_num
theorem hc1891287 : (K28Cubic.c1 : ZMod 891287) ≠ 0 := by decide
theorem hpExp891287 : ¬ 891287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 891287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp891311 : Nat.Prime 891311 := by norm_num
theorem hc1891311 : (K28Cubic.c1 : ZMod 891311) ≠ 0 := by decide
theorem hpExp891311 : ¬ 891311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 891311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp891323 : Nat.Prime 891323 := by norm_num
theorem hc1891323 : (K28Cubic.c1 : ZMod 891323) ≠ 0 := by decide
theorem hpExp891323 : ¬ 891323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 891323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp891329 : Nat.Prime 891329 := by norm_num
theorem hc1891329 : (K28Cubic.c1 : ZMod 891329) ≠ 0 := by decide
theorem hpExp891329 : ¬ 891329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 891329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp891349 : Nat.Prime 891349 := by norm_num
theorem hc1891349 : (K28Cubic.c1 : ZMod 891349) ≠ 0 := by decide
theorem hpExp891349 : ¬ 891349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 891349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp891389 : Nat.Prime 891389 := by norm_num
theorem hc1891389 : (K28Cubic.c1 : ZMod 891389) ≠ 0 := by decide
theorem hpExp891389 : ¬ 891389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 891389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp891391 : Nat.Prime 891391 := by norm_num
theorem hc1891391 : (K28Cubic.c1 : ZMod 891391) ≠ 0 := by decide
theorem hpExp891391 : ¬ 891391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 891391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp891421 : Nat.Prime 891421 := by norm_num
theorem hc1891421 : (K28Cubic.c1 : ZMod 891421) ≠ 0 := by decide
theorem hpExp891421 : ¬ 891421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 891421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp891439 : Nat.Prime 891439 := by norm_num
theorem hc1891439 : (K28Cubic.c1 : ZMod 891439) ≠ 0 := by decide
theorem hpExp891439 : ¬ 891439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 891439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp891491 : Nat.Prime 891491 := by norm_num
theorem hc1891491 : (K28Cubic.c1 : ZMod 891491) ≠ 0 := by decide
theorem hpExp891491 : ¬ 891491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 891491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp891493 : Nat.Prime 891493 := by norm_num
theorem hc1891493 : (K28Cubic.c1 : ZMod 891493) ≠ 0 := by decide
theorem hpExp891493 : ¬ 891493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 891493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp891509 : Nat.Prime 891509 := by norm_num
theorem hc1891509 : (K28Cubic.c1 : ZMod 891509) ≠ 0 := by decide
theorem hpExp891509 : ¬ 891509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 891509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp891521 : Nat.Prime 891521 := by norm_num
theorem hc1891521 : (K28Cubic.c1 : ZMod 891521) ≠ 0 := by decide
theorem hpExp891521 : ¬ 891521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 891521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp891523 : Nat.Prime 891523 := by norm_num
theorem hc1891523 : (K28Cubic.c1 : ZMod 891523) ≠ 0 := by decide
theorem hpExp891523 : ¬ 891523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 891523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp891551 : Nat.Prime 891551 := by norm_num
theorem hc1891551 : (K28Cubic.c1 : ZMod 891551) ≠ 0 := by decide
theorem hpExp891551 : ¬ 891551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 891551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp891557 : Nat.Prime 891557 := by norm_num
theorem hc1891557 : (K28Cubic.c1 : ZMod 891557) ≠ 0 := by decide
theorem hpExp891557 : ¬ 891557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 891557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp891559 : Nat.Prime 891559 := by norm_num
theorem hc1891559 : (K28Cubic.c1 : ZMod 891559) ≠ 0 := by decide
theorem hpExp891559 : ¬ 891559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 891559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp891571 : Nat.Prime 891571 := by norm_num
theorem hc1891571 : (K28Cubic.c1 : ZMod 891571) ≠ 0 := by decide
theorem hpExp891571 : ¬ 891571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 891571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp891577 : Nat.Prime 891577 := by norm_num
theorem hc1891577 : (K28Cubic.c1 : ZMod 891577) ≠ 0 := by decide
theorem hpExp891577 : ¬ 891577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 891577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp891587 : Nat.Prime 891587 := by norm_num
theorem hc1891587 : (K28Cubic.c1 : ZMod 891587) ≠ 0 := by decide
theorem hpExp891587 : ¬ 891587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 891587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp891593 : Nat.Prime 891593 := by norm_num
theorem hc1891593 : (K28Cubic.c1 : ZMod 891593) ≠ 0 := by decide
theorem hpExp891593 : ¬ 891593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 891593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp891617 : Nat.Prime 891617 := by norm_num
theorem hc1891617 : (K28Cubic.c1 : ZMod 891617) ≠ 0 := by decide
theorem hpExp891617 : ¬ 891617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 891617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp891647 : Nat.Prime 891647 := by norm_num
theorem hc1891647 : (K28Cubic.c1 : ZMod 891647) ≠ 0 := by decide
theorem hpExp891647 : ¬ 891647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 891647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp891677 : Nat.Prime 891677 := by norm_num
theorem hc1891677 : (K28Cubic.c1 : ZMod 891677) ≠ 0 := by decide
theorem hpExp891677 : ¬ 891677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 891677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp891707 : Nat.Prime 891707 := by norm_num
theorem hc1891707 : (K28Cubic.c1 : ZMod 891707) ≠ 0 := by decide
theorem hpExp891707 : ¬ 891707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 891707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp891743 : Nat.Prime 891743 := by norm_num
theorem hc1891743 : (K28Cubic.c1 : ZMod 891743) ≠ 0 := by decide
theorem hpExp891743 : ¬ 891743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 891743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp891763 : Nat.Prime 891763 := by norm_num
theorem hc1891763 : (K28Cubic.c1 : ZMod 891763) ≠ 0 := by decide
theorem hpExp891763 : ¬ 891763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 891763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp891767 : Nat.Prime 891767 := by norm_num
theorem hc1891767 : (K28Cubic.c1 : ZMod 891767) ≠ 0 := by decide
theorem hpExp891767 : ¬ 891767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 891767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp891799 : Nat.Prime 891799 := by norm_num
theorem hc1891799 : (K28Cubic.c1 : ZMod 891799) ≠ 0 := by decide
theorem hpExp891799 : ¬ 891799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 891799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp891809 : Nat.Prime 891809 := by norm_num
theorem hc1891809 : (K28Cubic.c1 : ZMod 891809) ≠ 0 := by decide
theorem hpExp891809 : ¬ 891809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 891809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp891817 : Nat.Prime 891817 := by norm_num
theorem hc1891817 : (K28Cubic.c1 : ZMod 891817) ≠ 0 := by decide
theorem hpExp891817 : ¬ 891817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 891817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp891823 : Nat.Prime 891823 := by norm_num
theorem hc1891823 : (K28Cubic.c1 : ZMod 891823) ≠ 0 := by decide
theorem hpExp891823 : ¬ 891823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 891823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp891827 : Nat.Prime 891827 := by norm_num
theorem hc1891827 : (K28Cubic.c1 : ZMod 891827) ≠ 0 := by decide
theorem hpExp891827 : ¬ 891827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 891827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp891851 : Nat.Prime 891851 := by norm_num
theorem hc1891851 : (K28Cubic.c1 : ZMod 891851) ≠ 0 := by decide
theorem hpExp891851 : ¬ 891851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 891851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp891859 : Nat.Prime 891859 := by norm_num
theorem hc1891859 : (K28Cubic.c1 : ZMod 891859) ≠ 0 := by decide
theorem hpExp891859 : ¬ 891859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 891859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp891887 : Nat.Prime 891887 := by norm_num
theorem hc1891887 : (K28Cubic.c1 : ZMod 891887) ≠ 0 := by decide
theorem hpExp891887 : ¬ 891887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 891887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp891893 : Nat.Prime 891893 := by norm_num
theorem hc1891893 : (K28Cubic.c1 : ZMod 891893) ≠ 0 := by decide
theorem hpExp891893 : ¬ 891893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 891893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp891899 : Nat.Prime 891899 := by norm_num
theorem hc1891899 : (K28Cubic.c1 : ZMod 891899) ≠ 0 := by decide
theorem hpExp891899 : ¬ 891899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 891899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp891907 : Nat.Prime 891907 := by norm_num
theorem hc1891907 : (K28Cubic.c1 : ZMod 891907) ≠ 0 := by decide
theorem hpExp891907 : ¬ 891907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 891907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp891923 : Nat.Prime 891923 := by norm_num
theorem hc1891923 : (K28Cubic.c1 : ZMod 891923) ≠ 0 := by decide
theorem hpExp891923 : ¬ 891923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 891923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp891983 : Nat.Prime 891983 := by norm_num
theorem hc1891983 : (K28Cubic.c1 : ZMod 891983) ≠ 0 := by decide
theorem hpExp891983 : ¬ 891983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 891983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp891991 : Nat.Prime 891991 := by norm_num
theorem hc1891991 : (K28Cubic.c1 : ZMod 891991) ≠ 0 := by decide
theorem hpExp891991 : ¬ 891991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 891991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp891997 : Nat.Prime 891997 := by norm_num
theorem hc1891997 : (K28Cubic.c1 : ZMod 891997) ≠ 0 := by decide
theorem hpExp891997 : ¬ 891997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 891997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp892019 : Nat.Prime 892019 := by norm_num
theorem hc1892019 : (K28Cubic.c1 : ZMod 892019) ≠ 0 := by decide
theorem hpExp892019 : ¬ 892019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 892019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp892027 : Nat.Prime 892027 := by norm_num
theorem hc1892027 : (K28Cubic.c1 : ZMod 892027) ≠ 0 := by decide
theorem hpExp892027 : ¬ 892027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 892027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp892049 : Nat.Prime 892049 := by norm_num
theorem hc1892049 : (K28Cubic.c1 : ZMod 892049) ≠ 0 := by decide
theorem hpExp892049 : ¬ 892049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 892049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp892057 : Nat.Prime 892057 := by norm_num
theorem hc1892057 : (K28Cubic.c1 : ZMod 892057) ≠ 0 := by decide
theorem hpExp892057 : ¬ 892057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 892057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp892079 : Nat.Prime 892079 := by norm_num
theorem hc1892079 : (K28Cubic.c1 : ZMod 892079) ≠ 0 := by decide
theorem hpExp892079 : ¬ 892079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 892079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp892091 : Nat.Prime 892091 := by norm_num
theorem hc1892091 : (K28Cubic.c1 : ZMod 892091) ≠ 0 := by decide
theorem hpExp892091 : ¬ 892091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 892091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp892093 : Nat.Prime 892093 := by norm_num
theorem hc1892093 : (K28Cubic.c1 : ZMod 892093) ≠ 0 := by decide
theorem hpExp892093 : ¬ 892093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 892093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp892097 : Nat.Prime 892097 := by norm_num
theorem hc1892097 : (K28Cubic.c1 : ZMod 892097) ≠ 0 := by decide
theorem hpExp892097 : ¬ 892097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 892097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp892141 : Nat.Prime 892141 := by norm_num
theorem hc1892141 : (K28Cubic.c1 : ZMod 892141) ≠ 0 := by decide
theorem hpExp892141 : ¬ 892141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 892141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp892153 : Nat.Prime 892153 := by norm_num
theorem hc1892153 : (K28Cubic.c1 : ZMod 892153) ≠ 0 := by decide
theorem hpExp892153 : ¬ 892153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 892153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp892159 : Nat.Prime 892159 := by norm_num
theorem hc1892159 : (K28Cubic.c1 : ZMod 892159) ≠ 0 := by decide
theorem hpExp892159 : ¬ 892159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 892159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp892169 : Nat.Prime 892169 := by norm_num
theorem hc1892169 : (K28Cubic.c1 : ZMod 892169) ≠ 0 := by decide
theorem hpExp892169 : ¬ 892169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 892169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp892189 : Nat.Prime 892189 := by norm_num
theorem hc1892189 : (K28Cubic.c1 : ZMod 892189) ≠ 0 := by decide
theorem hpExp892189 : ¬ 892189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 892189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp892219 : Nat.Prime 892219 := by norm_num
theorem hc1892219 : (K28Cubic.c1 : ZMod 892219) ≠ 0 := by decide
theorem hpExp892219 : ¬ 892219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 892219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp892237 : Nat.Prime 892237 := by norm_num
theorem hc1892237 : (K28Cubic.c1 : ZMod 892237) ≠ 0 := by decide
theorem hpExp892237 : ¬ 892237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 892237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp892249 : Nat.Prime 892249 := by norm_num
theorem hc1892249 : (K28Cubic.c1 : ZMod 892249) ≠ 0 := by decide
theorem hpExp892249 : ¬ 892249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 892249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp892253 : Nat.Prime 892253 := by norm_num
theorem hc1892253 : (K28Cubic.c1 : ZMod 892253) ≠ 0 := by decide
theorem hpExp892253 : ¬ 892253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 892253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp892267 : Nat.Prime 892267 := by norm_num
theorem hc1892267 : (K28Cubic.c1 : ZMod 892267) ≠ 0 := by decide
theorem hpExp892267 : ¬ 892267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 892267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp892271 : Nat.Prime 892271 := by norm_num
theorem hc1892271 : (K28Cubic.c1 : ZMod 892271) ≠ 0 := by decide
theorem hpExp892271 : ¬ 892271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 892271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp892291 : Nat.Prime 892291 := by norm_num
theorem hc1892291 : (K28Cubic.c1 : ZMod 892291) ≠ 0 := by decide
theorem hpExp892291 : ¬ 892291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 892291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp892357 : Nat.Prime 892357 := by norm_num
theorem hc1892357 : (K28Cubic.c1 : ZMod 892357) ≠ 0 := by decide
theorem hpExp892357 : ¬ 892357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 892357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp892387 : Nat.Prime 892387 := by norm_num
theorem hc1892387 : (K28Cubic.c1 : ZMod 892387) ≠ 0 := by decide
theorem hpExp892387 : ¬ 892387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 892387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp892391 : Nat.Prime 892391 := by norm_num
theorem hc1892391 : (K28Cubic.c1 : ZMod 892391) ≠ 0 := by decide
theorem hpExp892391 : ¬ 892391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 892391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp892433 : Nat.Prime 892433 := by norm_num
theorem hc1892433 : (K28Cubic.c1 : ZMod 892433) ≠ 0 := by decide
theorem hpExp892433 : ¬ 892433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 892433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp892513 : Nat.Prime 892513 := by norm_num
theorem hc1892513 : (K28Cubic.c1 : ZMod 892513) ≠ 0 := by decide
theorem hpExp892513 : ¬ 892513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 892513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp892531 : Nat.Prime 892531 := by norm_num
theorem hc1892531 : (K28Cubic.c1 : ZMod 892531) ≠ 0 := by decide
theorem hpExp892531 : ¬ 892531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 892531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp892547 : Nat.Prime 892547 := by norm_num
theorem hc1892547 : (K28Cubic.c1 : ZMod 892547) ≠ 0 := by decide
theorem hpExp892547 : ¬ 892547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 892547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp892553 : Nat.Prime 892553 := by norm_num
theorem hc1892553 : (K28Cubic.c1 : ZMod 892553) ≠ 0 := by decide
theorem hpExp892553 : ¬ 892553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 892553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp892559 : Nat.Prime 892559 := by norm_num
theorem hc1892559 : (K28Cubic.c1 : ZMod 892559) ≠ 0 := by decide
theorem hpExp892559 : ¬ 892559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 892559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp892579 : Nat.Prime 892579 := by norm_num
theorem hc1892579 : (K28Cubic.c1 : ZMod 892579) ≠ 0 := by decide
theorem hpExp892579 : ¬ 892579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 892579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp892609 : Nat.Prime 892609 := by norm_num
theorem hc1892609 : (K28Cubic.c1 : ZMod 892609) ≠ 0 := by decide
theorem hpExp892609 : ¬ 892609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 892609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp892627 : Nat.Prime 892627 := by norm_num
theorem hc1892627 : (K28Cubic.c1 : ZMod 892627) ≠ 0 := by decide
theorem hpExp892627 : ¬ 892627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 892627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp892643 : Nat.Prime 892643 := by norm_num
theorem hc1892643 : (K28Cubic.c1 : ZMod 892643) ≠ 0 := by decide
theorem hpExp892643 : ¬ 892643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 892643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp892657 : Nat.Prime 892657 := by norm_num
theorem hc1892657 : (K28Cubic.c1 : ZMod 892657) ≠ 0 := by decide
theorem hpExp892657 : ¬ 892657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 892657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp892709 : Nat.Prime 892709 := by norm_num
theorem hc1892709 : (K28Cubic.c1 : ZMod 892709) ≠ 0 := by decide
theorem hpExp892709 : ¬ 892709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 892709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp892747 : Nat.Prime 892747 := by norm_num
theorem hc1892747 : (K28Cubic.c1 : ZMod 892747) ≠ 0 := by decide
theorem hpExp892747 : ¬ 892747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 892747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp892763 : Nat.Prime 892763 := by norm_num
theorem hc1892763 : (K28Cubic.c1 : ZMod 892763) ≠ 0 := by decide
theorem hpExp892763 : ¬ 892763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 892763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp892777 : Nat.Prime 892777 := by norm_num
theorem hc1892777 : (K28Cubic.c1 : ZMod 892777) ≠ 0 := by decide
theorem hpExp892777 : ¬ 892777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 892777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp892781 : Nat.Prime 892781 := by norm_num
theorem hc1892781 : (K28Cubic.c1 : ZMod 892781) ≠ 0 := by decide
theorem hpExp892781 : ¬ 892781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 892781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp892783 : Nat.Prime 892783 := by norm_num
theorem hc1892783 : (K28Cubic.c1 : ZMod 892783) ≠ 0 := by decide
theorem hpExp892783 : ¬ 892783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 892783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp892817 : Nat.Prime 892817 := by norm_num
theorem hc1892817 : (K28Cubic.c1 : ZMod 892817) ≠ 0 := by decide
theorem hpExp892817 : ¬ 892817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 892817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp892841 : Nat.Prime 892841 := by norm_num
theorem hc1892841 : (K28Cubic.c1 : ZMod 892841) ≠ 0 := by decide
theorem hpExp892841 : ¬ 892841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 892841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp892861 : Nat.Prime 892861 := by norm_num
theorem hc1892861 : (K28Cubic.c1 : ZMod 892861) ≠ 0 := by decide
theorem hpExp892861 : ¬ 892861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 892861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp892901 : Nat.Prime 892901 := by norm_num
theorem hc1892901 : (K28Cubic.c1 : ZMod 892901) ≠ 0 := by decide
theorem hpExp892901 : ¬ 892901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 892901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp892933 : Nat.Prime 892933 := by norm_num
theorem hc1892933 : (K28Cubic.c1 : ZMod 892933) ≠ 0 := by decide
theorem hpExp892933 : ¬ 892933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 892933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp892973 : Nat.Prime 892973 := by norm_num
theorem hc1892973 : (K28Cubic.c1 : ZMod 892973) ≠ 0 := by decide
theorem hpExp892973 : ¬ 892973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 892973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp892987 : Nat.Prime 892987 := by norm_num
theorem hc1892987 : (K28Cubic.c1 : ZMod 892987) ≠ 0 := by decide
theorem hpExp892987 : ¬ 892987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 892987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp892999 : Nat.Prime 892999 := by norm_num
theorem hc1892999 : (K28Cubic.c1 : ZMod 892999) ≠ 0 := by decide
theorem hpExp892999 : ¬ 892999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 892999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp893003 : Nat.Prime 893003 := by norm_num
theorem hc1893003 : (K28Cubic.c1 : ZMod 893003) ≠ 0 := by decide
theorem hpExp893003 : ¬ 893003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 893003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp893023 : Nat.Prime 893023 := by norm_num
theorem hc1893023 : (K28Cubic.c1 : ZMod 893023) ≠ 0 := by decide
theorem hpExp893023 : ¬ 893023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 893023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp893029 : Nat.Prime 893029 := by norm_num
theorem hc1893029 : (K28Cubic.c1 : ZMod 893029) ≠ 0 := by decide
theorem hpExp893029 : ¬ 893029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 893029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp893033 : Nat.Prime 893033 := by norm_num
theorem hc1893033 : (K28Cubic.c1 : ZMod 893033) ≠ 0 := by decide
theorem hpExp893033 : ¬ 893033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 893033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp893051 : Nat.Prime 893051 := by norm_num
theorem hc1893051 : (K28Cubic.c1 : ZMod 893051) ≠ 0 := by decide
theorem hpExp893051 : ¬ 893051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 893051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp893111 : Nat.Prime 893111 := by norm_num
theorem hc1893111 : (K28Cubic.c1 : ZMod 893111) ≠ 0 := by decide
theorem hpExp893111 : ¬ 893111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 893111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp893117 : Nat.Prime 893117 := by norm_num
theorem hc1893117 : (K28Cubic.c1 : ZMod 893117) ≠ 0 := by decide
theorem hpExp893117 : ¬ 893117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 893117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp893131 : Nat.Prime 893131 := by norm_num
theorem hc1893131 : (K28Cubic.c1 : ZMod 893131) ≠ 0 := by decide
theorem hpExp893131 : ¬ 893131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 893131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp893149 : Nat.Prime 893149 := by norm_num
theorem hc1893149 : (K28Cubic.c1 : ZMod 893149) ≠ 0 := by decide
theorem hpExp893149 : ¬ 893149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 893149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp893161 : Nat.Prime 893161 := by norm_num
theorem hc1893161 : (K28Cubic.c1 : ZMod 893161) ≠ 0 := by decide
theorem hpExp893161 : ¬ 893161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 893161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp893213 : Nat.Prime 893213 := by norm_num
theorem hc1893213 : (K28Cubic.c1 : ZMod 893213) ≠ 0 := by decide
theorem hpExp893213 : ¬ 893213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 893213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp893237 : Nat.Prime 893237 := by norm_num
theorem hc1893237 : (K28Cubic.c1 : ZMod 893237) ≠ 0 := by decide
theorem hpExp893237 : ¬ 893237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 893237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp893257 : Nat.Prime 893257 := by norm_num
theorem hc1893257 : (K28Cubic.c1 : ZMod 893257) ≠ 0 := by decide
theorem hpExp893257 : ¬ 893257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 893257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp893261 : Nat.Prime 893261 := by norm_num
theorem hc1893261 : (K28Cubic.c1 : ZMod 893261) ≠ 0 := by decide
theorem hpExp893261 : ¬ 893261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 893261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp893339 : Nat.Prime 893339 := by norm_num
theorem hc1893339 : (K28Cubic.c1 : ZMod 893339) ≠ 0 := by decide
theorem hpExp893339 : ¬ 893339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 893339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp893363 : Nat.Prime 893363 := by norm_num
theorem hc1893363 : (K28Cubic.c1 : ZMod 893363) ≠ 0 := by decide
theorem hpExp893363 : ¬ 893363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 893363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block70400

/-- Raw-root certificates 70400 through 70655; original columns are stored explicitly. -/
def cert70400 : Fin 256 → RootCert := ![
  { original := ⟨70417, by norm_num⟩, p := 889877, hp := Block70400.hp889877, r := 136979, t := 422846, hrt := by decide, hc1 := Block70400.hc1889877, hpExp := Block70400.hpExp889877, ht := by decide },
  { original := ⟨70418, by norm_num⟩, p := 889877, hp := Block70400.hp889877, r := 324794, t := 46375, hrt := by decide, hc1 := Block70400.hc1889877, hpExp := Block70400.hpExp889877, ht := by decide },
  { original := ⟨70419, by norm_num⟩, p := 889877, hp := Block70400.hp889877, r := 674899, t := 420656, hrt := by decide, hc1 := Block70400.hc1889877, hpExp := Block70400.hpExp889877, ht := by decide },
  { original := ⟨70420, by norm_num⟩, p := 889879, hp := Block70400.hp889879, r := 209815, t := 352134, hrt := by decide, hc1 := Block70400.hc1889879, hpExp := Block70400.hpExp889879, ht := by decide },
  { original := ⟨70421, by norm_num⟩, p := 889879, hp := Block70400.hp889879, r := 431347, t := 575452, hrt := by decide, hc1 := Block70400.hc1889879, hpExp := Block70400.hpExp889879, ht := by decide },
  { original := ⟨70422, by norm_num⟩, p := 889879, hp := Block70400.hp889879, r := 700586, t := 852172, hrt := by decide, hc1 := Block70400.hc1889879, hpExp := Block70400.hpExp889879, ht := by decide },
  { original := ⟨70423, by norm_num⟩, p := 889891, hp := Block70400.hp889891, r := 57134, t := 12020, hrt := by decide, hc1 := Block70400.hc1889891, hpExp := Block70400.hpExp889891, ht := by decide },
  { original := ⟨70424, by norm_num⟩, p := 889891, hp := Block70400.hp889891, r := 142169, t := 94733, hrt := by decide, hc1 := Block70400.hc1889891, hpExp := Block70400.hpExp889891, ht := by decide },
  { original := ⟨70425, by norm_num⟩, p := 889891, hp := Block70400.hp889891, r := 181392, t := 783138, hrt := by decide, hc1 := Block70400.hc1889891, hpExp := Block70400.hpExp889891, ht := by decide },
  { original := ⟨70426, by norm_num⟩, p := 889901, hp := Block70400.hp889901, r := 249552, t := 84384, hrt := by decide, hc1 := Block70400.hc1889901, hpExp := Block70400.hpExp889901, ht := by decide },
  { original := ⟨70427, by norm_num⟩, p := 889901, hp := Block70400.hp889901, r := 607971, t := 684396, hrt := by decide, hc1 := Block70400.hc1889901, hpExp := Block70400.hpExp889901, ht := by decide },
  { original := ⟨70428, by norm_num⟩, p := 889901, hp := Block70400.hp889901, r := 846802, t := 121121, hrt := by decide, hc1 := Block70400.hc1889901, hpExp := Block70400.hpExp889901, ht := by decide },
  { original := ⟨70429, by norm_num⟩, p := 889909, hp := Block70400.hp889909, r := 519729, t := 339694, hrt := by decide, hc1 := Block70400.hc1889909, hpExp := Block70400.hpExp889909, ht := by decide },
  { original := ⟨70430, by norm_num⟩, p := 889921, hp := Block70400.hp889921, r := 14571, t := 16419, hrt := by decide, hc1 := Block70400.hc1889921, hpExp := Block70400.hpExp889921, ht := by decide },
  { original := ⟨70431, by norm_num⟩, p := 889921, hp := Block70400.hp889921, r := 252765, t := 237337, hrt := by decide, hc1 := Block70400.hc1889921, hpExp := Block70400.hpExp889921, ht := by decide },
  { original := ⟨70432, by norm_num⟩, p := 889921, hp := Block70400.hp889921, r := 360688, t := 636165, hrt := by decide, hc1 := Block70400.hc1889921, hpExp := Block70400.hpExp889921, ht := by decide },
  { original := ⟨70433, by norm_num⟩, p := 889937, hp := Block70400.hp889937, r := 462758, t := 326728, hrt := by decide, hc1 := Block70400.hc1889937, hpExp := Block70400.hpExp889937, ht := by decide },
  { original := ⟨70434, by norm_num⟩, p := 889951, hp := Block70400.hp889951, r := 383352, t := 74695, hrt := by decide, hc1 := Block70400.hc1889951, hpExp := Block70400.hpExp889951, ht := by decide },
  { original := ⟨70435, by norm_num⟩, p := 889957, hp := Block70400.hp889957, r := 200064, t := 750345, hrt := by decide, hc1 := Block70400.hc1889957, hpExp := Block70400.hpExp889957, ht := by decide },
  { original := ⟨70436, by norm_num⟩, p := 889997, hp := Block70400.hp889997, r := 809921, t := 522765, hrt := by decide, hc1 := Block70400.hc1889997, hpExp := Block70400.hpExp889997, ht := by decide },
  { original := ⟨70437, by norm_num⟩, p := 890003, hp := Block70400.hp890003, r := 392725, t := 69877, hrt := by decide, hc1 := Block70400.hc1890003, hpExp := Block70400.hpExp890003, ht := by decide },
  { original := ⟨70438, by norm_num⟩, p := 890011, hp := Block70400.hp890011, r := 508211, t := 370774, hrt := by decide, hc1 := Block70400.hc1890011, hpExp := Block70400.hpExp890011, ht := by decide },
  { original := ⟨70439, by norm_num⟩, p := 890053, hp := Block70400.hp890053, r := 626011, t := 596202, hrt := by decide, hc1 := Block70400.hc1890053, hpExp := Block70400.hpExp890053, ht := by decide },
  { original := ⟨70440, by norm_num⟩, p := 890063, hp := Block70400.hp890063, r := 395142, t := 319887, hrt := by decide, hc1 := Block70400.hc1890063, hpExp := Block70400.hpExp890063, ht := by decide },
  { original := ⟨70441, by norm_num⟩, p := 890063, hp := Block70400.hp890063, r := 595890, t := 433886, hrt := by decide, hc1 := Block70400.hc1890063, hpExp := Block70400.hpExp890063, ht := by decide },
  { original := ⟨70442, by norm_num⟩, p := 890063, hp := Block70400.hp890063, r := 705846, t := 136290, hrt := by decide, hc1 := Block70400.hc1890063, hpExp := Block70400.hpExp890063, ht := by decide },
  { original := ⟨70443, by norm_num⟩, p := 890107, hp := Block70400.hp890107, r := 207226, t := 755666, hrt := by decide, hc1 := Block70400.hc1890107, hpExp := Block70400.hpExp890107, ht := by decide },
  { original := ⟨70444, by norm_num⟩, p := 890107, hp := Block70400.hp890107, r := 258192, t := 104149, hrt := by decide, hc1 := Block70400.hc1890107, hpExp := Block70400.hpExp890107, ht := by decide },
  { original := ⟨70445, by norm_num⟩, p := 890107, hp := Block70400.hp890107, r := 775293, t := 30292, hrt := by decide, hc1 := Block70400.hc1890107, hpExp := Block70400.hpExp890107, ht := by decide },
  { original := ⟨70446, by norm_num⟩, p := 890117, hp := Block70400.hp890117, r := 725593, t := 437344, hrt := by decide, hc1 := Block70400.hc1890117, hpExp := Block70400.hpExp890117, ht := by decide },
  { original := ⟨70447, by norm_num⟩, p := 890129, hp := Block70400.hp890129, r := 368438, t := 280876, hrt := by decide, hc1 := Block70400.hc1890129, hpExp := Block70400.hpExp890129, ht := by decide },
  { original := ⟨70448, by norm_num⟩, p := 890147, hp := Block70400.hp890147, r := 602062, t := 321186, hrt := by decide, hc1 := Block70400.hc1890147, hpExp := Block70400.hpExp890147, ht := by decide },
  { original := ⟨70449, by norm_num⟩, p := 890159, hp := Block70400.hp890159, r := 678658, t := 549943, hrt := by decide, hc1 := Block70400.hc1890159, hpExp := Block70400.hpExp890159, ht := by decide },
  { original := ⟨70450, by norm_num⟩, p := 890177, hp := Block70400.hp890177, r := 648936, t := 422287, hrt := by decide, hc1 := Block70400.hc1890177, hpExp := Block70400.hpExp890177, ht := by decide },
  { original := ⟨70451, by norm_num⟩, p := 890231, hp := Block70400.hp890231, r := 648721, t := 757127, hrt := by decide, hc1 := Block70400.hc1890231, hpExp := Block70400.hpExp890231, ht := by decide },
  { original := ⟨70452, by norm_num⟩, p := 890287, hp := Block70400.hp890287, r := 96744, t := 750486, hrt := by decide, hc1 := Block70400.hc1890287, hpExp := Block70400.hpExp890287, ht := by decide },
  { original := ⟨70453, by norm_num⟩, p := 890287, hp := Block70400.hp890287, r := 790553, t := 622425, hrt := by decide, hc1 := Block70400.hc1890287, hpExp := Block70400.hpExp890287, ht := by decide },
  { original := ⟨70454, by norm_num⟩, p := 890287, hp := Block70400.hp890287, r := 875271, t := 407663, hrt := by decide, hc1 := Block70400.hc1890287, hpExp := Block70400.hpExp890287, ht := by decide },
  { original := ⟨70455, by norm_num⟩, p := 890291, hp := Block70400.hp890291, r := 519724, t := 64925, hrt := by decide, hc1 := Block70400.hc1890291, hpExp := Block70400.hpExp890291, ht := by decide },
  { original := ⟨70456, by norm_num⟩, p := 890303, hp := Block70400.hp890303, r := 197929, t := 289224, hrt := by decide, hc1 := Block70400.hc1890303, hpExp := Block70400.hpExp890303, ht := by decide },
  { original := ⟨70457, by norm_num⟩, p := 890333, hp := Block70400.hp890333, r := 342728, t := 861850, hrt := by decide, hc1 := Block70400.hc1890333, hpExp := Block70400.hpExp890333, ht := by decide },
  { original := ⟨70458, by norm_num⟩, p := 890371, hp := Block70400.hp890371, r := 127308, t := 776277, hrt := by decide, hc1 := Block70400.hc1890371, hpExp := Block70400.hpExp890371, ht := by decide },
  { original := ⟨70459, by norm_num⟩, p := 890371, hp := Block70400.hp890371, r := 263926, t := 383286, hrt := by decide, hc1 := Block70400.hc1890371, hpExp := Block70400.hpExp890371, ht := by decide },
  { original := ⟨70460, by norm_num⟩, p := 890371, hp := Block70400.hp890371, r := 852497, t := 621179, hrt := by decide, hc1 := Block70400.hc1890371, hpExp := Block70400.hpExp890371, ht := by decide },
  { original := ⟨70461, by norm_num⟩, p := 890419, hp := Block70400.hp890419, r := 26217, t := 506852, hrt := by decide, hc1 := Block70400.hc1890419, hpExp := Block70400.hpExp890419, ht := by decide },
  { original := ⟨70462, by norm_num⟩, p := 890419, hp := Block70400.hp890419, r := 344730, t := 573577, hrt := by decide, hc1 := Block70400.hc1890419, hpExp := Block70400.hpExp890419, ht := by decide },
  { original := ⟨70463, by norm_num⟩, p := 890419, hp := Block70400.hp890419, r := 418529, t := 700409, hrt := by decide, hc1 := Block70400.hc1890419, hpExp := Block70400.hpExp890419, ht := by decide },
  { original := ⟨70464, by norm_num⟩, p := 890429, hp := Block70400.hp890429, r := 194912, t := 22681, hrt := by decide, hc1 := Block70400.hc1890429, hpExp := Block70400.hpExp890429, ht := by decide },
  { original := ⟨70465, by norm_num⟩, p := 890437, hp := Block70400.hp890437, r := 419741, t := 89045, hrt := by decide, hc1 := Block70400.hc1890437, hpExp := Block70400.hpExp890437, ht := by decide },
  { original := ⟨70466, by norm_num⟩, p := 890437, hp := Block70400.hp890437, r := 518978, t := 760575, hrt := by decide, hc1 := Block70400.hc1890437, hpExp := Block70400.hpExp890437, ht := by decide },
  { original := ⟨70467, by norm_num⟩, p := 890437, hp := Block70400.hp890437, r := 766105, t := 40817, hrt := by decide, hc1 := Block70400.hc1890437, hpExp := Block70400.hpExp890437, ht := by decide },
  { original := ⟨70468, by norm_num⟩, p := 890441, hp := Block70400.hp890441, r := 176588, t := 434821, hrt := by decide, hc1 := Block70400.hc1890441, hpExp := Block70400.hpExp890441, ht := by decide },
  { original := ⟨70469, by norm_num⟩, p := 890467, hp := Block70400.hp890467, r := 774044, t := 764834, hrt := by decide, hc1 := Block70400.hc1890467, hpExp := Block70400.hpExp890467, ht := by decide },
  { original := ⟨70470, by norm_num⟩, p := 890543, hp := Block70400.hp890543, r := 616601, t := 833438, hrt := by decide, hc1 := Block70400.hc1890543, hpExp := Block70400.hpExp890543, ht := by decide },
  { original := ⟨70471, by norm_num⟩, p := 890551, hp := Block70400.hp890551, r := 780230, t := 601754, hrt := by decide, hc1 := Block70400.hc1890551, hpExp := Block70400.hpExp890551, ht := by decide },
  { original := ⟨70472, by norm_num⟩, p := 890597, hp := Block70400.hp890597, r := 446782, t := 781082, hrt := by decide, hc1 := Block70400.hc1890597, hpExp := Block70400.hpExp890597, ht := by decide },
  { original := ⟨70473, by norm_num⟩, p := 890609, hp := Block70400.hp890609, r := 334651, t := 323234, hrt := by decide, hc1 := Block70400.hc1890609, hpExp := Block70400.hpExp890609, ht := by decide },
  { original := ⟨70474, by norm_num⟩, p := 890657, hp := Block70400.hp890657, r := 101696, t := 391500, hrt := by decide, hc1 := Block70400.hc1890657, hpExp := Block70400.hpExp890657, ht := by decide },
  { original := ⟨70475, by norm_num⟩, p := 890671, hp := Block70400.hp890671, r := 236939, t := 710160, hrt := by decide, hc1 := Block70400.hc1890671, hpExp := Block70400.hpExp890671, ht := by decide },
  { original := ⟨70476, by norm_num⟩, p := 890671, hp := Block70400.hp890671, r := 287030, t := 307181, hrt := by decide, hc1 := Block70400.hc1890671, hpExp := Block70400.hpExp890671, ht := by decide },
  { original := ⟨70477, by norm_num⟩, p := 890671, hp := Block70400.hp890671, r := 737394, t := 764001, hrt := by decide, hc1 := Block70400.hc1890671, hpExp := Block70400.hpExp890671, ht := by decide },
  { original := ⟨70478, by norm_num⟩, p := 890683, hp := Block70400.hp890683, r := 332578, t := 707926, hrt := by decide, hc1 := Block70400.hc1890683, hpExp := Block70400.hpExp890683, ht := by decide },
  { original := ⟨70479, by norm_num⟩, p := 890711, hp := Block70400.hp890711, r := 338295, t := 93066, hrt := by decide, hc1 := Block70400.hc1890711, hpExp := Block70400.hpExp890711, ht := by decide },
  { original := ⟨70480, by norm_num⟩, p := 890711, hp := Block70400.hp890711, r := 477680, t := 866655, hrt := by decide, hc1 := Block70400.hc1890711, hpExp := Block70400.hpExp890711, ht := by decide },
  { original := ⟨70481, by norm_num⟩, p := 890711, hp := Block70400.hp890711, r := 540594, t := 821701, hrt := by decide, hc1 := Block70400.hc1890711, hpExp := Block70400.hpExp890711, ht := by decide },
  { original := ⟨70482, by norm_num⟩, p := 890737, hp := Block70400.hp890737, r := 220943, t := 7748, hrt := by decide, hc1 := Block70400.hc1890737, hpExp := Block70400.hpExp890737, ht := by decide },
  { original := ⟨70483, by norm_num⟩, p := 890761, hp := Block70400.hp890761, r := 408309, t := 294140, hrt := by decide, hc1 := Block70400.hc1890761, hpExp := Block70400.hpExp890761, ht := by decide },
  { original := ⟨70484, by norm_num⟩, p := 890761, hp := Block70400.hp890761, r := 557566, t := 296445, hrt := by decide, hc1 := Block70400.hc1890761, hpExp := Block70400.hpExp890761, ht := by decide },
  { original := ⟨70485, by norm_num⟩, p := 890761, hp := Block70400.hp890761, r := 792592, t := 300176, hrt := by decide, hc1 := Block70400.hc1890761, hpExp := Block70400.hpExp890761, ht := by decide },
  { original := ⟨70486, by norm_num⟩, p := 890803, hp := Block70400.hp890803, r := 72274, t := 638284, hrt := by decide, hc1 := Block70400.hc1890803, hpExp := Block70400.hpExp890803, ht := by decide },
  { original := ⟨70487, by norm_num⟩, p := 890821, hp := Block70400.hp890821, r := 120586, t := 889752, hrt := by decide, hc1 := Block70400.hc1890821, hpExp := Block70400.hpExp890821, ht := by decide },
  { original := ⟨70488, by norm_num⟩, p := 890833, hp := Block70400.hp890833, r := 164037, t := 494320, hrt := by decide, hc1 := Block70400.hc1890833, hpExp := Block70400.hpExp890833, ht := by decide },
  { original := ⟨70489, by norm_num⟩, p := 890833, hp := Block70400.hp890833, r := 639574, t := 193621, hrt := by decide, hc1 := Block70400.hc1890833, hpExp := Block70400.hpExp890833, ht := by decide },
  { original := ⟨70490, by norm_num⟩, p := 890833, hp := Block70400.hp890833, r := 789372, t := 202892, hrt := by decide, hc1 := Block70400.hc1890833, hpExp := Block70400.hpExp890833, ht := by decide },
  { original := ⟨70491, by norm_num⟩, p := 890867, hp := Block70400.hp890867, r := 778418, t := 278913, hrt := by decide, hc1 := Block70400.hc1890867, hpExp := Block70400.hpExp890867, ht := by decide },
  { original := ⟨70492, by norm_num⟩, p := 890881, hp := Block70400.hp890881, r := 114588, t := 260329, hrt := by decide, hc1 := Block70400.hc1890881, hpExp := Block70400.hpExp890881, ht := by decide },
  { original := ⟨70493, by norm_num⟩, p := 890887, hp := Block70400.hp890887, r := 539259, t := 766184, hrt := by decide, hc1 := Block70400.hc1890887, hpExp := Block70400.hpExp890887, ht := by decide },
  { original := ⟨70494, by norm_num⟩, p := 890893, hp := Block70400.hp890893, r := 86114, t := 847362, hrt := by decide, hc1 := Block70400.hc1890893, hpExp := Block70400.hpExp890893, ht := by decide },
  { original := ⟨70495, by norm_num⟩, p := 890963, hp := Block70400.hp890963, r := 180409, t := 276519, hrt := by decide, hc1 := Block70400.hc1890963, hpExp := Block70400.hpExp890963, ht := by decide },
  { original := ⟨70496, by norm_num⟩, p := 890969, hp := Block70400.hp890969, r := 274699, t := 785882, hrt := by decide, hc1 := Block70400.hc1890969, hpExp := Block70400.hpExp890969, ht := by decide },
  { original := ⟨70497, by norm_num⟩, p := 890969, hp := Block70400.hp890969, r := 736230, t := 655297, hrt := by decide, hc1 := Block70400.hc1890969, hpExp := Block70400.hpExp890969, ht := by decide },
  { original := ⟨70498, by norm_num⟩, p := 890969, hp := Block70400.hp890969, r := 845614, t := 340759, hrt := by decide, hc1 := Block70400.hc1890969, hpExp := Block70400.hpExp890969, ht := by decide },
  { original := ⟨70499, by norm_num⟩, p := 890999, hp := Block70400.hp890999, r := 14759, t := 403579, hrt := by decide, hc1 := Block70400.hc1890999, hpExp := Block70400.hpExp890999, ht := by decide },
  { original := ⟨70500, by norm_num⟩, p := 890999, hp := Block70400.hp890999, r := 170560, t := 87313, hrt := by decide, hc1 := Block70400.hc1890999, hpExp := Block70400.hpExp890999, ht := by decide },
  { original := ⟨70501, by norm_num⟩, p := 890999, hp := Block70400.hp890999, r := 209986, t := 400107, hrt := by decide, hc1 := Block70400.hc1890999, hpExp := Block70400.hpExp890999, ht := by decide },
  { original := ⟨70502, by norm_num⟩, p := 891001, hp := Block70400.hp891001, r := 59516, t := 326728, hrt := by decide, hc1 := Block70400.hc1891001, hpExp := Block70400.hpExp891001, ht := by decide },
  { original := ⟨70503, by norm_num⟩, p := 891001, hp := Block70400.hp891001, r := 242954, t := 155807, hrt := by decide, hc1 := Block70400.hc1891001, hpExp := Block70400.hpExp891001, ht := by decide },
  { original := ⟨70504, by norm_num⟩, p := 891001, hp := Block70400.hp891001, r := 662538, t := 408466, hrt := by decide, hc1 := Block70400.hc1891001, hpExp := Block70400.hpExp891001, ht := by decide },
  { original := ⟨70505, by norm_num⟩, p := 891017, hp := Block70400.hp891017, r := 763715, t := 99051, hrt := by decide, hc1 := Block70400.hc1891017, hpExp := Block70400.hpExp891017, ht := by decide },
  { original := ⟨70506, by norm_num⟩, p := 891047, hp := Block70400.hp891047, r := 434052, t := 814086, hrt := by decide, hc1 := Block70400.hc1891047, hpExp := Block70400.hpExp891047, ht := by decide },
  { original := ⟨70507, by norm_num⟩, p := 891061, hp := Block70400.hp891061, r := 773140, t := 513902, hrt := by decide, hc1 := Block70400.hc1891061, hpExp := Block70400.hpExp891061, ht := by decide },
  { original := ⟨70508, by norm_num⟩, p := 891091, hp := Block70400.hp891091, r := 26728, t := 311134, hrt := by decide, hc1 := Block70400.hc1891091, hpExp := Block70400.hpExp891091, ht := by decide },
  { original := ⟨70509, by norm_num⟩, p := 891103, hp := Block70400.hp891103, r := 859060, t := 373886, hrt := by decide, hc1 := Block70400.hc1891103, hpExp := Block70400.hpExp891103, ht := by decide },
  { original := ⟨70510, by norm_num⟩, p := 891133, hp := Block70400.hp891133, r := 874238, t := 127122, hrt := by decide, hc1 := Block70400.hc1891133, hpExp := Block70400.hpExp891133, ht := by decide },
  { original := ⟨70511, by norm_num⟩, p := 891161, hp := Block70400.hp891161, r := 259332, t := 24424, hrt := by decide, hc1 := Block70400.hc1891161, hpExp := Block70400.hpExp891161, ht := by decide },
  { original := ⟨70512, by norm_num⟩, p := 891161, hp := Block70400.hp891161, r := 320135, t := 287564, hrt := by decide, hc1 := Block70400.hc1891161, hpExp := Block70400.hpExp891161, ht := by decide },
  { original := ⟨70513, by norm_num⟩, p := 891161, hp := Block70400.hp891161, r := 590962, t := 579173, hrt := by decide, hc1 := Block70400.hc1891161, hpExp := Block70400.hpExp891161, ht := by decide },
  { original := ⟨70514, by norm_num⟩, p := 891173, hp := Block70400.hp891173, r := 30615, t := 97097, hrt := by decide, hc1 := Block70400.hc1891173, hpExp := Block70400.hpExp891173, ht := by decide },
  { original := ⟨70515, by norm_num⟩, p := 891179, hp := Block70400.hp891179, r := 878816, t := 427358, hrt := by decide, hc1 := Block70400.hc1891179, hpExp := Block70400.hpExp891179, ht := by decide },
  { original := ⟨70516, by norm_num⟩, p := 891239, hp := Block70400.hp891239, r := 109625, t := 543477, hrt := by decide, hc1 := Block70400.hc1891239, hpExp := Block70400.hpExp891239, ht := by decide },
  { original := ⟨70517, by norm_num⟩, p := 891277, hp := Block70400.hp891277, r := 810586, t := 429954, hrt := by decide, hc1 := Block70400.hc1891277, hpExp := Block70400.hpExp891277, ht := by decide },
  { original := ⟨70518, by norm_num⟩, p := 891287, hp := Block70400.hp891287, r := 251328, t := 709143, hrt := by decide, hc1 := Block70400.hc1891287, hpExp := Block70400.hpExp891287, ht := by decide },
  { original := ⟨70519, by norm_num⟩, p := 891311, hp := Block70400.hp891311, r := 489287, t := 747239, hrt := by decide, hc1 := Block70400.hc1891311, hpExp := Block70400.hpExp891311, ht := by decide },
  { original := ⟨70520, by norm_num⟩, p := 891323, hp := Block70400.hp891323, r := 799516, t := 880142, hrt := by decide, hc1 := Block70400.hc1891323, hpExp := Block70400.hpExp891323, ht := by decide },
  { original := ⟨70521, by norm_num⟩, p := 891329, hp := Block70400.hp891329, r := 141875, t := 530609, hrt := by decide, hc1 := Block70400.hc1891329, hpExp := Block70400.hpExp891329, ht := by decide },
  { original := ⟨70522, by norm_num⟩, p := 891349, hp := Block70400.hp891349, r := 21613, t := 379608, hrt := by decide, hc1 := Block70400.hc1891349, hpExp := Block70400.hpExp891349, ht := by decide },
  { original := ⟨70523, by norm_num⟩, p := 891349, hp := Block70400.hp891349, r := 261995, t := 660890, hrt := by decide, hc1 := Block70400.hc1891349, hpExp := Block70400.hpExp891349, ht := by decide },
  { original := ⟨70524, by norm_num⟩, p := 891349, hp := Block70400.hp891349, r := 587629, t := 742200, hrt := by decide, hc1 := Block70400.hc1891349, hpExp := Block70400.hpExp891349, ht := by decide },
  { original := ⟨70525, by norm_num⟩, p := 891389, hp := Block70400.hp891389, r := 45556, t := 843927, hrt := by decide, hc1 := Block70400.hc1891389, hpExp := Block70400.hpExp891389, ht := by decide },
  { original := ⟨70526, by norm_num⟩, p := 891389, hp := Block70400.hp891389, r := 200144, t := 874302, hrt := by decide, hc1 := Block70400.hc1891389, hpExp := Block70400.hpExp891389, ht := by decide },
  { original := ⟨70527, by norm_num⟩, p := 891389, hp := Block70400.hp891389, r := 800144, t := 64549, hrt := by decide, hc1 := Block70400.hc1891389, hpExp := Block70400.hpExp891389, ht := by decide },
  { original := ⟨70528, by norm_num⟩, p := 891391, hp := Block70400.hp891391, r := 133437, t := 876008, hrt := by decide, hc1 := Block70400.hc1891391, hpExp := Block70400.hpExp891391, ht := by decide },
  { original := ⟨70529, by norm_num⟩, p := 891391, hp := Block70400.hp891391, r := 208235, t := 440648, hrt := by decide, hc1 := Block70400.hc1891391, hpExp := Block70400.hpExp891391, ht := by decide },
  { original := ⟨70530, by norm_num⟩, p := 891391, hp := Block70400.hp891391, r := 720568, t := 466126, hrt := by decide, hc1 := Block70400.hc1891391, hpExp := Block70400.hpExp891391, ht := by decide },
  { original := ⟨70531, by norm_num⟩, p := 891421, hp := Block70400.hp891421, r := 86100, t := 184425, hrt := by decide, hc1 := Block70400.hc1891421, hpExp := Block70400.hpExp891421, ht := by decide },
  { original := ⟨70532, by norm_num⟩, p := 891421, hp := Block70400.hp891421, r := 435256, t := 2218, hrt := by decide, hc1 := Block70400.hc1891421, hpExp := Block70400.hpExp891421, ht := by decide },
  { original := ⟨70533, by norm_num⟩, p := 891421, hp := Block70400.hp891421, r := 491787, t := 704778, hrt := by decide, hc1 := Block70400.hc1891421, hpExp := Block70400.hpExp891421, ht := by decide },
  { original := ⟨70534, by norm_num⟩, p := 891439, hp := Block70400.hp891439, r := 571411, t := 38241, hrt := by decide, hc1 := Block70400.hc1891439, hpExp := Block70400.hpExp891439, ht := by decide },
  { original := ⟨70535, by norm_num⟩, p := 891491, hp := Block70400.hp891491, r := 661396, t := 396641, hrt := by decide, hc1 := Block70400.hc1891491, hpExp := Block70400.hpExp891491, ht := by decide },
  { original := ⟨70536, by norm_num⟩, p := 891493, hp := Block70400.hp891493, r := 502550, t := 263723, hrt := by decide, hc1 := Block70400.hc1891493, hpExp := Block70400.hpExp891493, ht := by decide },
  { original := ⟨70537, by norm_num⟩, p := 891509, hp := Block70400.hp891509, r := 745503, t := 353078, hrt := by decide, hc1 := Block70400.hc1891509, hpExp := Block70400.hpExp891509, ht := by decide },
  { original := ⟨70538, by norm_num⟩, p := 891521, hp := Block70400.hp891521, r := 51875, t := 169955, hrt := by decide, hc1 := Block70400.hc1891521, hpExp := Block70400.hpExp891521, ht := by decide },
  { original := ⟨70539, by norm_num⟩, p := 891521, hp := Block70400.hp891521, r := 77023, t := 391802, hrt := by decide, hc1 := Block70400.hc1891521, hpExp := Block70400.hpExp891521, ht := by decide },
  { original := ⟨70540, by norm_num⟩, p := 891521, hp := Block70400.hp891521, r := 661131, t := 329764, hrt := by decide, hc1 := Block70400.hc1891521, hpExp := Block70400.hpExp891521, ht := by decide },
  { original := ⟨70541, by norm_num⟩, p := 891523, hp := Block70400.hp891523, r := 580286, t := 731834, hrt := by decide, hc1 := Block70400.hc1891523, hpExp := Block70400.hpExp891523, ht := by decide },
  { original := ⟨70542, by norm_num⟩, p := 891551, hp := Block70400.hp891551, r := 490043, t := 117637, hrt := by decide, hc1 := Block70400.hc1891551, hpExp := Block70400.hpExp891551, ht := by decide },
  { original := ⟨70543, by norm_num⟩, p := 891557, hp := Block70400.hp891557, r := 761299, t := 506170, hrt := by decide, hc1 := Block70400.hc1891557, hpExp := Block70400.hpExp891557, ht := by decide },
  { original := ⟨70544, by norm_num⟩, p := 891559, hp := Block70400.hp891559, r := 615369, t := 581177, hrt := by decide, hc1 := Block70400.hc1891559, hpExp := Block70400.hpExp891559, ht := by decide },
  { original := ⟨70545, by norm_num⟩, p := 891571, hp := Block70400.hp891571, r := 878879, t := 289079, hrt := by decide, hc1 := Block70400.hc1891571, hpExp := Block70400.hpExp891571, ht := by decide },
  { original := ⟨70546, by norm_num⟩, p := 891577, hp := Block70400.hp891577, r := 572077, t := 368986, hrt := by decide, hc1 := Block70400.hc1891577, hpExp := Block70400.hpExp891577, ht := by decide },
  { original := ⟨70547, by norm_num⟩, p := 891577, hp := Block70400.hp891577, r := 632836, t := 202904, hrt := by decide, hc1 := Block70400.hc1891577, hpExp := Block70400.hpExp891577, ht := by decide },
  { original := ⟨70548, by norm_num⟩, p := 891577, hp := Block70400.hp891577, r := 716627, t := 319687, hrt := by decide, hc1 := Block70400.hc1891577, hpExp := Block70400.hpExp891577, ht := by decide },
  { original := ⟨70549, by norm_num⟩, p := 891587, hp := Block70400.hp891587, r := 33832, t := 482520, hrt := by decide, hc1 := Block70400.hc1891587, hpExp := Block70400.hpExp891587, ht := by decide },
  { original := ⟨70550, by norm_num⟩, p := 891587, hp := Block70400.hp891587, r := 851399, t := 887961, hrt := by decide, hc1 := Block70400.hc1891587, hpExp := Block70400.hpExp891587, ht := by decide },
  { original := ⟨70551, by norm_num⟩, p := 891587, hp := Block70400.hp891587, r := 876930, t := 412693, hrt := by decide, hc1 := Block70400.hc1891587, hpExp := Block70400.hpExp891587, ht := by decide },
  { original := ⟨70552, by norm_num⟩, p := 891593, hp := Block70400.hp891593, r := 305063, t := 448670, hrt := by decide, hc1 := Block70400.hc1891593, hpExp := Block70400.hpExp891593, ht := by decide },
  { original := ⟨70553, by norm_num⟩, p := 891593, hp := Block70400.hp891593, r := 489459, t := 614128, hrt := by decide, hc1 := Block70400.hc1891593, hpExp := Block70400.hpExp891593, ht := by decide },
  { original := ⟨70554, by norm_num⟩, p := 891593, hp := Block70400.hp891593, r := 856416, t := 720388, hrt := by decide, hc1 := Block70400.hc1891593, hpExp := Block70400.hpExp891593, ht := by decide },
  { original := ⟨70555, by norm_num⟩, p := 891617, hp := Block70400.hp891617, r := 435012, t := 582376, hrt := by decide, hc1 := Block70400.hc1891617, hpExp := Block70400.hpExp891617, ht := by decide },
  { original := ⟨70556, by norm_num⟩, p := 891647, hp := Block70400.hp891647, r := 815005, t := 356474, hrt := by decide, hc1 := Block70400.hc1891647, hpExp := Block70400.hpExp891647, ht := by decide },
  { original := ⟨70557, by norm_num⟩, p := 891677, hp := Block70400.hp891677, r := 45868, t := 55805, hrt := by decide, hc1 := Block70400.hc1891677, hpExp := Block70400.hpExp891677, ht := by decide },
  { original := ⟨70558, by norm_num⟩, p := 891677, hp := Block70400.hp891677, r := 585019, t := 74123, hrt := by decide, hc1 := Block70400.hc1891677, hpExp := Block70400.hpExp891677, ht := by decide },
  { original := ⟨70559, by norm_num⟩, p := 891677, hp := Block70400.hp891677, r := 666014, t := 761749, hrt := by decide, hc1 := Block70400.hc1891677, hpExp := Block70400.hpExp891677, ht := by decide },
  { original := ⟨70560, by norm_num⟩, p := 891707, hp := Block70400.hp891707, r := 679675, t := 428715, hrt := by decide, hc1 := Block70400.hc1891707, hpExp := Block70400.hpExp891707, ht := by decide },
  { original := ⟨70561, by norm_num⟩, p := 891707, hp := Block70400.hp891707, r := 791243, t := 317068, hrt := by decide, hc1 := Block70400.hc1891707, hpExp := Block70400.hpExp891707, ht := by decide },
  { original := ⟨70562, by norm_num⟩, p := 891707, hp := Block70400.hp891707, r := 828055, t := 145924, hrt := by decide, hc1 := Block70400.hc1891707, hpExp := Block70400.hpExp891707, ht := by decide },
  { original := ⟨70563, by norm_num⟩, p := 891743, hp := Block70400.hp891743, r := 197310, t := 89011, hrt := by decide, hc1 := Block70400.hc1891743, hpExp := Block70400.hpExp891743, ht := by decide },
  { original := ⟨70564, by norm_num⟩, p := 891763, hp := Block70400.hp891763, r := 554254, t := 392340, hrt := by decide, hc1 := Block70400.hc1891763, hpExp := Block70400.hpExp891763, ht := by decide },
  { original := ⟨70565, by norm_num⟩, p := 891767, hp := Block70400.hp891767, r := 600255, t := 494679, hrt := by decide, hc1 := Block70400.hc1891767, hpExp := Block70400.hpExp891767, ht := by decide },
  { original := ⟨70566, by norm_num⟩, p := 891799, hp := Block70400.hp891799, r := 792948, t := 658612, hrt := by decide, hc1 := Block70400.hc1891799, hpExp := Block70400.hpExp891799, ht := by decide },
  { original := ⟨70567, by norm_num⟩, p := 891809, hp := Block70400.hp891809, r := 251611, t := 135399, hrt := by decide, hc1 := Block70400.hc1891809, hpExp := Block70400.hpExp891809, ht := by decide },
  { original := ⟨70568, by norm_num⟩, p := 891809, hp := Block70400.hp891809, r := 510845, t := 717371, hrt := by decide, hc1 := Block70400.hc1891809, hpExp := Block70400.hpExp891809, ht := by decide },
  { original := ⟨70569, by norm_num⟩, p := 891809, hp := Block70400.hp891809, r := 517643, t := 39039, hrt := by decide, hc1 := Block70400.hc1891809, hpExp := Block70400.hpExp891809, ht := by decide },
  { original := ⟨70570, by norm_num⟩, p := 891817, hp := Block70400.hp891817, r := 344228, t := 21126, hrt := by decide, hc1 := Block70400.hc1891817, hpExp := Block70400.hpExp891817, ht := by decide },
  { original := ⟨70571, by norm_num⟩, p := 891823, hp := Block70400.hp891823, r := 683348, t := 316372, hrt := by decide, hc1 := Block70400.hc1891823, hpExp := Block70400.hpExp891823, ht := by decide },
  { original := ⟨70572, by norm_num⟩, p := 891827, hp := Block70400.hp891827, r := 403285, t := 456688, hrt := by decide, hc1 := Block70400.hc1891827, hpExp := Block70400.hpExp891827, ht := by decide },
  { original := ⟨70573, by norm_num⟩, p := 891851, hp := Block70400.hp891851, r := 365187, t := 334484, hrt := by decide, hc1 := Block70400.hc1891851, hpExp := Block70400.hpExp891851, ht := by decide },
  { original := ⟨70574, by norm_num⟩, p := 891859, hp := Block70400.hp891859, r := 477428, t := 551316, hrt := by decide, hc1 := Block70400.hc1891859, hpExp := Block70400.hpExp891859, ht := by decide },
  { original := ⟨70575, by norm_num⟩, p := 891887, hp := Block70400.hp891887, r := 179940, t := 883709, hrt := by decide, hc1 := Block70400.hc1891887, hpExp := Block70400.hpExp891887, ht := by decide },
  { original := ⟨70576, by norm_num⟩, p := 891893, hp := Block70400.hp891893, r := 270476, t := 68391, hrt := by decide, hc1 := Block70400.hc1891893, hpExp := Block70400.hpExp891893, ht := by decide },
  { original := ⟨70577, by norm_num⟩, p := 891893, hp := Block70400.hp891893, r := 309441, t := 73598, hrt := by decide, hc1 := Block70400.hc1891893, hpExp := Block70400.hpExp891893, ht := by decide },
  { original := ⟨70578, by norm_num⟩, p := 891893, hp := Block70400.hp891893, r := 679497, t := 749904, hrt := by decide, hc1 := Block70400.hc1891893, hpExp := Block70400.hpExp891893, ht := by decide },
  { original := ⟨70579, by norm_num⟩, p := 891899, hp := Block70400.hp891899, r := 688323, t := 282995, hrt := by decide, hc1 := Block70400.hc1891899, hpExp := Block70400.hpExp891899, ht := by decide },
  { original := ⟨70580, by norm_num⟩, p := 891907, hp := Block70400.hp891907, r := 572738, t := 766223, hrt := by decide, hc1 := Block70400.hc1891907, hpExp := Block70400.hpExp891907, ht := by decide },
  { original := ⟨70581, by norm_num⟩, p := 891923, hp := Block70400.hp891923, r := 17283, t := 179295, hrt := by decide, hc1 := Block70400.hc1891923, hpExp := Block70400.hpExp891923, ht := by decide },
  { original := ⟨70582, by norm_num⟩, p := 891983, hp := Block70400.hp891983, r := 731727, t := 158933, hrt := by decide, hc1 := Block70400.hc1891983, hpExp := Block70400.hpExp891983, ht := by decide },
  { original := ⟨70583, by norm_num⟩, p := 891991, hp := Block70400.hp891991, r := 469388, t := 289572, hrt := by decide, hc1 := Block70400.hc1891991, hpExp := Block70400.hpExp891991, ht := by decide },
  { original := ⟨70584, by norm_num⟩, p := 891991, hp := Block70400.hp891991, r := 478704, t := 387802, hrt := by decide, hc1 := Block70400.hc1891991, hpExp := Block70400.hpExp891991, ht := by decide },
  { original := ⟨70585, by norm_num⟩, p := 891991, hp := Block70400.hp891991, r := 702099, t := 214617, hrt := by decide, hc1 := Block70400.hc1891991, hpExp := Block70400.hpExp891991, ht := by decide },
  { original := ⟨70586, by norm_num⟩, p := 891997, hp := Block70400.hp891997, r := 594646, t := 661541, hrt := by decide, hc1 := Block70400.hc1891997, hpExp := Block70400.hpExp891997, ht := by decide },
  { original := ⟨70587, by norm_num⟩, p := 892019, hp := Block70400.hp892019, r := 598490, t := 842828, hrt := by decide, hc1 := Block70400.hc1892019, hpExp := Block70400.hpExp892019, ht := by decide },
  { original := ⟨70588, by norm_num⟩, p := 892027, hp := Block70400.hp892027, r := 620185, t := 825742, hrt := by decide, hc1 := Block70400.hc1892027, hpExp := Block70400.hpExp892027, ht := by decide },
  { original := ⟨70589, by norm_num⟩, p := 892049, hp := Block70400.hp892049, r := 691939, t := 341061, hrt := by decide, hc1 := Block70400.hc1892049, hpExp := Block70400.hpExp892049, ht := by decide },
  { original := ⟨70590, by norm_num⟩, p := 892057, hp := Block70400.hp892057, r := 514013, t := 53867, hrt := by decide, hc1 := Block70400.hc1892057, hpExp := Block70400.hpExp892057, ht := by decide },
  { original := ⟨70591, by norm_num⟩, p := 892079, hp := Block70400.hp892079, r := 545412, t := 536882, hrt := by decide, hc1 := Block70400.hc1892079, hpExp := Block70400.hpExp892079, ht := by decide },
  { original := ⟨70592, by norm_num⟩, p := 892091, hp := Block70400.hp892091, r := 453755, t := 545524, hrt := by decide, hc1 := Block70400.hc1892091, hpExp := Block70400.hpExp892091, ht := by decide },
  { original := ⟨70593, by norm_num⟩, p := 892093, hp := Block70400.hp892093, r := 74270, t := 608934, hrt := by decide, hc1 := Block70400.hc1892093, hpExp := Block70400.hpExp892093, ht := by decide },
  { original := ⟨70594, by norm_num⟩, p := 892093, hp := Block70400.hp892093, r := 651791, t := 25269, hrt := by decide, hc1 := Block70400.hc1892093, hpExp := Block70400.hpExp892093, ht := by decide },
  { original := ⟨70595, by norm_num⟩, p := 892093, hp := Block70400.hp892093, r := 824341, t := 257890, hrt := by decide, hc1 := Block70400.hc1892093, hpExp := Block70400.hpExp892093, ht := by decide },
  { original := ⟨70596, by norm_num⟩, p := 892097, hp := Block70400.hp892097, r := 259249, t := 837316, hrt := by decide, hc1 := Block70400.hc1892097, hpExp := Block70400.hpExp892097, ht := by decide },
  { original := ⟨70597, by norm_num⟩, p := 892141, hp := Block70400.hp892141, r := 326038, t := 198825, hrt := by decide, hc1 := Block70400.hc1892141, hpExp := Block70400.hpExp892141, ht := by decide },
  { original := ⟨70598, by norm_num⟩, p := 892141, hp := Block70400.hp892141, r := 596704, t := 330944, hrt := by decide, hc1 := Block70400.hc1892141, hpExp := Block70400.hpExp892141, ht := by decide },
  { original := ⟨70599, by norm_num⟩, p := 892141, hp := Block70400.hp892141, r := 647037, t := 362372, hrt := by decide, hc1 := Block70400.hc1892141, hpExp := Block70400.hpExp892141, ht := by decide },
  { original := ⟨70600, by norm_num⟩, p := 892153, hp := Block70400.hp892153, r := 847843, t := 525866, hrt := by decide, hc1 := Block70400.hc1892153, hpExp := Block70400.hpExp892153, ht := by decide },
  { original := ⟨70601, by norm_num⟩, p := 892159, hp := Block70400.hp892159, r := 382397, t := 86295, hrt := by decide, hc1 := Block70400.hc1892159, hpExp := Block70400.hpExp892159, ht := by decide },
  { original := ⟨70602, by norm_num⟩, p := 892169, hp := Block70400.hp892169, r := 681577, t := 112285, hrt := by decide, hc1 := Block70400.hc1892169, hpExp := Block70400.hpExp892169, ht := by decide },
  { original := ⟨70603, by norm_num⟩, p := 892189, hp := Block70400.hp892189, r := 818741, t := 120447, hrt := by decide, hc1 := Block70400.hc1892189, hpExp := Block70400.hpExp892189, ht := by decide },
  { original := ⟨70604, by norm_num⟩, p := 892219, hp := Block70400.hp892219, r := 364411, t := 776921, hrt := by decide, hc1 := Block70400.hc1892219, hpExp := Block70400.hpExp892219, ht := by decide },
  { original := ⟨70605, by norm_num⟩, p := 892237, hp := Block70400.hp892237, r := 145244, t := 341161, hrt := by decide, hc1 := Block70400.hc1892237, hpExp := Block70400.hpExp892237, ht := by decide },
  { original := ⟨70606, by norm_num⟩, p := 892237, hp := Block70400.hp892237, r := 190801, t := 701150, hrt := by decide, hc1 := Block70400.hc1892237, hpExp := Block70400.hpExp892237, ht := by decide },
  { original := ⟨70607, by norm_num⟩, p := 892237, hp := Block70400.hp892237, r := 255882, t := 742163, hrt := by decide, hc1 := Block70400.hc1892237, hpExp := Block70400.hpExp892237, ht := by decide },
  { original := ⟨70608, by norm_num⟩, p := 892249, hp := Block70400.hp892249, r := 462443, t := 887420, hrt := by decide, hc1 := Block70400.hc1892249, hpExp := Block70400.hpExp892249, ht := by decide },
  { original := ⟨70609, by norm_num⟩, p := 892253, hp := Block70400.hp892253, r := 607698, t := 96717, hrt := by decide, hc1 := Block70400.hc1892253, hpExp := Block70400.hpExp892253, ht := by decide },
  { original := ⟨70610, by norm_num⟩, p := 892267, hp := Block70400.hp892267, r := 822131, t := 118286, hrt := by decide, hc1 := Block70400.hc1892267, hpExp := Block70400.hpExp892267, ht := by decide },
  { original := ⟨70611, by norm_num⟩, p := 892271, hp := Block70400.hp892271, r := 411074, t := 237102, hrt := by decide, hc1 := Block70400.hc1892271, hpExp := Block70400.hpExp892271, ht := by decide },
  { original := ⟨70612, by norm_num⟩, p := 892291, hp := Block70400.hp892291, r := 359683, t := 632684, hrt := by decide, hc1 := Block70400.hc1892291, hpExp := Block70400.hpExp892291, ht := by decide },
  { original := ⟨70613, by norm_num⟩, p := 892291, hp := Block70400.hp892291, r := 478429, t := 835521, hrt := by decide, hc1 := Block70400.hc1892291, hpExp := Block70400.hpExp892291, ht := by decide },
  { original := ⟨70614, by norm_num⟩, p := 892291, hp := Block70400.hp892291, r := 658066, t := 316377, hrt := by decide, hc1 := Block70400.hc1892291, hpExp := Block70400.hpExp892291, ht := by decide },
  { original := ⟨70615, by norm_num⟩, p := 892357, hp := Block70400.hp892357, r := 615967, t := 99346, hrt := by decide, hc1 := Block70400.hc1892357, hpExp := Block70400.hpExp892357, ht := by decide },
  { original := ⟨70616, by norm_num⟩, p := 892387, hp := Block70400.hp892387, r := 327703, t := 348595, hrt := by decide, hc1 := Block70400.hc1892387, hpExp := Block70400.hpExp892387, ht := by decide },
  { original := ⟨70617, by norm_num⟩, p := 892391, hp := Block70400.hp892391, r := 293795, t := 804929, hrt := by decide, hc1 := Block70400.hc1892391, hpExp := Block70400.hpExp892391, ht := by decide },
  { original := ⟨70618, by norm_num⟩, p := 892433, hp := Block70400.hp892433, r := 187393, t := 674234, hrt := by decide, hc1 := Block70400.hc1892433, hpExp := Block70400.hpExp892433, ht := by decide },
  { original := ⟨70619, by norm_num⟩, p := 892513, hp := Block70400.hp892513, r := 247649, t := 390268, hrt := by decide, hc1 := Block70400.hc1892513, hpExp := Block70400.hpExp892513, ht := by decide },
  { original := ⟨70620, by norm_num⟩, p := 892531, hp := Block70400.hp892531, r := 701443, t := 237580, hrt := by decide, hc1 := Block70400.hc1892531, hpExp := Block70400.hpExp892531, ht := by decide },
  { original := ⟨70621, by norm_num⟩, p := 892547, hp := Block70400.hp892547, r := 363040, t := 390089, hrt := by decide, hc1 := Block70400.hc1892547, hpExp := Block70400.hpExp892547, ht := by decide },
  { original := ⟨70622, by norm_num⟩, p := 892553, hp := Block70400.hp892553, r := 320820, t := 751007, hrt := by decide, hc1 := Block70400.hc1892553, hpExp := Block70400.hpExp892553, ht := by decide },
  { original := ⟨70623, by norm_num⟩, p := 892559, hp := Block70400.hp892559, r := 860986, t := 320735, hrt := by decide, hc1 := Block70400.hc1892559, hpExp := Block70400.hpExp892559, ht := by decide },
  { original := ⟨70624, by norm_num⟩, p := 892579, hp := Block70400.hp892579, r := 657656, t := 426995, hrt := by decide, hc1 := Block70400.hc1892579, hpExp := Block70400.hpExp892579, ht := by decide },
  { original := ⟨70625, by norm_num⟩, p := 892609, hp := Block70400.hp892609, r := 74057, t := 689208, hrt := by decide, hc1 := Block70400.hc1892609, hpExp := Block70400.hpExp892609, ht := by decide },
  { original := ⟨70626, by norm_num⟩, p := 892627, hp := Block70400.hp892627, r := 619200, t := 210894, hrt := by decide, hc1 := Block70400.hc1892627, hpExp := Block70400.hpExp892627, ht := by decide },
  { original := ⟨70627, by norm_num⟩, p := 892643, hp := Block70400.hp892643, r := 201953, t := 868191, hrt := by decide, hc1 := Block70400.hc1892643, hpExp := Block70400.hpExp892643, ht := by decide },
  { original := ⟨70628, by norm_num⟩, p := 892643, hp := Block70400.hp892643, r := 842345, t := 547961, hrt := by decide, hc1 := Block70400.hc1892643, hpExp := Block70400.hpExp892643, ht := by decide },
  { original := ⟨70629, by norm_num⟩, p := 892643, hp := Block70400.hp892643, r := 854065, t := 369134, hrt := by decide, hc1 := Block70400.hc1892643, hpExp := Block70400.hpExp892643, ht := by decide },
  { original := ⟨70630, by norm_num⟩, p := 892657, hp := Block70400.hp892657, r := 461823, t := 840667, hrt := by decide, hc1 := Block70400.hc1892657, hpExp := Block70400.hpExp892657, ht := by decide },
  { original := ⟨70631, by norm_num⟩, p := 892709, hp := Block70400.hp892709, r := 473226, t := 566544, hrt := by decide, hc1 := Block70400.hc1892709, hpExp := Block70400.hpExp892709, ht := by decide },
  { original := ⟨70632, by norm_num⟩, p := 892747, hp := Block70400.hp892747, r := 349799, t := 510221, hrt := by decide, hc1 := Block70400.hc1892747, hpExp := Block70400.hpExp892747, ht := by decide },
  { original := ⟨70633, by norm_num⟩, p := 892763, hp := Block70400.hp892763, r := 477999, t := 221648, hrt := by decide, hc1 := Block70400.hc1892763, hpExp := Block70400.hpExp892763, ht := by decide },
  { original := ⟨70634, by norm_num⟩, p := 892763, hp := Block70400.hp892763, r := 648320, t := 767196, hrt := by decide, hc1 := Block70400.hc1892763, hpExp := Block70400.hpExp892763, ht := by decide },
  { original := ⟨70635, by norm_num⟩, p := 892763, hp := Block70400.hp892763, r := 670411, t := 796682, hrt := by decide, hc1 := Block70400.hc1892763, hpExp := Block70400.hpExp892763, ht := by decide },
  { original := ⟨70636, by norm_num⟩, p := 892777, hp := Block70400.hp892777, r := 415790, t := 613908, hrt := by decide, hc1 := Block70400.hc1892777, hpExp := Block70400.hpExp892777, ht := by decide },
  { original := ⟨70637, by norm_num⟩, p := 892781, hp := Block70400.hp892781, r := 267845, t := 647472, hrt := by decide, hc1 := Block70400.hc1892781, hpExp := Block70400.hpExp892781, ht := by decide },
  { original := ⟨70638, by norm_num⟩, p := 892783, hp := Block70400.hp892783, r := 156130, t := 697400, hrt := by decide, hc1 := Block70400.hc1892783, hpExp := Block70400.hpExp892783, ht := by decide },
  { original := ⟨70639, by norm_num⟩, p := 892817, hp := Block70400.hp892817, r := 217581, t := 554804, hrt := by decide, hc1 := Block70400.hc1892817, hpExp := Block70400.hpExp892817, ht := by decide },
  { original := ⟨70640, by norm_num⟩, p := 892817, hp := Block70400.hp892817, r := 348122, t := 797932, hrt := by decide, hc1 := Block70400.hc1892817, hpExp := Block70400.hpExp892817, ht := by decide },
  { original := ⟨70641, by norm_num⟩, p := 892817, hp := Block70400.hp892817, r := 795711, t := 432898, hrt := by decide, hc1 := Block70400.hc1892817, hpExp := Block70400.hpExp892817, ht := by decide },
  { original := ⟨70642, by norm_num⟩, p := 892841, hp := Block70400.hp892841, r := 655193, t := 582230, hrt := by decide, hc1 := Block70400.hc1892841, hpExp := Block70400.hpExp892841, ht := by decide },
  { original := ⟨70643, by norm_num⟩, p := 892861, hp := Block70400.hp892861, r := 162039, t := 477853, hrt := by decide, hc1 := Block70400.hc1892861, hpExp := Block70400.hpExp892861, ht := by decide },
  { original := ⟨70644, by norm_num⟩, p := 892901, hp := Block70400.hp892901, r := 299269, t := 190233, hrt := by decide, hc1 := Block70400.hc1892901, hpExp := Block70400.hpExp892901, ht := by decide },
  { original := ⟨70645, by norm_num⟩, p := 892901, hp := Block70400.hp892901, r := 519929, t := 777794, hrt := by decide, hc1 := Block70400.hc1892901, hpExp := Block70400.hpExp892901, ht := by decide },
  { original := ⟨70646, by norm_num⟩, p := 892901, hp := Block70400.hp892901, r := 735974, t := 817775, hrt := by decide, hc1 := Block70400.hc1892901, hpExp := Block70400.hpExp892901, ht := by decide },
  { original := ⟨70647, by norm_num⟩, p := 892933, hp := Block70400.hp892933, r := 283403, t := 817642, hrt := by decide, hc1 := Block70400.hc1892933, hpExp := Block70400.hpExp892933, ht := by decide },
  { original := ⟨70648, by norm_num⟩, p := 892973, hp := Block70400.hp892973, r := 369457, t := 781178, hrt := by decide, hc1 := Block70400.hc1892973, hpExp := Block70400.hpExp892973, ht := by decide },
  { original := ⟨70649, by norm_num⟩, p := 892987, hp := Block70400.hp892987, r := 151388, t := 22204, hrt := by decide, hc1 := Block70400.hc1892987, hpExp := Block70400.hpExp892987, ht := by decide },
  { original := ⟨70650, by norm_num⟩, p := 892987, hp := Block70400.hp892987, r := 438524, t := 183547, hrt := by decide, hc1 := Block70400.hc1892987, hpExp := Block70400.hpExp892987, ht := by decide },
  { original := ⟨70651, by norm_num⟩, p := 892987, hp := Block70400.hp892987, r := 457375, t := 687236, hrt := by decide, hc1 := Block70400.hc1892987, hpExp := Block70400.hpExp892987, ht := by decide },
  { original := ⟨70652, by norm_num⟩, p := 892999, hp := Block70400.hp892999, r := 643402, t := 14923, hrt := by decide, hc1 := Block70400.hc1892999, hpExp := Block70400.hpExp892999, ht := by decide },
  { original := ⟨70653, by norm_num⟩, p := 893003, hp := Block70400.hp893003, r := 425226, t := 470076, hrt := by decide, hc1 := Block70400.hc1893003, hpExp := Block70400.hpExp893003, ht := by decide },
  { original := ⟨70654, by norm_num⟩, p := 893023, hp := Block70400.hp893023, r := 379436, t := 639262, hrt := by decide, hc1 := Block70400.hc1893023, hpExp := Block70400.hpExp893023, ht := by decide },
  { original := ⟨70655, by norm_num⟩, p := 893029, hp := Block70400.hp893029, r := 298032, t := 138960, hrt := by decide, hc1 := Block70400.hc1893029, hpExp := Block70400.hpExp893029, ht := by decide },
  { original := ⟨70656, by norm_num⟩, p := 893033, hp := Block70400.hp893033, r := 331608, t := 522849, hrt := by decide, hc1 := Block70400.hc1893033, hpExp := Block70400.hpExp893033, ht := by decide },
  { original := ⟨70657, by norm_num⟩, p := 893051, hp := Block70400.hp893051, r := 654771, t := 532821, hrt := by decide, hc1 := Block70400.hc1893051, hpExp := Block70400.hpExp893051, ht := by decide },
  { original := ⟨70658, by norm_num⟩, p := 893111, hp := Block70400.hp893111, r := 455300, t := 577574, hrt := by decide, hc1 := Block70400.hc1893111, hpExp := Block70400.hpExp893111, ht := by decide },
  { original := ⟨70659, by norm_num⟩, p := 893117, hp := Block70400.hp893117, r := 747361, t := 23360, hrt := by decide, hc1 := Block70400.hc1893117, hpExp := Block70400.hpExp893117, ht := by decide },
  { original := ⟨70660, by norm_num⟩, p := 893131, hp := Block70400.hp893131, r := 289411, t := 46404, hrt := by decide, hc1 := Block70400.hc1893131, hpExp := Block70400.hpExp893131, ht := by decide },
  { original := ⟨70661, by norm_num⟩, p := 893149, hp := Block70400.hp893149, r := 783035, t := 174174, hrt := by decide, hc1 := Block70400.hc1893149, hpExp := Block70400.hpExp893149, ht := by decide },
  { original := ⟨70662, by norm_num⟩, p := 893161, hp := Block70400.hp893161, r := 219732, t := 38868, hrt := by decide, hc1 := Block70400.hc1893161, hpExp := Block70400.hpExp893161, ht := by decide },
  { original := ⟨70663, by norm_num⟩, p := 893161, hp := Block70400.hp893161, r := 265049, t := 92818, hrt := by decide, hc1 := Block70400.hc1893161, hpExp := Block70400.hpExp893161, ht := by decide },
  { original := ⟨70664, by norm_num⟩, p := 893161, hp := Block70400.hp893161, r := 343640, t := 761475, hrt := by decide, hc1 := Block70400.hc1893161, hpExp := Block70400.hpExp893161, ht := by decide },
  { original := ⟨70665, by norm_num⟩, p := 893213, hp := Block70400.hp893213, r := 486824, t := 485822, hrt := by decide, hc1 := Block70400.hc1893213, hpExp := Block70400.hpExp893213, ht := by decide },
  { original := ⟨70666, by norm_num⟩, p := 893237, hp := Block70400.hp893237, r := 877712, t := 389409, hrt := by decide, hc1 := Block70400.hc1893237, hpExp := Block70400.hpExp893237, ht := by decide },
  { original := ⟨70667, by norm_num⟩, p := 893257, hp := Block70400.hp893257, r := 458775, t := 428233, hrt := by decide, hc1 := Block70400.hc1893257, hpExp := Block70400.hpExp893257, ht := by decide },
  { original := ⟨70668, by norm_num⟩, p := 893261, hp := Block70400.hp893261, r := 681313, t := 777496, hrt := by decide, hc1 := Block70400.hc1893261, hpExp := Block70400.hpExp893261, ht := by decide },
  { original := ⟨70669, by norm_num⟩, p := 893339, hp := Block70400.hp893339, r := 566587, t := 449387, hrt := by decide, hc1 := Block70400.hc1893339, hpExp := Block70400.hpExp893339, ht := by decide },
  { original := ⟨70670, by norm_num⟩, p := 893339, hp := Block70400.hp893339, r := 740757, t := 892162, hrt := by decide, hc1 := Block70400.hc1893339, hpExp := Block70400.hpExp893339, ht := by decide },
  { original := ⟨70671, by norm_num⟩, p := 893339, hp := Block70400.hp893339, r := 754949, t := 445129, hrt := by decide, hc1 := Block70400.hc1893339, hpExp := Block70400.hpExp893339, ht := by decide },
  { original := ⟨70672, by norm_num⟩, p := 893363, hp := Block70400.hp893363, r := 195024, t := 393854, hrt := by decide, hc1 := Block70400.hc1893363, hpExp := Block70400.hpExp893363, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime70400 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert70400 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert70400_original : CertSeq 70400 cert70400 := by intro i; fin_cases i <;> rfl

theorem cert70400_rawRoot (i : Fin 256) : rawEval (cert70400 i).p (cert70400 i).r = 0 := by
  exact cert_rawRoot (cert70400 i)

@[simp] theorem prime70400_absNorm (i : Fin 256) :
    (prime70400 i).asIdeal.absNorm = (cert70400 i).p := by
  simp [prime70400]

@[simp] theorem prime70400_inertiaDeg (i : Fin 256) :
    (prime70400 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime70400]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert70400_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert70400_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime70400_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime70400_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
