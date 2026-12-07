import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block39168
theorem hp470279 : Nat.Prime 470279 := by norm_num
theorem hc1470279 : (K28Cubic.c1 : ZMod 470279) ≠ 0 := by decide
theorem hpExp470279 : ¬ 470279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 470279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp470297 : Nat.Prime 470297 := by norm_num
theorem hc1470297 : (K28Cubic.c1 : ZMod 470297) ≠ 0 := by decide
theorem hpExp470297 : ¬ 470297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 470297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp470303 : Nat.Prime 470303 := by norm_num
theorem hc1470303 : (K28Cubic.c1 : ZMod 470303) ≠ 0 := by decide
theorem hpExp470303 : ¬ 470303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 470303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp470317 : Nat.Prime 470317 := by norm_num
theorem hc1470317 : (K28Cubic.c1 : ZMod 470317) ≠ 0 := by decide
theorem hpExp470317 : ¬ 470317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 470317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp470333 : Nat.Prime 470333 := by norm_num
theorem hc1470333 : (K28Cubic.c1 : ZMod 470333) ≠ 0 := by decide
theorem hpExp470333 : ¬ 470333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 470333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp470347 : Nat.Prime 470347 := by norm_num
theorem hc1470347 : (K28Cubic.c1 : ZMod 470347) ≠ 0 := by decide
theorem hpExp470347 : ¬ 470347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 470347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp470389 : Nat.Prime 470389 := by norm_num
theorem hc1470389 : (K28Cubic.c1 : ZMod 470389) ≠ 0 := by decide
theorem hpExp470389 : ¬ 470389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 470389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp470399 : Nat.Prime 470399 := by norm_num
theorem hc1470399 : (K28Cubic.c1 : ZMod 470399) ≠ 0 := by decide
theorem hpExp470399 : ¬ 470399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 470399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp470411 : Nat.Prime 470411 := by norm_num
theorem hc1470411 : (K28Cubic.c1 : ZMod 470411) ≠ 0 := by decide
theorem hpExp470411 : ¬ 470411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 470411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp470413 : Nat.Prime 470413 := by norm_num
theorem hc1470413 : (K28Cubic.c1 : ZMod 470413) ≠ 0 := by decide
theorem hpExp470413 : ¬ 470413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 470413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp470429 : Nat.Prime 470429 := by norm_num
theorem hc1470429 : (K28Cubic.c1 : ZMod 470429) ≠ 0 := by decide
theorem hpExp470429 : ¬ 470429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 470429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp470447 : Nat.Prime 470447 := by norm_num
theorem hc1470447 : (K28Cubic.c1 : ZMod 470447) ≠ 0 := by decide
theorem hpExp470447 : ¬ 470447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 470447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp470471 : Nat.Prime 470471 := by norm_num
theorem hc1470471 : (K28Cubic.c1 : ZMod 470471) ≠ 0 := by decide
theorem hpExp470471 : ¬ 470471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 470471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp470501 : Nat.Prime 470501 := by norm_num
theorem hc1470501 : (K28Cubic.c1 : ZMod 470501) ≠ 0 := by decide
theorem hpExp470501 : ¬ 470501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 470501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp470513 : Nat.Prime 470513 := by norm_num
theorem hc1470513 : (K28Cubic.c1 : ZMod 470513) ≠ 0 := by decide
theorem hpExp470513 : ¬ 470513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 470513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp470521 : Nat.Prime 470521 := by norm_num
theorem hc1470521 : (K28Cubic.c1 : ZMod 470521) ≠ 0 := by decide
theorem hpExp470521 : ¬ 470521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 470521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp470539 : Nat.Prime 470539 := by norm_num
theorem hc1470539 : (K28Cubic.c1 : ZMod 470539) ≠ 0 := by decide
theorem hpExp470539 : ¬ 470539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 470539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp470551 : Nat.Prime 470551 := by norm_num
theorem hc1470551 : (K28Cubic.c1 : ZMod 470551) ≠ 0 := by decide
theorem hpExp470551 : ¬ 470551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 470551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp470579 : Nat.Prime 470579 := by norm_num
theorem hc1470579 : (K28Cubic.c1 : ZMod 470579) ≠ 0 := by decide
theorem hpExp470579 : ¬ 470579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 470579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp470593 : Nat.Prime 470593 := by norm_num
theorem hc1470593 : (K28Cubic.c1 : ZMod 470593) ≠ 0 := by decide
theorem hpExp470593 : ¬ 470593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 470593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp470627 : Nat.Prime 470627 := by norm_num
theorem hc1470627 : (K28Cubic.c1 : ZMod 470627) ≠ 0 := by decide
theorem hpExp470627 : ¬ 470627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 470627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp470647 : Nat.Prime 470647 := by norm_num
theorem hc1470647 : (K28Cubic.c1 : ZMod 470647) ≠ 0 := by decide
theorem hpExp470647 : ¬ 470647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 470647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp470651 : Nat.Prime 470651 := by norm_num
theorem hc1470651 : (K28Cubic.c1 : ZMod 470651) ≠ 0 := by decide
theorem hpExp470651 : ¬ 470651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 470651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp470653 : Nat.Prime 470653 := by norm_num
theorem hc1470653 : (K28Cubic.c1 : ZMod 470653) ≠ 0 := by decide
theorem hpExp470653 : ¬ 470653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 470653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp470663 : Nat.Prime 470663 := by norm_num
theorem hc1470663 : (K28Cubic.c1 : ZMod 470663) ≠ 0 := by decide
theorem hpExp470663 : ¬ 470663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 470663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp470689 : Nat.Prime 470689 := by norm_num
theorem hc1470689 : (K28Cubic.c1 : ZMod 470689) ≠ 0 := by decide
theorem hpExp470689 : ¬ 470689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 470689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp470711 : Nat.Prime 470711 := by norm_num
theorem hc1470711 : (K28Cubic.c1 : ZMod 470711) ≠ 0 := by decide
theorem hpExp470711 : ¬ 470711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 470711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp470731 : Nat.Prime 470731 := by norm_num
theorem hc1470731 : (K28Cubic.c1 : ZMod 470731) ≠ 0 := by decide
theorem hpExp470731 : ¬ 470731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 470731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp470749 : Nat.Prime 470749 := by norm_num
theorem hc1470749 : (K28Cubic.c1 : ZMod 470749) ≠ 0 := by decide
theorem hpExp470749 : ¬ 470749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 470749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp470779 : Nat.Prime 470779 := by norm_num
theorem hc1470779 : (K28Cubic.c1 : ZMod 470779) ≠ 0 := by decide
theorem hpExp470779 : ¬ 470779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 470779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp470791 : Nat.Prime 470791 := by norm_num
theorem hc1470791 : (K28Cubic.c1 : ZMod 470791) ≠ 0 := by decide
theorem hpExp470791 : ¬ 470791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 470791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp470819 : Nat.Prime 470819 := by norm_num
theorem hc1470819 : (K28Cubic.c1 : ZMod 470819) ≠ 0 := by decide
theorem hpExp470819 : ¬ 470819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 470819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp470831 : Nat.Prime 470831 := by norm_num
theorem hc1470831 : (K28Cubic.c1 : ZMod 470831) ≠ 0 := by decide
theorem hpExp470831 : ¬ 470831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 470831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp470863 : Nat.Prime 470863 := by norm_num
theorem hc1470863 : (K28Cubic.c1 : ZMod 470863) ≠ 0 := by decide
theorem hpExp470863 : ¬ 470863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 470863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp470867 : Nat.Prime 470867 := by norm_num
theorem hc1470867 : (K28Cubic.c1 : ZMod 470867) ≠ 0 := by decide
theorem hpExp470867 : ¬ 470867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 470867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp470881 : Nat.Prime 470881 := by norm_num
theorem hc1470881 : (K28Cubic.c1 : ZMod 470881) ≠ 0 := by decide
theorem hpExp470881 : ¬ 470881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 470881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp470887 : Nat.Prime 470887 := by norm_num
theorem hc1470887 : (K28Cubic.c1 : ZMod 470887) ≠ 0 := by decide
theorem hpExp470887 : ¬ 470887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 470887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp470891 : Nat.Prime 470891 := by norm_num
theorem hc1470891 : (K28Cubic.c1 : ZMod 470891) ≠ 0 := by decide
theorem hpExp470891 : ¬ 470891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 470891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp470903 : Nat.Prime 470903 := by norm_num
theorem hc1470903 : (K28Cubic.c1 : ZMod 470903) ≠ 0 := by decide
theorem hpExp470903 : ¬ 470903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 470903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp470933 : Nat.Prime 470933 := by norm_num
theorem hc1470933 : (K28Cubic.c1 : ZMod 470933) ≠ 0 := by decide
theorem hpExp470933 : ¬ 470933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 470933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp470941 : Nat.Prime 470941 := by norm_num
theorem hc1470941 : (K28Cubic.c1 : ZMod 470941) ≠ 0 := by decide
theorem hpExp470941 : ¬ 470941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 470941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp470993 : Nat.Prime 470993 := by norm_num
theorem hc1470993 : (K28Cubic.c1 : ZMod 470993) ≠ 0 := by decide
theorem hpExp470993 : ¬ 470993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 470993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp470999 : Nat.Prime 470999 := by norm_num
theorem hc1470999 : (K28Cubic.c1 : ZMod 470999) ≠ 0 := by decide
theorem hpExp470999 : ¬ 470999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 470999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp471041 : Nat.Prime 471041 := by norm_num
theorem hc1471041 : (K28Cubic.c1 : ZMod 471041) ≠ 0 := by decide
theorem hpExp471041 : ¬ 471041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 471041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp471061 : Nat.Prime 471061 := by norm_num
theorem hc1471061 : (K28Cubic.c1 : ZMod 471061) ≠ 0 := by decide
theorem hpExp471061 : ¬ 471061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 471061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp471073 : Nat.Prime 471073 := by norm_num
theorem hc1471073 : (K28Cubic.c1 : ZMod 471073) ≠ 0 := by decide
theorem hpExp471073 : ¬ 471073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 471073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp471089 : Nat.Prime 471089 := by norm_num
theorem hc1471089 : (K28Cubic.c1 : ZMod 471089) ≠ 0 := by decide
theorem hpExp471089 : ¬ 471089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 471089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp471091 : Nat.Prime 471091 := by norm_num
theorem hc1471091 : (K28Cubic.c1 : ZMod 471091) ≠ 0 := by decide
theorem hpExp471091 : ¬ 471091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 471091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp471139 : Nat.Prime 471139 := by norm_num
theorem hc1471139 : (K28Cubic.c1 : ZMod 471139) ≠ 0 := by decide
theorem hpExp471139 : ¬ 471139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 471139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp471161 : Nat.Prime 471161 := by norm_num
theorem hc1471161 : (K28Cubic.c1 : ZMod 471161) ≠ 0 := by decide
theorem hpExp471161 : ¬ 471161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 471161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp471173 : Nat.Prime 471173 := by norm_num
theorem hc1471173 : (K28Cubic.c1 : ZMod 471173) ≠ 0 := by decide
theorem hpExp471173 : ¬ 471173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 471173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp471179 : Nat.Prime 471179 := by norm_num
theorem hc1471179 : (K28Cubic.c1 : ZMod 471179) ≠ 0 := by decide
theorem hpExp471179 : ¬ 471179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 471179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp471187 : Nat.Prime 471187 := by norm_num
theorem hc1471187 : (K28Cubic.c1 : ZMod 471187) ≠ 0 := by decide
theorem hpExp471187 : ¬ 471187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 471187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp471193 : Nat.Prime 471193 := by norm_num
theorem hc1471193 : (K28Cubic.c1 : ZMod 471193) ≠ 0 := by decide
theorem hpExp471193 : ¬ 471193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 471193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp471217 : Nat.Prime 471217 := by norm_num
theorem hc1471217 : (K28Cubic.c1 : ZMod 471217) ≠ 0 := by decide
theorem hpExp471217 : ¬ 471217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 471217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp471241 : Nat.Prime 471241 := by norm_num
theorem hc1471241 : (K28Cubic.c1 : ZMod 471241) ≠ 0 := by decide
theorem hpExp471241 : ¬ 471241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 471241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp471259 : Nat.Prime 471259 := by norm_num
theorem hc1471259 : (K28Cubic.c1 : ZMod 471259) ≠ 0 := by decide
theorem hpExp471259 : ¬ 471259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 471259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp471277 : Nat.Prime 471277 := by norm_num
theorem hc1471277 : (K28Cubic.c1 : ZMod 471277) ≠ 0 := by decide
theorem hpExp471277 : ¬ 471277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 471277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp471283 : Nat.Prime 471283 := by norm_num
theorem hc1471283 : (K28Cubic.c1 : ZMod 471283) ≠ 0 := by decide
theorem hpExp471283 : ¬ 471283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 471283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp471299 : Nat.Prime 471299 := by norm_num
theorem hc1471299 : (K28Cubic.c1 : ZMod 471299) ≠ 0 := by decide
theorem hpExp471299 : ¬ 471299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 471299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp471301 : Nat.Prime 471301 := by norm_num
theorem hc1471301 : (K28Cubic.c1 : ZMod 471301) ≠ 0 := by decide
theorem hpExp471301 : ¬ 471301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 471301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp471389 : Nat.Prime 471389 := by norm_num
theorem hc1471389 : (K28Cubic.c1 : ZMod 471389) ≠ 0 := by decide
theorem hpExp471389 : ¬ 471389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 471389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp471391 : Nat.Prime 471391 := by norm_num
theorem hc1471391 : (K28Cubic.c1 : ZMod 471391) ≠ 0 := by decide
theorem hpExp471391 : ¬ 471391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 471391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp471407 : Nat.Prime 471407 := by norm_num
theorem hc1471407 : (K28Cubic.c1 : ZMod 471407) ≠ 0 := by decide
theorem hpExp471407 : ¬ 471407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 471407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp471439 : Nat.Prime 471439 := by norm_num
theorem hc1471439 : (K28Cubic.c1 : ZMod 471439) ≠ 0 := by decide
theorem hpExp471439 : ¬ 471439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 471439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp471451 : Nat.Prime 471451 := by norm_num
theorem hc1471451 : (K28Cubic.c1 : ZMod 471451) ≠ 0 := by decide
theorem hpExp471451 : ¬ 471451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 471451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp471481 : Nat.Prime 471481 := by norm_num
theorem hc1471481 : (K28Cubic.c1 : ZMod 471481) ≠ 0 := by decide
theorem hpExp471481 : ¬ 471481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 471481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp471487 : Nat.Prime 471487 := by norm_num
theorem hc1471487 : (K28Cubic.c1 : ZMod 471487) ≠ 0 := by decide
theorem hpExp471487 : ¬ 471487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 471487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp471503 : Nat.Prime 471503 := by norm_num
theorem hc1471503 : (K28Cubic.c1 : ZMod 471503) ≠ 0 := by decide
theorem hpExp471503 : ¬ 471503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 471503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp471521 : Nat.Prime 471521 := by norm_num
theorem hc1471521 : (K28Cubic.c1 : ZMod 471521) ≠ 0 := by decide
theorem hpExp471521 : ¬ 471521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 471521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp471533 : Nat.Prime 471533 := by norm_num
theorem hc1471533 : (K28Cubic.c1 : ZMod 471533) ≠ 0 := by decide
theorem hpExp471533 : ¬ 471533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 471533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp471539 : Nat.Prime 471539 := by norm_num
theorem hc1471539 : (K28Cubic.c1 : ZMod 471539) ≠ 0 := by decide
theorem hpExp471539 : ¬ 471539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 471539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp471553 : Nat.Prime 471553 := by norm_num
theorem hc1471553 : (K28Cubic.c1 : ZMod 471553) ≠ 0 := by decide
theorem hpExp471553 : ¬ 471553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 471553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp471589 : Nat.Prime 471589 := by norm_num
theorem hc1471589 : (K28Cubic.c1 : ZMod 471589) ≠ 0 := by decide
theorem hpExp471589 : ¬ 471589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 471589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp471607 : Nat.Prime 471607 := by norm_num
theorem hc1471607 : (K28Cubic.c1 : ZMod 471607) ≠ 0 := by decide
theorem hpExp471607 : ¬ 471607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 471607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp471619 : Nat.Prime 471619 := by norm_num
theorem hc1471619 : (K28Cubic.c1 : ZMod 471619) ≠ 0 := by decide
theorem hpExp471619 : ¬ 471619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 471619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp471641 : Nat.Prime 471641 := by norm_num
theorem hc1471641 : (K28Cubic.c1 : ZMod 471641) ≠ 0 := by decide
theorem hpExp471641 : ¬ 471641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 471641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp471649 : Nat.Prime 471649 := by norm_num
theorem hc1471649 : (K28Cubic.c1 : ZMod 471649) ≠ 0 := by decide
theorem hpExp471649 : ¬ 471649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 471649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp471671 : Nat.Prime 471671 := by norm_num
theorem hc1471671 : (K28Cubic.c1 : ZMod 471671) ≠ 0 := by decide
theorem hpExp471671 : ¬ 471671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 471671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp471673 : Nat.Prime 471673 := by norm_num
theorem hc1471673 : (K28Cubic.c1 : ZMod 471673) ≠ 0 := by decide
theorem hpExp471673 : ¬ 471673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 471673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp471703 : Nat.Prime 471703 := by norm_num
theorem hc1471703 : (K28Cubic.c1 : ZMod 471703) ≠ 0 := by decide
theorem hpExp471703 : ¬ 471703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 471703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp471749 : Nat.Prime 471749 := by norm_num
theorem hc1471749 : (K28Cubic.c1 : ZMod 471749) ≠ 0 := by decide
theorem hpExp471749 : ¬ 471749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 471749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp471769 : Nat.Prime 471769 := by norm_num
theorem hc1471769 : (K28Cubic.c1 : ZMod 471769) ≠ 0 := by decide
theorem hpExp471769 : ¬ 471769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 471769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp471781 : Nat.Prime 471781 := by norm_num
theorem hc1471781 : (K28Cubic.c1 : ZMod 471781) ≠ 0 := by decide
theorem hpExp471781 : ¬ 471781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 471781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp471791 : Nat.Prime 471791 := by norm_num
theorem hc1471791 : (K28Cubic.c1 : ZMod 471791) ≠ 0 := by decide
theorem hpExp471791 : ¬ 471791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 471791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp471803 : Nat.Prime 471803 := by norm_num
theorem hc1471803 : (K28Cubic.c1 : ZMod 471803) ≠ 0 := by decide
theorem hpExp471803 : ¬ 471803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 471803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp471817 : Nat.Prime 471817 := by norm_num
theorem hc1471817 : (K28Cubic.c1 : ZMod 471817) ≠ 0 := by decide
theorem hpExp471817 : ¬ 471817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 471817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp471853 : Nat.Prime 471853 := by norm_num
theorem hc1471853 : (K28Cubic.c1 : ZMod 471853) ≠ 0 := by decide
theorem hpExp471853 : ¬ 471853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 471853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp471893 : Nat.Prime 471893 := by norm_num
theorem hc1471893 : (K28Cubic.c1 : ZMod 471893) ≠ 0 := by decide
theorem hpExp471893 : ¬ 471893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 471893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp471901 : Nat.Prime 471901 := by norm_num
theorem hc1471901 : (K28Cubic.c1 : ZMod 471901) ≠ 0 := by decide
theorem hpExp471901 : ¬ 471901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 471901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp471907 : Nat.Prime 471907 := by norm_num
theorem hc1471907 : (K28Cubic.c1 : ZMod 471907) ≠ 0 := by decide
theorem hpExp471907 : ¬ 471907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 471907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp471923 : Nat.Prime 471923 := by norm_num
theorem hc1471923 : (K28Cubic.c1 : ZMod 471923) ≠ 0 := by decide
theorem hpExp471923 : ¬ 471923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 471923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp471931 : Nat.Prime 471931 := by norm_num
theorem hc1471931 : (K28Cubic.c1 : ZMod 471931) ≠ 0 := by decide
theorem hpExp471931 : ¬ 471931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 471931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp471943 : Nat.Prime 471943 := by norm_num
theorem hc1471943 : (K28Cubic.c1 : ZMod 471943) ≠ 0 := by decide
theorem hpExp471943 : ¬ 471943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 471943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp471959 : Nat.Prime 471959 := by norm_num
theorem hc1471959 : (K28Cubic.c1 : ZMod 471959) ≠ 0 := by decide
theorem hpExp471959 : ¬ 471959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 471959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp472019 : Nat.Prime 472019 := by norm_num
theorem hc1472019 : (K28Cubic.c1 : ZMod 472019) ≠ 0 := by decide
theorem hpExp472019 : ¬ 472019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 472019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp472027 : Nat.Prime 472027 := by norm_num
theorem hc1472027 : (K28Cubic.c1 : ZMod 472027) ≠ 0 := by decide
theorem hpExp472027 : ¬ 472027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 472027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp472051 : Nat.Prime 472051 := by norm_num
theorem hc1472051 : (K28Cubic.c1 : ZMod 472051) ≠ 0 := by decide
theorem hpExp472051 : ¬ 472051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 472051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp472067 : Nat.Prime 472067 := by norm_num
theorem hc1472067 : (K28Cubic.c1 : ZMod 472067) ≠ 0 := by decide
theorem hpExp472067 : ¬ 472067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 472067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp472111 : Nat.Prime 472111 := by norm_num
theorem hc1472111 : (K28Cubic.c1 : ZMod 472111) ≠ 0 := by decide
theorem hpExp472111 : ¬ 472111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 472111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp472123 : Nat.Prime 472123 := by norm_num
theorem hc1472123 : (K28Cubic.c1 : ZMod 472123) ≠ 0 := by decide
theorem hpExp472123 : ¬ 472123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 472123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp472127 : Nat.Prime 472127 := by norm_num
theorem hc1472127 : (K28Cubic.c1 : ZMod 472127) ≠ 0 := by decide
theorem hpExp472127 : ¬ 472127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 472127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp472133 : Nat.Prime 472133 := by norm_num
theorem hc1472133 : (K28Cubic.c1 : ZMod 472133) ≠ 0 := by decide
theorem hpExp472133 : ¬ 472133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 472133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp472139 : Nat.Prime 472139 := by norm_num
theorem hc1472139 : (K28Cubic.c1 : ZMod 472139) ≠ 0 := by decide
theorem hpExp472139 : ¬ 472139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 472139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp472151 : Nat.Prime 472151 := by norm_num
theorem hc1472151 : (K28Cubic.c1 : ZMod 472151) ≠ 0 := by decide
theorem hpExp472151 : ¬ 472151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 472151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp472159 : Nat.Prime 472159 := by norm_num
theorem hc1472159 : (K28Cubic.c1 : ZMod 472159) ≠ 0 := by decide
theorem hpExp472159 : ¬ 472159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 472159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp472163 : Nat.Prime 472163 := by norm_num
theorem hc1472163 : (K28Cubic.c1 : ZMod 472163) ≠ 0 := by decide
theorem hpExp472163 : ¬ 472163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 472163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp472189 : Nat.Prime 472189 := by norm_num
theorem hc1472189 : (K28Cubic.c1 : ZMod 472189) ≠ 0 := by decide
theorem hpExp472189 : ¬ 472189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 472189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp472193 : Nat.Prime 472193 := by norm_num
theorem hc1472193 : (K28Cubic.c1 : ZMod 472193) ≠ 0 := by decide
theorem hpExp472193 : ¬ 472193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 472193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp472247 : Nat.Prime 472247 := by norm_num
theorem hc1472247 : (K28Cubic.c1 : ZMod 472247) ≠ 0 := by decide
theorem hpExp472247 : ¬ 472247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 472247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp472249 : Nat.Prime 472249 := by norm_num
theorem hc1472249 : (K28Cubic.c1 : ZMod 472249) ≠ 0 := by decide
theorem hpExp472249 : ¬ 472249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 472249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp472261 : Nat.Prime 472261 := by norm_num
theorem hc1472261 : (K28Cubic.c1 : ZMod 472261) ≠ 0 := by decide
theorem hpExp472261 : ¬ 472261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 472261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp472273 : Nat.Prime 472273 := by norm_num
theorem hc1472273 : (K28Cubic.c1 : ZMod 472273) ≠ 0 := by decide
theorem hpExp472273 : ¬ 472273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 472273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp472289 : Nat.Prime 472289 := by norm_num
theorem hc1472289 : (K28Cubic.c1 : ZMod 472289) ≠ 0 := by decide
theorem hpExp472289 : ¬ 472289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 472289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp472301 : Nat.Prime 472301 := by norm_num
theorem hc1472301 : (K28Cubic.c1 : ZMod 472301) ≠ 0 := by decide
theorem hpExp472301 : ¬ 472301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 472301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp472309 : Nat.Prime 472309 := by norm_num
theorem hc1472309 : (K28Cubic.c1 : ZMod 472309) ≠ 0 := by decide
theorem hpExp472309 : ¬ 472309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 472309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp472319 : Nat.Prime 472319 := by norm_num
theorem hc1472319 : (K28Cubic.c1 : ZMod 472319) ≠ 0 := by decide
theorem hpExp472319 : ¬ 472319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 472319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp472349 : Nat.Prime 472349 := by norm_num
theorem hc1472349 : (K28Cubic.c1 : ZMod 472349) ≠ 0 := by decide
theorem hpExp472349 : ¬ 472349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 472349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp472369 : Nat.Prime 472369 := by norm_num
theorem hc1472369 : (K28Cubic.c1 : ZMod 472369) ≠ 0 := by decide
theorem hpExp472369 : ¬ 472369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 472369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp472391 : Nat.Prime 472391 := by norm_num
theorem hc1472391 : (K28Cubic.c1 : ZMod 472391) ≠ 0 := by decide
theorem hpExp472391 : ¬ 472391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 472391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp472393 : Nat.Prime 472393 := by norm_num
theorem hc1472393 : (K28Cubic.c1 : ZMod 472393) ≠ 0 := by decide
theorem hpExp472393 : ¬ 472393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 472393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp472421 : Nat.Prime 472421 := by norm_num
theorem hc1472421 : (K28Cubic.c1 : ZMod 472421) ≠ 0 := by decide
theorem hpExp472421 : ¬ 472421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 472421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp472457 : Nat.Prime 472457 := by norm_num
theorem hc1472457 : (K28Cubic.c1 : ZMod 472457) ≠ 0 := by decide
theorem hpExp472457 : ¬ 472457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 472457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp472469 : Nat.Prime 472469 := by norm_num
theorem hc1472469 : (K28Cubic.c1 : ZMod 472469) ≠ 0 := by decide
theorem hpExp472469 : ¬ 472469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 472469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp472541 : Nat.Prime 472541 := by norm_num
theorem hc1472541 : (K28Cubic.c1 : ZMod 472541) ≠ 0 := by decide
theorem hpExp472541 : ¬ 472541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 472541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp472543 : Nat.Prime 472543 := by norm_num
theorem hc1472543 : (K28Cubic.c1 : ZMod 472543) ≠ 0 := by decide
theorem hpExp472543 : ¬ 472543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 472543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp472559 : Nat.Prime 472559 := by norm_num
theorem hc1472559 : (K28Cubic.c1 : ZMod 472559) ≠ 0 := by decide
theorem hpExp472559 : ¬ 472559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 472559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp472573 : Nat.Prime 472573 := by norm_num
theorem hc1472573 : (K28Cubic.c1 : ZMod 472573) ≠ 0 := by decide
theorem hpExp472573 : ¬ 472573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 472573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp472597 : Nat.Prime 472597 := by norm_num
theorem hc1472597 : (K28Cubic.c1 : ZMod 472597) ≠ 0 := by decide
theorem hpExp472597 : ¬ 472597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 472597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp472631 : Nat.Prime 472631 := by norm_num
theorem hc1472631 : (K28Cubic.c1 : ZMod 472631) ≠ 0 := by decide
theorem hpExp472631 : ¬ 472631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 472631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp472669 : Nat.Prime 472669 := by norm_num
theorem hc1472669 : (K28Cubic.c1 : ZMod 472669) ≠ 0 := by decide
theorem hpExp472669 : ¬ 472669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 472669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp472687 : Nat.Prime 472687 := by norm_num
theorem hc1472687 : (K28Cubic.c1 : ZMod 472687) ≠ 0 := by decide
theorem hpExp472687 : ¬ 472687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 472687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp472691 : Nat.Prime 472691 := by norm_num
theorem hc1472691 : (K28Cubic.c1 : ZMod 472691) ≠ 0 := by decide
theorem hpExp472691 : ¬ 472691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 472691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp472709 : Nat.Prime 472709 := by norm_num
theorem hc1472709 : (K28Cubic.c1 : ZMod 472709) ≠ 0 := by decide
theorem hpExp472709 : ¬ 472709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 472709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp472711 : Nat.Prime 472711 := by norm_num
theorem hc1472711 : (K28Cubic.c1 : ZMod 472711) ≠ 0 := by decide
theorem hpExp472711 : ¬ 472711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 472711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp472721 : Nat.Prime 472721 := by norm_num
theorem hc1472721 : (K28Cubic.c1 : ZMod 472721) ≠ 0 := by decide
theorem hpExp472721 : ¬ 472721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 472721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp472763 : Nat.Prime 472763 := by norm_num
theorem hc1472763 : (K28Cubic.c1 : ZMod 472763) ≠ 0 := by decide
theorem hpExp472763 : ¬ 472763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 472763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp472799 : Nat.Prime 472799 := by norm_num
theorem hc1472799 : (K28Cubic.c1 : ZMod 472799) ≠ 0 := by decide
theorem hpExp472799 : ¬ 472799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 472799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp472831 : Nat.Prime 472831 := by norm_num
theorem hc1472831 : (K28Cubic.c1 : ZMod 472831) ≠ 0 := by decide
theorem hpExp472831 : ¬ 472831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 472831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp472837 : Nat.Prime 472837 := by norm_num
theorem hc1472837 : (K28Cubic.c1 : ZMod 472837) ≠ 0 := by decide
theorem hpExp472837 : ¬ 472837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 472837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp472847 : Nat.Prime 472847 := by norm_num
theorem hc1472847 : (K28Cubic.c1 : ZMod 472847) ≠ 0 := by decide
theorem hpExp472847 : ¬ 472847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 472847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp472921 : Nat.Prime 472921 := by norm_num
theorem hc1472921 : (K28Cubic.c1 : ZMod 472921) ≠ 0 := by decide
theorem hpExp472921 : ¬ 472921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 472921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp472937 : Nat.Prime 472937 := by norm_num
theorem hc1472937 : (K28Cubic.c1 : ZMod 472937) ≠ 0 := by decide
theorem hpExp472937 : ¬ 472937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 472937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp472939 : Nat.Prime 472939 := by norm_num
theorem hc1472939 : (K28Cubic.c1 : ZMod 472939) ≠ 0 := by decide
theorem hpExp472939 : ¬ 472939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 472939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp472963 : Nat.Prime 472963 := by norm_num
theorem hc1472963 : (K28Cubic.c1 : ZMod 472963) ≠ 0 := by decide
theorem hpExp472963 : ¬ 472963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 472963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp472993 : Nat.Prime 472993 := by norm_num
theorem hc1472993 : (K28Cubic.c1 : ZMod 472993) ≠ 0 := by decide
theorem hpExp472993 : ¬ 472993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 472993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp473009 : Nat.Prime 473009 := by norm_num
theorem hc1473009 : (K28Cubic.c1 : ZMod 473009) ≠ 0 := by decide
theorem hpExp473009 : ¬ 473009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 473009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp473027 : Nat.Prime 473027 := by norm_num
theorem hc1473027 : (K28Cubic.c1 : ZMod 473027) ≠ 0 := by decide
theorem hpExp473027 : ¬ 473027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 473027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp473089 : Nat.Prime 473089 := by norm_num
theorem hc1473089 : (K28Cubic.c1 : ZMod 473089) ≠ 0 := by decide
theorem hpExp473089 : ¬ 473089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 473089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp473101 : Nat.Prime 473101 := by norm_num
theorem hc1473101 : (K28Cubic.c1 : ZMod 473101) ≠ 0 := by decide
theorem hpExp473101 : ¬ 473101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 473101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp473117 : Nat.Prime 473117 := by norm_num
theorem hc1473117 : (K28Cubic.c1 : ZMod 473117) ≠ 0 := by decide
theorem hpExp473117 : ¬ 473117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 473117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp473141 : Nat.Prime 473141 := by norm_num
theorem hc1473141 : (K28Cubic.c1 : ZMod 473141) ≠ 0 := by decide
theorem hpExp473141 : ¬ 473141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 473141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp473147 : Nat.Prime 473147 := by norm_num
theorem hc1473147 : (K28Cubic.c1 : ZMod 473147) ≠ 0 := by decide
theorem hpExp473147 : ¬ 473147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 473147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp473159 : Nat.Prime 473159 := by norm_num
theorem hc1473159 : (K28Cubic.c1 : ZMod 473159) ≠ 0 := by decide
theorem hpExp473159 : ¬ 473159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 473159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp473167 : Nat.Prime 473167 := by norm_num
theorem hc1473167 : (K28Cubic.c1 : ZMod 473167) ≠ 0 := by decide
theorem hpExp473167 : ¬ 473167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 473167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp473173 : Nat.Prime 473173 := by norm_num
theorem hc1473173 : (K28Cubic.c1 : ZMod 473173) ≠ 0 := by decide
theorem hpExp473173 : ¬ 473173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 473173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp473191 : Nat.Prime 473191 := by norm_num
theorem hc1473191 : (K28Cubic.c1 : ZMod 473191) ≠ 0 := by decide
theorem hpExp473191 : ¬ 473191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 473191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp473197 : Nat.Prime 473197 := by norm_num
theorem hc1473197 : (K28Cubic.c1 : ZMod 473197) ≠ 0 := by decide
theorem hpExp473197 : ¬ 473197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 473197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp473201 : Nat.Prime 473201 := by norm_num
theorem hc1473201 : (K28Cubic.c1 : ZMod 473201) ≠ 0 := by decide
theorem hpExp473201 : ¬ 473201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 473201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp473203 : Nat.Prime 473203 := by norm_num
theorem hc1473203 : (K28Cubic.c1 : ZMod 473203) ≠ 0 := by decide
theorem hpExp473203 : ¬ 473203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 473203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp473219 : Nat.Prime 473219 := by norm_num
theorem hc1473219 : (K28Cubic.c1 : ZMod 473219) ≠ 0 := by decide
theorem hpExp473219 : ¬ 473219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 473219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp473227 : Nat.Prime 473227 := by norm_num
theorem hc1473227 : (K28Cubic.c1 : ZMod 473227) ≠ 0 := by decide
theorem hpExp473227 : ¬ 473227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 473227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp473257 : Nat.Prime 473257 := by norm_num
theorem hc1473257 : (K28Cubic.c1 : ZMod 473257) ≠ 0 := by decide
theorem hpExp473257 : ¬ 473257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 473257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp473287 : Nat.Prime 473287 := by norm_num
theorem hc1473287 : (K28Cubic.c1 : ZMod 473287) ≠ 0 := by decide
theorem hpExp473287 : ¬ 473287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 473287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp473293 : Nat.Prime 473293 := by norm_num
theorem hc1473293 : (K28Cubic.c1 : ZMod 473293) ≠ 0 := by decide
theorem hpExp473293 : ¬ 473293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 473293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp473327 : Nat.Prime 473327 := by norm_num
theorem hc1473327 : (K28Cubic.c1 : ZMod 473327) ≠ 0 := by decide
theorem hpExp473327 : ¬ 473327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 473327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp473351 : Nat.Prime 473351 := by norm_num
theorem hc1473351 : (K28Cubic.c1 : ZMod 473351) ≠ 0 := by decide
theorem hpExp473351 : ¬ 473351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 473351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp473377 : Nat.Prime 473377 := by norm_num
theorem hc1473377 : (K28Cubic.c1 : ZMod 473377) ≠ 0 := by decide
theorem hpExp473377 : ¬ 473377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 473377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp473411 : Nat.Prime 473411 := by norm_num
theorem hc1473411 : (K28Cubic.c1 : ZMod 473411) ≠ 0 := by decide
theorem hpExp473411 : ¬ 473411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 473411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp473443 : Nat.Prime 473443 := by norm_num
theorem hc1473443 : (K28Cubic.c1 : ZMod 473443) ≠ 0 := by decide
theorem hpExp473443 : ¬ 473443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 473443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block39168

/-- Raw-root certificates 39168 through 39423; original columns are stored explicitly. -/
def cert39168 : Fin 256 → RootCert := ![
  { original := ⟨39185, by norm_num⟩, p := 470279, hp := Block39168.hp470279, r := 30232, t := 249557, hrt := by decide, hc1 := Block39168.hc1470279, hpExp := Block39168.hpExp470279, ht := by decide },
  { original := ⟨39186, by norm_num⟩, p := 470279, hp := Block39168.hp470279, r := 309609, t := 456822, hrt := by decide, hc1 := Block39168.hc1470279, hpExp := Block39168.hpExp470279, ht := by decide },
  { original := ⟨39187, by norm_num⟩, p := 470279, hp := Block39168.hp470279, r := 468254, t := 234179, hrt := by decide, hc1 := Block39168.hc1470279, hpExp := Block39168.hpExp470279, ht := by decide },
  { original := ⟨39188, by norm_num⟩, p := 470297, hp := Block39168.hp470297, r := 35889, t := 165387, hrt := by decide, hc1 := Block39168.hc1470297, hpExp := Block39168.hpExp470297, ht := by decide },
  { original := ⟨39189, by norm_num⟩, p := 470297, hp := Block39168.hp470297, r := 177600, t := 236933, hrt := by decide, hc1 := Block39168.hc1470297, hpExp := Block39168.hpExp470297, ht := by decide },
  { original := ⟨39190, by norm_num⟩, p := 470297, hp := Block39168.hp470297, r := 397911, t := 67977, hrt := by decide, hc1 := Block39168.hc1470297, hpExp := Block39168.hpExp470297, ht := by decide },
  { original := ⟨39191, by norm_num⟩, p := 470303, hp := Block39168.hp470303, r := 281358, t := 206216, hrt := by decide, hc1 := Block39168.hc1470303, hpExp := Block39168.hpExp470303, ht := by decide },
  { original := ⟨39192, by norm_num⟩, p := 470317, hp := Block39168.hp470317, r := 394172, t := 19416, hrt := by decide, hc1 := Block39168.hc1470317, hpExp := Block39168.hpExp470317, ht := by decide },
  { original := ⟨39193, by norm_num⟩, p := 470333, hp := Block39168.hp470333, r := 193877, t := 403153, hrt := by decide, hc1 := Block39168.hc1470333, hpExp := Block39168.hpExp470333, ht := by decide },
  { original := ⟨39194, by norm_num⟩, p := 470347, hp := Block39168.hp470347, r := 112829, t := 306391, hrt := by decide, hc1 := Block39168.hc1470347, hpExp := Block39168.hpExp470347, ht := by decide },
  { original := ⟨39195, by norm_num⟩, p := 470389, hp := Block39168.hp470389, r := 253300, t := 464018, hrt := by decide, hc1 := Block39168.hc1470389, hpExp := Block39168.hpExp470389, ht := by decide },
  { original := ⟨39196, by norm_num⟩, p := 470389, hp := Block39168.hp470389, r := 345695, t := 29295, hrt := by decide, hc1 := Block39168.hc1470389, hpExp := Block39168.hpExp470389, ht := by decide },
  { original := ⟨39197, by norm_num⟩, p := 470389, hp := Block39168.hp470389, r := 463998, t := 447465, hrt := by decide, hc1 := Block39168.hc1470389, hpExp := Block39168.hpExp470389, ht := by decide },
  { original := ⟨39198, by norm_num⟩, p := 470399, hp := Block39168.hp470399, r := 182067, t := 340274, hrt := by decide, hc1 := Block39168.hc1470399, hpExp := Block39168.hpExp470399, ht := by decide },
  { original := ⟨39199, by norm_num⟩, p := 470411, hp := Block39168.hp470411, r := 211425, t := 121017, hrt := by decide, hc1 := Block39168.hc1470411, hpExp := Block39168.hpExp470411, ht := by decide },
  { original := ⟨39200, by norm_num⟩, p := 470413, hp := Block39168.hp470413, r := 1091, t := 272523, hrt := by decide, hc1 := Block39168.hc1470413, hpExp := Block39168.hpExp470413, ht := by decide },
  { original := ⟨39201, by norm_num⟩, p := 470429, hp := Block39168.hp470429, r := 440938, t := 134963, hrt := by decide, hc1 := Block39168.hc1470429, hpExp := Block39168.hpExp470429, ht := by decide },
  { original := ⟨39202, by norm_num⟩, p := 470447, hp := Block39168.hp470447, r := 168650, t := 243588, hrt := by decide, hc1 := Block39168.hc1470447, hpExp := Block39168.hpExp470447, ht := by decide },
  { original := ⟨39203, by norm_num⟩, p := 470471, hp := Block39168.hp470471, r := 88583, t := 231346, hrt := by decide, hc1 := Block39168.hc1470471, hpExp := Block39168.hpExp470471, ht := by decide },
  { original := ⟨39204, by norm_num⟩, p := 470501, hp := Block39168.hp470501, r := 212138, t := 184261, hrt := by decide, hc1 := Block39168.hc1470501, hpExp := Block39168.hpExp470501, ht := by decide },
  { original := ⟨39205, by norm_num⟩, p := 470513, hp := Block39168.hp470513, r := 293883, t := 346995, hrt := by decide, hc1 := Block39168.hc1470513, hpExp := Block39168.hpExp470513, ht := by decide },
  { original := ⟨39206, by norm_num⟩, p := 470521, hp := Block39168.hp470521, r := 1186, t := 401368, hrt := by decide, hc1 := Block39168.hc1470521, hpExp := Block39168.hpExp470521, ht := by decide },
  { original := ⟨39207, by norm_num⟩, p := 470521, hp := Block39168.hp470521, r := 66301, t := 170751, hrt := by decide, hc1 := Block39168.hc1470521, hpExp := Block39168.hpExp470521, ht := by decide },
  { original := ⟨39208, by norm_num⟩, p := 470521, hp := Block39168.hp470521, r := 256430, t := 368923, hrt := by decide, hc1 := Block39168.hc1470521, hpExp := Block39168.hpExp470521, ht := by decide },
  { original := ⟨39209, by norm_num⟩, p := 470539, hp := Block39168.hp470539, r := 119759, t := 372509, hrt := by decide, hc1 := Block39168.hc1470539, hpExp := Block39168.hpExp470539, ht := by decide },
  { original := ⟨39210, by norm_num⟩, p := 470539, hp := Block39168.hp470539, r := 275964, t := 33830, hrt := by decide, hc1 := Block39168.hc1470539, hpExp := Block39168.hpExp470539, ht := by decide },
  { original := ⟨39211, by norm_num⟩, p := 470539, hp := Block39168.hp470539, r := 330747, t := 64200, hrt := by decide, hc1 := Block39168.hc1470539, hpExp := Block39168.hpExp470539, ht := by decide },
  { original := ⟨39212, by norm_num⟩, p := 470551, hp := Block39168.hp470551, r := 182949, t := 208374, hrt := by decide, hc1 := Block39168.hc1470551, hpExp := Block39168.hpExp470551, ht := by decide },
  { original := ⟨39213, by norm_num⟩, p := 470579, hp := Block39168.hp470579, r := 448333, t := 412882, hrt := by decide, hc1 := Block39168.hc1470579, hpExp := Block39168.hpExp470579, ht := by decide },
  { original := ⟨39214, by norm_num⟩, p := 470593, hp := Block39168.hp470593, r := 163258, t := 305984, hrt := by decide, hc1 := Block39168.hc1470593, hpExp := Block39168.hpExp470593, ht := by decide },
  { original := ⟨39215, by norm_num⟩, p := 470627, hp := Block39168.hp470627, r := 444652, t := 83674, hrt := by decide, hc1 := Block39168.hc1470627, hpExp := Block39168.hpExp470627, ht := by decide },
  { original := ⟨39216, by norm_num⟩, p := 470647, hp := Block39168.hp470647, r := 321027, t := 335936, hrt := by decide, hc1 := Block39168.hc1470647, hpExp := Block39168.hpExp470647, ht := by decide },
  { original := ⟨39217, by norm_num⟩, p := 470651, hp := Block39168.hp470651, r := 226550, t := 94693, hrt := by decide, hc1 := Block39168.hc1470651, hpExp := Block39168.hpExp470651, ht := by decide },
  { original := ⟨39218, by norm_num⟩, p := 470653, hp := Block39168.hp470653, r := 216815, t := 171337, hrt := by decide, hc1 := Block39168.hc1470653, hpExp := Block39168.hpExp470653, ht := by decide },
  { original := ⟨39219, by norm_num⟩, p := 470663, hp := Block39168.hp470663, r := 6655, t := 418910, hrt := by decide, hc1 := Block39168.hc1470663, hpExp := Block39168.hpExp470663, ht := by decide },
  { original := ⟨39220, by norm_num⟩, p := 470663, hp := Block39168.hp470663, r := 249863, t := 391337, hrt := by decide, hc1 := Block39168.hc1470663, hpExp := Block39168.hpExp470663, ht := by decide },
  { original := ⟨39221, by norm_num⟩, p := 470663, hp := Block39168.hp470663, r := 276635, t := 131079, hrt := by decide, hc1 := Block39168.hc1470663, hpExp := Block39168.hpExp470663, ht := by decide },
  { original := ⟨39222, by norm_num⟩, p := 470689, hp := Block39168.hp470689, r := 69031, t := 166047, hrt := by decide, hc1 := Block39168.hc1470689, hpExp := Block39168.hpExp470689, ht := by decide },
  { original := ⟨39223, by norm_num⟩, p := 470711, hp := Block39168.hp470711, r := 196780, t := 416083, hrt := by decide, hc1 := Block39168.hc1470711, hpExp := Block39168.hpExp470711, ht := by decide },
  { original := ⟨39224, by norm_num⟩, p := 470711, hp := Block39168.hp470711, r := 300337, t := 252607, hrt := by decide, hc1 := Block39168.hc1470711, hpExp := Block39168.hpExp470711, ht := by decide },
  { original := ⟨39225, by norm_num⟩, p := 470711, hp := Block39168.hp470711, r := 319040, t := 272732, hrt := by decide, hc1 := Block39168.hc1470711, hpExp := Block39168.hpExp470711, ht := by decide },
  { original := ⟨39226, by norm_num⟩, p := 470731, hp := Block39168.hp470731, r := 440336, t := 387609, hrt := by decide, hc1 := Block39168.hc1470731, hpExp := Block39168.hpExp470731, ht := by decide },
  { original := ⟨39227, by norm_num⟩, p := 470749, hp := Block39168.hp470749, r := 42440, t := 437963, hrt := by decide, hc1 := Block39168.hc1470749, hpExp := Block39168.hpExp470749, ht := by decide },
  { original := ⟨39228, by norm_num⟩, p := 470779, hp := Block39168.hp470779, r := 174463, t := 7976, hrt := by decide, hc1 := Block39168.hc1470779, hpExp := Block39168.hpExp470779, ht := by decide },
  { original := ⟨39229, by norm_num⟩, p := 470791, hp := Block39168.hp470791, r := 37699, t := 423075, hrt := by decide, hc1 := Block39168.hc1470791, hpExp := Block39168.hpExp470791, ht := by decide },
  { original := ⟨39230, by norm_num⟩, p := 470819, hp := Block39168.hp470819, r := 60477, t := 357693, hrt := by decide, hc1 := Block39168.hc1470819, hpExp := Block39168.hpExp470819, ht := by decide },
  { original := ⟨39231, by norm_num⟩, p := 470831, hp := Block39168.hp470831, r := 177867, t := 160401, hrt := by decide, hc1 := Block39168.hc1470831, hpExp := Block39168.hpExp470831, ht := by decide },
  { original := ⟨39232, by norm_num⟩, p := 470831, hp := Block39168.hp470831, r := 238436, t := 468096, hrt := by decide, hc1 := Block39168.hc1470831, hpExp := Block39168.hpExp470831, ht := by decide },
  { original := ⟨39233, by norm_num⟩, p := 470831, hp := Block39168.hp470831, r := 423257, t := 313165, hrt := by decide, hc1 := Block39168.hc1470831, hpExp := Block39168.hpExp470831, ht := by decide },
  { original := ⟨39234, by norm_num⟩, p := 470863, hp := Block39168.hp470863, r := 306198, t := 285574, hrt := by decide, hc1 := Block39168.hc1470863, hpExp := Block39168.hpExp470863, ht := by decide },
  { original := ⟨39235, by norm_num⟩, p := 470867, hp := Block39168.hp470867, r := 204506, t := 345704, hrt := by decide, hc1 := Block39168.hc1470867, hpExp := Block39168.hpExp470867, ht := by decide },
  { original := ⟨39236, by norm_num⟩, p := 470881, hp := Block39168.hp470881, r := 106974, t := 407875, hrt := by decide, hc1 := Block39168.hc1470881, hpExp := Block39168.hpExp470881, ht := by decide },
  { original := ⟨39237, by norm_num⟩, p := 470881, hp := Block39168.hp470881, r := 454835, t := 257244, hrt := by decide, hc1 := Block39168.hc1470881, hpExp := Block39168.hpExp470881, ht := by decide },
  { original := ⟨39238, by norm_num⟩, p := 470881, hp := Block39168.hp470881, r := 465145, t := 276643, hrt := by decide, hc1 := Block39168.hc1470881, hpExp := Block39168.hpExp470881, ht := by decide },
  { original := ⟨39239, by norm_num⟩, p := 470887, hp := Block39168.hp470887, r := 383457, t := 429898, hrt := by decide, hc1 := Block39168.hc1470887, hpExp := Block39168.hpExp470887, ht := by decide },
  { original := ⟨39240, by norm_num⟩, p := 470891, hp := Block39168.hp470891, r := 189870, t := 260184, hrt := by decide, hc1 := Block39168.hc1470891, hpExp := Block39168.hpExp470891, ht := by decide },
  { original := ⟨39241, by norm_num⟩, p := 470891, hp := Block39168.hp470891, r := 255405, t := 469321, hrt := by decide, hc1 := Block39168.hc1470891, hpExp := Block39168.hpExp470891, ht := by decide },
  { original := ⟨39242, by norm_num⟩, p := 470891, hp := Block39168.hp470891, r := 430078, t := 212277, hrt := by decide, hc1 := Block39168.hc1470891, hpExp := Block39168.hpExp470891, ht := by decide },
  { original := ⟨39243, by norm_num⟩, p := 470903, hp := Block39168.hp470903, r := 77327, t := 281517, hrt := by decide, hc1 := Block39168.hc1470903, hpExp := Block39168.hpExp470903, ht := by decide },
  { original := ⟨39244, by norm_num⟩, p := 470933, hp := Block39168.hp470933, r := 207532, t := 424135, hrt := by decide, hc1 := Block39168.hc1470933, hpExp := Block39168.hpExp470933, ht := by decide },
  { original := ⟨39245, by norm_num⟩, p := 470941, hp := Block39168.hp470941, r := 399628, t := 406416, hrt := by decide, hc1 := Block39168.hc1470941, hpExp := Block39168.hpExp470941, ht := by decide },
  { original := ⟨39246, by norm_num⟩, p := 470993, hp := Block39168.hp470993, r := 416744, t := 4238, hrt := by decide, hc1 := Block39168.hc1470993, hpExp := Block39168.hpExp470993, ht := by decide },
  { original := ⟨39247, by norm_num⟩, p := 470999, hp := Block39168.hp470999, r := 15390, t := 72762, hrt := by decide, hc1 := Block39168.hc1470999, hpExp := Block39168.hpExp470999, ht := by decide },
  { original := ⟨39248, by norm_num⟩, p := 471041, hp := Block39168.hp471041, r := 449900, t := 50048, hrt := by decide, hc1 := Block39168.hc1471041, hpExp := Block39168.hpExp471041, ht := by decide },
  { original := ⟨39249, by norm_num⟩, p := 471061, hp := Block39168.hp471061, r := 297272, t := 362234, hrt := by decide, hc1 := Block39168.hc1471061, hpExp := Block39168.hpExp471061, ht := by decide },
  { original := ⟨39250, by norm_num⟩, p := 471073, hp := Block39168.hp471073, r := 133091, t := 287219, hrt := by decide, hc1 := Block39168.hc1471073, hpExp := Block39168.hpExp471073, ht := by decide },
  { original := ⟨39251, by norm_num⟩, p := 471089, hp := Block39168.hp471089, r := 39134, t := 420498, hrt := by decide, hc1 := Block39168.hc1471089, hpExp := Block39168.hpExp471089, ht := by decide },
  { original := ⟨39252, by norm_num⟩, p := 471091, hp := Block39168.hp471091, r := 337208, t := 356148, hrt := by decide, hc1 := Block39168.hc1471091, hpExp := Block39168.hpExp471091, ht := by decide },
  { original := ⟨39253, by norm_num⟩, p := 471139, hp := Block39168.hp471139, r := 185228, t := 363703, hrt := by decide, hc1 := Block39168.hc1471139, hpExp := Block39168.hpExp471139, ht := by decide },
  { original := ⟨39254, by norm_num⟩, p := 471161, hp := Block39168.hp471161, r := 255980, t := 103658, hrt := by decide, hc1 := Block39168.hc1471161, hpExp := Block39168.hpExp471161, ht := by decide },
  { original := ⟨39255, by norm_num⟩, p := 471173, hp := Block39168.hp471173, r := 38908, t := 327354, hrt := by decide, hc1 := Block39168.hc1471173, hpExp := Block39168.hpExp471173, ht := by decide },
  { original := ⟨39256, by norm_num⟩, p := 471173, hp := Block39168.hp471173, r := 337581, t := 62254, hrt := by decide, hc1 := Block39168.hc1471173, hpExp := Block39168.hpExp471173, ht := by decide },
  { original := ⟨39257, by norm_num⟩, p := 471173, hp := Block39168.hp471173, r := 457498, t := 81565, hrt := by decide, hc1 := Block39168.hc1471173, hpExp := Block39168.hpExp471173, ht := by decide },
  { original := ⟨39258, by norm_num⟩, p := 471179, hp := Block39168.hp471179, r := 377489, t := 250485, hrt := by decide, hc1 := Block39168.hc1471179, hpExp := Block39168.hpExp471179, ht := by decide },
  { original := ⟨39259, by norm_num⟩, p := 471187, hp := Block39168.hp471187, r := 380303, t := 208545, hrt := by decide, hc1 := Block39168.hc1471187, hpExp := Block39168.hpExp471187, ht := by decide },
  { original := ⟨39260, by norm_num⟩, p := 471193, hp := Block39168.hp471193, r := 74504, t := 277022, hrt := by decide, hc1 := Block39168.hc1471193, hpExp := Block39168.hpExp471193, ht := by decide },
  { original := ⟨39261, by norm_num⟩, p := 471193, hp := Block39168.hp471193, r := 319346, t := 75448, hrt := by decide, hc1 := Block39168.hc1471193, hpExp := Block39168.hpExp471193, ht := by decide },
  { original := ⟨39262, by norm_num⟩, p := 471193, hp := Block39168.hp471193, r := 326951, t := 118723, hrt := by decide, hc1 := Block39168.hc1471193, hpExp := Block39168.hpExp471193, ht := by decide },
  { original := ⟨39263, by norm_num⟩, p := 471217, hp := Block39168.hp471217, r := 127300, t := 26852, hrt := by decide, hc1 := Block39168.hc1471217, hpExp := Block39168.hpExp471217, ht := by decide },
  { original := ⟨39264, by norm_num⟩, p := 471241, hp := Block39168.hp471241, r := 86336, t := 278768, hrt := by decide, hc1 := Block39168.hc1471241, hpExp := Block39168.hpExp471241, ht := by decide },
  { original := ⟨39265, by norm_num⟩, p := 471259, hp := Block39168.hp471259, r := 296891, t := 402535, hrt := by decide, hc1 := Block39168.hc1471259, hpExp := Block39168.hpExp471259, ht := by decide },
  { original := ⟨39266, by norm_num⟩, p := 471277, hp := Block39168.hp471277, r := 160774, t := 425780, hrt := by decide, hc1 := Block39168.hc1471277, hpExp := Block39168.hpExp471277, ht := by decide },
  { original := ⟨39267, by norm_num⟩, p := 471283, hp := Block39168.hp471283, r := 360823, t := 114973, hrt := by decide, hc1 := Block39168.hc1471283, hpExp := Block39168.hpExp471283, ht := by decide },
  { original := ⟨39268, by norm_num⟩, p := 471299, hp := Block39168.hp471299, r := 55236, t := 97535, hrt := by decide, hc1 := Block39168.hc1471299, hpExp := Block39168.hpExp471299, ht := by decide },
  { original := ⟨39269, by norm_num⟩, p := 471301, hp := Block39168.hp471301, r := 75533, t := 56700, hrt := by decide, hc1 := Block39168.hc1471301, hpExp := Block39168.hpExp471301, ht := by decide },
  { original := ⟨39270, by norm_num⟩, p := 471389, hp := Block39168.hp471389, r := 259253, t := 17165, hrt := by decide, hc1 := Block39168.hc1471389, hpExp := Block39168.hpExp471389, ht := by decide },
  { original := ⟨39271, by norm_num⟩, p := 471391, hp := Block39168.hp471391, r := 105778, t := 243086, hrt := by decide, hc1 := Block39168.hc1471391, hpExp := Block39168.hpExp471391, ht := by decide },
  { original := ⟨39272, by norm_num⟩, p := 471391, hp := Block39168.hp471391, r := 140665, t := 380151, hrt := by decide, hc1 := Block39168.hc1471391, hpExp := Block39168.hpExp471391, ht := by decide },
  { original := ⟨39273, by norm_num⟩, p := 471391, hp := Block39168.hp471391, r := 273870, t := 319545, hrt := by decide, hc1 := Block39168.hc1471391, hpExp := Block39168.hpExp471391, ht := by decide },
  { original := ⟨39274, by norm_num⟩, p := 471407, hp := Block39168.hp471407, r := 301956, t := 405465, hrt := by decide, hc1 := Block39168.hc1471407, hpExp := Block39168.hpExp471407, ht := by decide },
  { original := ⟨39275, by norm_num⟩, p := 471407, hp := Block39168.hp471407, r := 361049, t := 174644, hrt := by decide, hc1 := Block39168.hc1471407, hpExp := Block39168.hpExp471407, ht := by decide },
  { original := ⟨39276, by norm_num⟩, p := 471407, hp := Block39168.hp471407, r := 379905, t := 362705, hrt := by decide, hc1 := Block39168.hc1471407, hpExp := Block39168.hpExp471407, ht := by decide },
  { original := ⟨39277, by norm_num⟩, p := 471439, hp := Block39168.hp471439, r := 147789, t := 368352, hrt := by decide, hc1 := Block39168.hc1471439, hpExp := Block39168.hpExp471439, ht := by decide },
  { original := ⟨39278, by norm_num⟩, p := 471451, hp := Block39168.hp471451, r := 151331, t := 405742, hrt := by decide, hc1 := Block39168.hc1471451, hpExp := Block39168.hpExp471451, ht := by decide },
  { original := ⟨39279, by norm_num⟩, p := 471481, hp := Block39168.hp471481, r := 457878, t := 55045, hrt := by decide, hc1 := Block39168.hc1471481, hpExp := Block39168.hpExp471481, ht := by decide },
  { original := ⟨39280, by norm_num⟩, p := 471487, hp := Block39168.hp471487, r := 131641, t := 290292, hrt := by decide, hc1 := Block39168.hc1471487, hpExp := Block39168.hpExp471487, ht := by decide },
  { original := ⟨39281, by norm_num⟩, p := 471503, hp := Block39168.hp471503, r := 42481, t := 416775, hrt := by decide, hc1 := Block39168.hc1471503, hpExp := Block39168.hpExp471503, ht := by decide },
  { original := ⟨39282, by norm_num⟩, p := 471503, hp := Block39168.hp471503, r := 85499, t := 168052, hrt := by decide, hc1 := Block39168.hc1471503, hpExp := Block39168.hpExp471503, ht := by decide },
  { original := ⟨39283, by norm_num⟩, p := 471503, hp := Block39168.hp471503, r := 252454, t := 358179, hrt := by decide, hc1 := Block39168.hc1471503, hpExp := Block39168.hpExp471503, ht := by decide },
  { original := ⟨39284, by norm_num⟩, p := 471521, hp := Block39168.hp471521, r := 118082, t := 418369, hrt := by decide, hc1 := Block39168.hc1471521, hpExp := Block39168.hpExp471521, ht := by decide },
  { original := ⟨39285, by norm_num⟩, p := 471533, hp := Block39168.hp471533, r := 42567, t := 282456, hrt := by decide, hc1 := Block39168.hc1471533, hpExp := Block39168.hpExp471533, ht := by decide },
  { original := ⟨39286, by norm_num⟩, p := 471539, hp := Block39168.hp471539, r := 62351, t := 264551, hrt := by decide, hc1 := Block39168.hc1471539, hpExp := Block39168.hpExp471539, ht := by decide },
  { original := ⟨39287, by norm_num⟩, p := 471539, hp := Block39168.hp471539, r := 186092, t := 157854, hrt := by decide, hc1 := Block39168.hc1471539, hpExp := Block39168.hpExp471539, ht := by decide },
  { original := ⟨39288, by norm_num⟩, p := 471539, hp := Block39168.hp471539, r := 350964, t := 49134, hrt := by decide, hc1 := Block39168.hc1471539, hpExp := Block39168.hpExp471539, ht := by decide },
  { original := ⟨39289, by norm_num⟩, p := 471553, hp := Block39168.hp471553, r := 77792, t := 100159, hrt := by decide, hc1 := Block39168.hc1471553, hpExp := Block39168.hpExp471553, ht := by decide },
  { original := ⟨39290, by norm_num⟩, p := 471589, hp := Block39168.hp471589, r := 450558, t := 325257, hrt := by decide, hc1 := Block39168.hc1471589, hpExp := Block39168.hpExp471589, ht := by decide },
  { original := ⟨39291, by norm_num⟩, p := 471607, hp := Block39168.hp471607, r := 35518, t := 265687, hrt := by decide, hc1 := Block39168.hc1471607, hpExp := Block39168.hpExp471607, ht := by decide },
  { original := ⟨39292, by norm_num⟩, p := 471619, hp := Block39168.hp471619, r := 57042, t := 230001, hrt := by decide, hc1 := Block39168.hc1471619, hpExp := Block39168.hpExp471619, ht := by decide },
  { original := ⟨39293, by norm_num⟩, p := 471619, hp := Block39168.hp471619, r := 412728, t := 194216, hrt := by decide, hc1 := Block39168.hc1471619, hpExp := Block39168.hpExp471619, ht := by decide },
  { original := ⟨39294, by norm_num⟩, p := 471619, hp := Block39168.hp471619, r := 418175, t := 47402, hrt := by decide, hc1 := Block39168.hc1471619, hpExp := Block39168.hpExp471619, ht := by decide },
  { original := ⟨39295, by norm_num⟩, p := 471641, hp := Block39168.hp471641, r := 366449, t := 268193, hrt := by decide, hc1 := Block39168.hc1471641, hpExp := Block39168.hpExp471641, ht := by decide },
  { original := ⟨39296, by norm_num⟩, p := 471649, hp := Block39168.hp471649, r := 178640, t := 106582, hrt := by decide, hc1 := Block39168.hc1471649, hpExp := Block39168.hpExp471649, ht := by decide },
  { original := ⟨39297, by norm_num⟩, p := 471671, hp := Block39168.hp471671, r := 87205, t := 104689, hrt := by decide, hc1 := Block39168.hc1471671, hpExp := Block39168.hpExp471671, ht := by decide },
  { original := ⟨39298, by norm_num⟩, p := 471671, hp := Block39168.hp471671, r := 92166, t := 93357, hrt := by decide, hc1 := Block39168.hc1471671, hpExp := Block39168.hpExp471671, ht := by decide },
  { original := ⟨39299, by norm_num⟩, p := 471671, hp := Block39168.hp471671, r := 124630, t := 273625, hrt := by decide, hc1 := Block39168.hc1471671, hpExp := Block39168.hpExp471671, ht := by decide },
  { original := ⟨39300, by norm_num⟩, p := 471673, hp := Block39168.hp471673, r := 428876, t := 10506, hrt := by decide, hc1 := Block39168.hc1471673, hpExp := Block39168.hpExp471673, ht := by decide },
  { original := ⟨39301, by norm_num⟩, p := 471703, hp := Block39168.hp471703, r := 28429, t := 140461, hrt := by decide, hc1 := Block39168.hc1471703, hpExp := Block39168.hpExp471703, ht := by decide },
  { original := ⟨39302, by norm_num⟩, p := 471749, hp := Block39168.hp471749, r := 67572, t := 132254, hrt := by decide, hc1 := Block39168.hc1471749, hpExp := Block39168.hpExp471749, ht := by decide },
  { original := ⟨39303, by norm_num⟩, p := 471749, hp := Block39168.hp471749, r := 243312, t := 200712, hrt := by decide, hc1 := Block39168.hc1471749, hpExp := Block39168.hpExp471749, ht := by decide },
  { original := ⟨39304, by norm_num⟩, p := 471749, hp := Block39168.hp471749, r := 343313, t := 138783, hrt := by decide, hc1 := Block39168.hc1471749, hpExp := Block39168.hpExp471749, ht := by decide },
  { original := ⟨39305, by norm_num⟩, p := 471769, hp := Block39168.hp471769, r := 358052, t := 354042, hrt := by decide, hc1 := Block39168.hc1471769, hpExp := Block39168.hpExp471769, ht := by decide },
  { original := ⟨39306, by norm_num⟩, p := 471781, hp := Block39168.hp471781, r := 435309, t := 267987, hrt := by decide, hc1 := Block39168.hc1471781, hpExp := Block39168.hpExp471781, ht := by decide },
  { original := ⟨39307, by norm_num⟩, p := 471791, hp := Block39168.hp471791, r := 226047, t := 295590, hrt := by decide, hc1 := Block39168.hc1471791, hpExp := Block39168.hpExp471791, ht := by decide },
  { original := ⟨39308, by norm_num⟩, p := 471791, hp := Block39168.hp471791, r := 440218, t := 371913, hrt := by decide, hc1 := Block39168.hc1471791, hpExp := Block39168.hpExp471791, ht := by decide },
  { original := ⟨39309, by norm_num⟩, p := 471791, hp := Block39168.hp471791, r := 440588, t := 276079, hrt := by decide, hc1 := Block39168.hc1471791, hpExp := Block39168.hpExp471791, ht := by decide },
  { original := ⟨39310, by norm_num⟩, p := 471803, hp := Block39168.hp471803, r := 141756, t := 127896, hrt := by decide, hc1 := Block39168.hc1471803, hpExp := Block39168.hpExp471803, ht := by decide },
  { original := ⟨39311, by norm_num⟩, p := 471803, hp := Block39168.hp471803, r := 378001, t := 66990, hrt := by decide, hc1 := Block39168.hc1471803, hpExp := Block39168.hpExp471803, ht := by decide },
  { original := ⟨39312, by norm_num⟩, p := 471803, hp := Block39168.hp471803, r := 411734, t := 276917, hrt := by decide, hc1 := Block39168.hc1471803, hpExp := Block39168.hpExp471803, ht := by decide },
  { original := ⟨39313, by norm_num⟩, p := 471817, hp := Block39168.hp471817, r := 225606, t := 141552, hrt := by decide, hc1 := Block39168.hc1471817, hpExp := Block39168.hpExp471817, ht := by decide },
  { original := ⟨39314, by norm_num⟩, p := 471817, hp := Block39168.hp471817, r := 403726, t := 122037, hrt := by decide, hc1 := Block39168.hc1471817, hpExp := Block39168.hpExp471817, ht := by decide },
  { original := ⟨39315, by norm_num⟩, p := 471817, hp := Block39168.hp471817, r := 435428, t := 208228, hrt := by decide, hc1 := Block39168.hc1471817, hpExp := Block39168.hpExp471817, ht := by decide },
  { original := ⟨39316, by norm_num⟩, p := 471853, hp := Block39168.hp471853, r := 232080, t := 237025, hrt := by decide, hc1 := Block39168.hc1471853, hpExp := Block39168.hpExp471853, ht := by decide },
  { original := ⟨39317, by norm_num⟩, p := 471893, hp := Block39168.hp471893, r := 438751, t := 347569, hrt := by decide, hc1 := Block39168.hc1471893, hpExp := Block39168.hpExp471893, ht := by decide },
  { original := ⟨39318, by norm_num⟩, p := 471901, hp := Block39168.hp471901, r := 35707, t := 277741, hrt := by decide, hc1 := Block39168.hc1471901, hpExp := Block39168.hpExp471901, ht := by decide },
  { original := ⟨39319, by norm_num⟩, p := 471907, hp := Block39168.hp471907, r := 39754, t := 289418, hrt := by decide, hc1 := Block39168.hc1471907, hpExp := Block39168.hpExp471907, ht := by decide },
  { original := ⟨39320, by norm_num⟩, p := 471923, hp := Block39168.hp471923, r := 283626, t := 167406, hrt := by decide, hc1 := Block39168.hc1471923, hpExp := Block39168.hpExp471923, ht := by decide },
  { original := ⟨39321, by norm_num⟩, p := 471931, hp := Block39168.hp471931, r := 287713, t := 182255, hrt := by decide, hc1 := Block39168.hc1471931, hpExp := Block39168.hpExp471931, ht := by decide },
  { original := ⟨39322, by norm_num⟩, p := 471943, hp := Block39168.hp471943, r := 336451, t := 117055, hrt := by decide, hc1 := Block39168.hc1471943, hpExp := Block39168.hpExp471943, ht := by decide },
  { original := ⟨39323, by norm_num⟩, p := 471943, hp := Block39168.hp471943, r := 346823, t := 198022, hrt := by decide, hc1 := Block39168.hc1471943, hpExp := Block39168.hpExp471943, ht := by decide },
  { original := ⟨39324, by norm_num⟩, p := 471943, hp := Block39168.hp471943, r := 350638, t := 156866, hrt := by decide, hc1 := Block39168.hc1471943, hpExp := Block39168.hpExp471943, ht := by decide },
  { original := ⟨39325, by norm_num⟩, p := 471959, hp := Block39168.hp471959, r := 238563, t := 18567, hrt := by decide, hc1 := Block39168.hc1471959, hpExp := Block39168.hpExp471959, ht := by decide },
  { original := ⟨39326, by norm_num⟩, p := 472019, hp := Block39168.hp472019, r := 276521, t := 426663, hrt := by decide, hc1 := Block39168.hc1472019, hpExp := Block39168.hpExp472019, ht := by decide },
  { original := ⟨39327, by norm_num⟩, p := 472027, hp := Block39168.hp472027, r := 36897, t := 5415, hrt := by decide, hc1 := Block39168.hc1472027, hpExp := Block39168.hpExp472027, ht := by decide },
  { original := ⟨39328, by norm_num⟩, p := 472027, hp := Block39168.hp472027, r := 169906, t := 252147, hrt := by decide, hc1 := Block39168.hc1472027, hpExp := Block39168.hpExp472027, ht := by decide },
  { original := ⟨39329, by norm_num⟩, p := 472027, hp := Block39168.hp472027, r := 375428, t := 214465, hrt := by decide, hc1 := Block39168.hc1472027, hpExp := Block39168.hpExp472027, ht := by decide },
  { original := ⟨39330, by norm_num⟩, p := 472051, hp := Block39168.hp472051, r := 122341, t := 463867, hrt := by decide, hc1 := Block39168.hc1472051, hpExp := Block39168.hpExp472051, ht := by decide },
  { original := ⟨39331, by norm_num⟩, p := 472051, hp := Block39168.hp472051, r := 139584, t := 303247, hrt := by decide, hc1 := Block39168.hc1472051, hpExp := Block39168.hpExp472051, ht := by decide },
  { original := ⟨39332, by norm_num⟩, p := 472051, hp := Block39168.hp472051, r := 451184, t := 176988, hrt := by decide, hc1 := Block39168.hc1472051, hpExp := Block39168.hpExp472051, ht := by decide },
  { original := ⟨39333, by norm_num⟩, p := 472067, hp := Block39168.hp472067, r := 370498, t := 41975, hrt := by decide, hc1 := Block39168.hc1472067, hpExp := Block39168.hpExp472067, ht := by decide },
  { original := ⟨39334, by norm_num⟩, p := 472111, hp := Block39168.hp472111, r := 29334, t := 46424, hrt := by decide, hc1 := Block39168.hc1472111, hpExp := Block39168.hpExp472111, ht := by decide },
  { original := ⟨39335, by norm_num⟩, p := 472111, hp := Block39168.hp472111, r := 146713, t := 58396, hrt := by decide, hc1 := Block39168.hc1472111, hpExp := Block39168.hpExp472111, ht := by decide },
  { original := ⟨39336, by norm_num⟩, p := 472111, hp := Block39168.hp472111, r := 345790, t := 367291, hrt := by decide, hc1 := Block39168.hc1472111, hpExp := Block39168.hpExp472111, ht := by decide },
  { original := ⟨39337, by norm_num⟩, p := 472123, hp := Block39168.hp472123, r := 315751, t := 386922, hrt := by decide, hc1 := Block39168.hc1472123, hpExp := Block39168.hpExp472123, ht := by decide },
  { original := ⟨39338, by norm_num⟩, p := 472127, hp := Block39168.hp472127, r := 220693, t := 50080, hrt := by decide, hc1 := Block39168.hc1472127, hpExp := Block39168.hpExp472127, ht := by decide },
  { original := ⟨39339, by norm_num⟩, p := 472127, hp := Block39168.hp472127, r := 382901, t := 397089, hrt := by decide, hc1 := Block39168.hc1472127, hpExp := Block39168.hpExp472127, ht := by decide },
  { original := ⟨39340, by norm_num⟩, p := 472127, hp := Block39168.hp472127, r := 390714, t := 24958, hrt := by decide, hc1 := Block39168.hc1472127, hpExp := Block39168.hpExp472127, ht := by decide },
  { original := ⟨39341, by norm_num⟩, p := 472133, hp := Block39168.hp472133, r := 102933, t := 118828, hrt := by decide, hc1 := Block39168.hc1472133, hpExp := Block39168.hpExp472133, ht := by decide },
  { original := ⟨39342, by norm_num⟩, p := 472133, hp := Block39168.hp472133, r := 163461, t := 277568, hrt := by decide, hc1 := Block39168.hc1472133, hpExp := Block39168.hpExp472133, ht := by decide },
  { original := ⟨39343, by norm_num⟩, p := 472133, hp := Block39168.hp472133, r := 341027, t := 75737, hrt := by decide, hc1 := Block39168.hc1472133, hpExp := Block39168.hpExp472133, ht := by decide },
  { original := ⟨39344, by norm_num⟩, p := 472139, hp := Block39168.hp472139, r := 282786, t := 68616, hrt := by decide, hc1 := Block39168.hc1472139, hpExp := Block39168.hpExp472139, ht := by decide },
  { original := ⟨39345, by norm_num⟩, p := 472151, hp := Block39168.hp472151, r := 20961, t := 146942, hrt := by decide, hc1 := Block39168.hc1472151, hpExp := Block39168.hpExp472151, ht := by decide },
  { original := ⟨39346, by norm_num⟩, p := 472159, hp := Block39168.hp472159, r := 376145, t := 237266, hrt := by decide, hc1 := Block39168.hc1472159, hpExp := Block39168.hpExp472159, ht := by decide },
  { original := ⟨39347, by norm_num⟩, p := 472163, hp := Block39168.hp472163, r := 29325, t := 273096, hrt := by decide, hc1 := Block39168.hc1472163, hpExp := Block39168.hpExp472163, ht := by decide },
  { original := ⟨39348, by norm_num⟩, p := 472189, hp := Block39168.hp472189, r := 212714, t := 131350, hrt := by decide, hc1 := Block39168.hc1472189, hpExp := Block39168.hpExp472189, ht := by decide },
  { original := ⟨39349, by norm_num⟩, p := 472193, hp := Block39168.hp472193, r := 411163, t := 35046, hrt := by decide, hc1 := Block39168.hc1472193, hpExp := Block39168.hpExp472193, ht := by decide },
  { original := ⟨39350, by norm_num⟩, p := 472247, hp := Block39168.hp472247, r := 147950, t := 416818, hrt := by decide, hc1 := Block39168.hc1472247, hpExp := Block39168.hpExp472247, ht := by decide },
  { original := ⟨39351, by norm_num⟩, p := 472249, hp := Block39168.hp472249, r := 77494, t := 224947, hrt := by decide, hc1 := Block39168.hc1472249, hpExp := Block39168.hpExp472249, ht := by decide },
  { original := ⟨39352, by norm_num⟩, p := 472261, hp := Block39168.hp472261, r := 449270, t := 154518, hrt := by decide, hc1 := Block39168.hc1472261, hpExp := Block39168.hpExp472261, ht := by decide },
  { original := ⟨39353, by norm_num⟩, p := 472273, hp := Block39168.hp472273, r := 96577, t := 116929, hrt := by decide, hc1 := Block39168.hc1472273, hpExp := Block39168.hpExp472273, ht := by decide },
  { original := ⟨39354, by norm_num⟩, p := 472289, hp := Block39168.hp472289, r := 57925, t := 364561, hrt := by decide, hc1 := Block39168.hc1472289, hpExp := Block39168.hpExp472289, ht := by decide },
  { original := ⟨39355, by norm_num⟩, p := 472289, hp := Block39168.hp472289, r := 111507, t := 230236, hrt := by decide, hc1 := Block39168.hc1472289, hpExp := Block39168.hpExp472289, ht := by decide },
  { original := ⟨39356, by norm_num⟩, p := 472289, hp := Block39168.hp472289, r := 397438, t := 349781, hrt := by decide, hc1 := Block39168.hc1472289, hpExp := Block39168.hpExp472289, ht := by decide },
  { original := ⟨39357, by norm_num⟩, p := 472301, hp := Block39168.hp472301, r := 123944, t := 317141, hrt := by decide, hc1 := Block39168.hc1472301, hpExp := Block39168.hpExp472301, ht := by decide },
  { original := ⟨39358, by norm_num⟩, p := 472301, hp := Block39168.hp472301, r := 153352, t := 444740, hrt := by decide, hc1 := Block39168.hc1472301, hpExp := Block39168.hpExp472301, ht := by decide },
  { original := ⟨39359, by norm_num⟩, p := 472301, hp := Block39168.hp472301, r := 340365, t := 182721, hrt := by decide, hc1 := Block39168.hc1472301, hpExp := Block39168.hpExp472301, ht := by decide },
  { original := ⟨39360, by norm_num⟩, p := 472309, hp := Block39168.hp472309, r := 96744, t := 136143, hrt := by decide, hc1 := Block39168.hc1472309, hpExp := Block39168.hpExp472309, ht := by decide },
  { original := ⟨39361, by norm_num⟩, p := 472309, hp := Block39168.hp472309, r := 99141, t := 133546, hrt := by decide, hc1 := Block39168.hc1472309, hpExp := Block39168.hpExp472309, ht := by decide },
  { original := ⟨39362, by norm_num⟩, p := 472309, hp := Block39168.hp472309, r := 288000, t := 202620, hrt := by decide, hc1 := Block39168.hc1472309, hpExp := Block39168.hpExp472309, ht := by decide },
  { original := ⟨39363, by norm_num⟩, p := 472319, hp := Block39168.hp472319, r := 250121, t := 65164, hrt := by decide, hc1 := Block39168.hc1472319, hpExp := Block39168.hpExp472319, ht := by decide },
  { original := ⟨39364, by norm_num⟩, p := 472349, hp := Block39168.hp472349, r := 180713, t := 134829, hrt := by decide, hc1 := Block39168.hc1472349, hpExp := Block39168.hpExp472349, ht := by decide },
  { original := ⟨39365, by norm_num⟩, p := 472349, hp := Block39168.hp472349, r := 208169, t := 251624, hrt := by decide, hc1 := Block39168.hc1472349, hpExp := Block39168.hpExp472349, ht := by decide },
  { original := ⟨39366, by norm_num⟩, p := 472349, hp := Block39168.hp472349, r := 224139, t := 85896, hrt := by decide, hc1 := Block39168.hc1472349, hpExp := Block39168.hpExp472349, ht := by decide },
  { original := ⟨39367, by norm_num⟩, p := 472369, hp := Block39168.hp472369, r := 34320, t := 115906, hrt := by decide, hc1 := Block39168.hc1472369, hpExp := Block39168.hpExp472369, ht := by decide },
  { original := ⟨39368, by norm_num⟩, p := 472391, hp := Block39168.hp472391, r := 416571, t := 201113, hrt := by decide, hc1 := Block39168.hc1472391, hpExp := Block39168.hpExp472391, ht := by decide },
  { original := ⟨39369, by norm_num⟩, p := 472393, hp := Block39168.hp472393, r := 104039, t := 343300, hrt := by decide, hc1 := Block39168.hc1472393, hpExp := Block39168.hpExp472393, ht := by decide },
  { original := ⟨39370, by norm_num⟩, p := 472393, hp := Block39168.hp472393, r := 241744, t := 267751, hrt := by decide, hc1 := Block39168.hc1472393, hpExp := Block39168.hpExp472393, ht := by decide },
  { original := ⟨39371, by norm_num⟩, p := 472393, hp := Block39168.hp472393, r := 455867, t := 333735, hrt := by decide, hc1 := Block39168.hc1472393, hpExp := Block39168.hpExp472393, ht := by decide },
  { original := ⟨39372, by norm_num⟩, p := 472421, hp := Block39168.hp472421, r := 45107, t := 265754, hrt := by decide, hc1 := Block39168.hc1472421, hpExp := Block39168.hpExp472421, ht := by decide },
  { original := ⟨39373, by norm_num⟩, p := 472457, hp := Block39168.hp472457, r := 271892, t := 218810, hrt := by decide, hc1 := Block39168.hc1472457, hpExp := Block39168.hpExp472457, ht := by decide },
  { original := ⟨39374, by norm_num⟩, p := 472457, hp := Block39168.hp472457, r := 292957, t := 181682, hrt := by decide, hc1 := Block39168.hc1472457, hpExp := Block39168.hpExp472457, ht := by decide },
  { original := ⟨39375, by norm_num⟩, p := 472457, hp := Block39168.hp472457, r := 416732, t := 71965, hrt := by decide, hc1 := Block39168.hc1472457, hpExp := Block39168.hpExp472457, ht := by decide },
  { original := ⟨39376, by norm_num⟩, p := 472469, hp := Block39168.hp472469, r := 380917, t := 450916, hrt := by decide, hc1 := Block39168.hc1472469, hpExp := Block39168.hpExp472469, ht := by decide },
  { original := ⟨39377, by norm_num⟩, p := 472541, hp := Block39168.hp472541, r := 306070, t := 253595, hrt := by decide, hc1 := Block39168.hc1472541, hpExp := Block39168.hpExp472541, ht := by decide },
  { original := ⟨39378, by norm_num⟩, p := 472543, hp := Block39168.hp472543, r := 291895, t := 173504, hrt := by decide, hc1 := Block39168.hc1472543, hpExp := Block39168.hpExp472543, ht := by decide },
  { original := ⟨39379, by norm_num⟩, p := 472559, hp := Block39168.hp472559, r := 369527, t := 453789, hrt := by decide, hc1 := Block39168.hc1472559, hpExp := Block39168.hpExp472559, ht := by decide },
  { original := ⟨39380, by norm_num⟩, p := 472573, hp := Block39168.hp472573, r := 406908, t := 289716, hrt := by decide, hc1 := Block39168.hc1472573, hpExp := Block39168.hpExp472573, ht := by decide },
  { original := ⟨39381, by norm_num⟩, p := 472597, hp := Block39168.hp472597, r := 9285, t := 12098, hrt := by decide, hc1 := Block39168.hc1472597, hpExp := Block39168.hpExp472597, ht := by decide },
  { original := ⟨39382, by norm_num⟩, p := 472597, hp := Block39168.hp472597, r := 24522, t := 293237, hrt := by decide, hc1 := Block39168.hc1472597, hpExp := Block39168.hpExp472597, ht := by decide },
  { original := ⟨39383, by norm_num⟩, p := 472597, hp := Block39168.hp472597, r := 330241, t := 167262, hrt := by decide, hc1 := Block39168.hc1472597, hpExp := Block39168.hpExp472597, ht := by decide },
  { original := ⟨39384, by norm_num⟩, p := 472631, hp := Block39168.hp472631, r := 390221, t := 418945, hrt := by decide, hc1 := Block39168.hc1472631, hpExp := Block39168.hpExp472631, ht := by decide },
  { original := ⟨39385, by norm_num⟩, p := 472669, hp := Block39168.hp472669, r := 276030, t := 32427, hrt := by decide, hc1 := Block39168.hc1472669, hpExp := Block39168.hpExp472669, ht := by decide },
  { original := ⟨39386, by norm_num⟩, p := 472687, hp := Block39168.hp472687, r := 31659, t := 267424, hrt := by decide, hc1 := Block39168.hc1472687, hpExp := Block39168.hpExp472687, ht := by decide },
  { original := ⟨39387, by norm_num⟩, p := 472691, hp := Block39168.hp472691, r := 463991, t := 437938, hrt := by decide, hc1 := Block39168.hc1472691, hpExp := Block39168.hpExp472691, ht := by decide },
  { original := ⟨39388, by norm_num⟩, p := 472709, hp := Block39168.hp472709, r := 115010, t := 287281, hrt := by decide, hc1 := Block39168.hc1472709, hpExp := Block39168.hpExp472709, ht := by decide },
  { original := ⟨39389, by norm_num⟩, p := 472711, hp := Block39168.hp472711, r := 247897, t := 470463, hrt := by decide, hc1 := Block39168.hc1472711, hpExp := Block39168.hpExp472711, ht := by decide },
  { original := ⟨39390, by norm_num⟩, p := 472711, hp := Block39168.hp472711, r := 341397, t := 65274, hrt := by decide, hc1 := Block39168.hc1472711, hpExp := Block39168.hpExp472711, ht := by decide },
  { original := ⟨39391, by norm_num⟩, p := 472711, hp := Block39168.hp472711, r := 440353, t := 409685, hrt := by decide, hc1 := Block39168.hc1472711, hpExp := Block39168.hpExp472711, ht := by decide },
  { original := ⟨39392, by norm_num⟩, p := 472721, hp := Block39168.hp472721, r := 272352, t := 86676, hrt := by decide, hc1 := Block39168.hc1472721, hpExp := Block39168.hpExp472721, ht := by decide },
  { original := ⟨39393, by norm_num⟩, p := 472763, hp := Block39168.hp472763, r := 68650, t := 191431, hrt := by decide, hc1 := Block39168.hc1472763, hpExp := Block39168.hpExp472763, ht := by decide },
  { original := ⟨39394, by norm_num⟩, p := 472763, hp := Block39168.hp472763, r := 132947, t := 312585, hrt := by decide, hc1 := Block39168.hc1472763, hpExp := Block39168.hpExp472763, ht := by decide },
  { original := ⟨39395, by norm_num⟩, p := 472763, hp := Block39168.hp472763, r := 237030, t := 441510, hrt := by decide, hc1 := Block39168.hc1472763, hpExp := Block39168.hpExp472763, ht := by decide },
  { original := ⟨39396, by norm_num⟩, p := 472799, hp := Block39168.hp472799, r := 353328, t := 183179, hrt := by decide, hc1 := Block39168.hc1472799, hpExp := Block39168.hpExp472799, ht := by decide },
  { original := ⟨39397, by norm_num⟩, p := 472831, hp := Block39168.hp472831, r := 460145, t := 32808, hrt := by decide, hc1 := Block39168.hc1472831, hpExp := Block39168.hpExp472831, ht := by decide },
  { original := ⟨39398, by norm_num⟩, p := 472837, hp := Block39168.hp472837, r := 366296, t := 421050, hrt := by decide, hc1 := Block39168.hc1472837, hpExp := Block39168.hpExp472837, ht := by decide },
  { original := ⟨39399, by norm_num⟩, p := 472847, hp := Block39168.hp472847, r := 81634, t := 384451, hrt := by decide, hc1 := Block39168.hc1472847, hpExp := Block39168.hpExp472847, ht := by decide },
  { original := ⟨39400, by norm_num⟩, p := 472847, hp := Block39168.hp472847, r := 148240, t := 130649, hrt := by decide, hc1 := Block39168.hc1472847, hpExp := Block39168.hpExp472847, ht := by decide },
  { original := ⟨39401, by norm_num⟩, p := 472847, hp := Block39168.hp472847, r := 161280, t := 430594, hrt := by decide, hc1 := Block39168.hc1472847, hpExp := Block39168.hpExp472847, ht := by decide },
  { original := ⟨39402, by norm_num⟩, p := 472921, hp := Block39168.hp472921, r := 282191, t := 46669, hrt := by decide, hc1 := Block39168.hc1472921, hpExp := Block39168.hpExp472921, ht := by decide },
  { original := ⟨39403, by norm_num⟩, p := 472937, hp := Block39168.hp472937, r := 350357, t := 384718, hrt := by decide, hc1 := Block39168.hc1472937, hpExp := Block39168.hpExp472937, ht := by decide },
  { original := ⟨39404, by norm_num⟩, p := 472939, hp := Block39168.hp472939, r := 438127, t := 192871, hrt := by decide, hc1 := Block39168.hc1472939, hpExp := Block39168.hpExp472939, ht := by decide },
  { original := ⟨39405, by norm_num⟩, p := 472963, hp := Block39168.hp472963, r := 189679, t := 254905, hrt := by decide, hc1 := Block39168.hc1472963, hpExp := Block39168.hpExp472963, ht := by decide },
  { original := ⟨39406, by norm_num⟩, p := 472993, hp := Block39168.hp472993, r := 283287, t := 380034, hrt := by decide, hc1 := Block39168.hc1472993, hpExp := Block39168.hpExp472993, ht := by decide },
  { original := ⟨39407, by norm_num⟩, p := 472993, hp := Block39168.hp472993, r := 307132, t := 271862, hrt := by decide, hc1 := Block39168.hc1472993, hpExp := Block39168.hpExp472993, ht := by decide },
  { original := ⟨39408, by norm_num⟩, p := 472993, hp := Block39168.hp472993, r := 340781, t := 294090, hrt := by decide, hc1 := Block39168.hc1472993, hpExp := Block39168.hpExp472993, ht := by decide },
  { original := ⟨39409, by norm_num⟩, p := 473009, hp := Block39168.hp473009, r := 330697, t := 340920, hrt := by decide, hc1 := Block39168.hc1473009, hpExp := Block39168.hpExp473009, ht := by decide },
  { original := ⟨39410, by norm_num⟩, p := 473027, hp := Block39168.hp473027, r := 419763, t := 33573, hrt := by decide, hc1 := Block39168.hc1473027, hpExp := Block39168.hpExp473027, ht := by decide },
  { original := ⟨39411, by norm_num⟩, p := 473089, hp := Block39168.hp473089, r := 128617, t := 121286, hrt := by decide, hc1 := Block39168.hc1473089, hpExp := Block39168.hpExp473089, ht := by decide },
  { original := ⟨39412, by norm_num⟩, p := 473101, hp := Block39168.hp473101, r := 154880, t := 230246, hrt := by decide, hc1 := Block39168.hc1473101, hpExp := Block39168.hpExp473101, ht := by decide },
  { original := ⟨39413, by norm_num⟩, p := 473117, hp := Block39168.hp473117, r := 66441, t := 54352, hrt := by decide, hc1 := Block39168.hc1473117, hpExp := Block39168.hpExp473117, ht := by decide },
  { original := ⟨39414, by norm_num⟩, p := 473141, hp := Block39168.hp473141, r := 101948, t := 376499, hrt := by decide, hc1 := Block39168.hc1473141, hpExp := Block39168.hpExp473141, ht := by decide },
  { original := ⟨39415, by norm_num⟩, p := 473147, hp := Block39168.hp473147, r := 97638, t := 170364, hrt := by decide, hc1 := Block39168.hc1473147, hpExp := Block39168.hpExp473147, ht := by decide },
  { original := ⟨39416, by norm_num⟩, p := 473147, hp := Block39168.hp473147, r := 315225, t := 35791, hrt := by decide, hc1 := Block39168.hc1473147, hpExp := Block39168.hpExp473147, ht := by decide },
  { original := ⟨39417, by norm_num⟩, p := 473147, hp := Block39168.hp473147, r := 472742, t := 266992, hrt := by decide, hc1 := Block39168.hc1473147, hpExp := Block39168.hpExp473147, ht := by decide },
  { original := ⟨39418, by norm_num⟩, p := 473159, hp := Block39168.hp473159, r := 219185, t := 95718, hrt := by decide, hc1 := Block39168.hc1473159, hpExp := Block39168.hpExp473159, ht := by decide },
  { original := ⟨39419, by norm_num⟩, p := 473167, hp := Block39168.hp473167, r := 204391, t := 107554, hrt := by decide, hc1 := Block39168.hc1473167, hpExp := Block39168.hpExp473167, ht := by decide },
  { original := ⟨39420, by norm_num⟩, p := 473167, hp := Block39168.hp473167, r := 275664, t := 14650, hrt := by decide, hc1 := Block39168.hc1473167, hpExp := Block39168.hpExp473167, ht := by decide },
  { original := ⟨39421, by norm_num⟩, p := 473167, hp := Block39168.hp473167, r := 281553, t := 350963, hrt := by decide, hc1 := Block39168.hc1473167, hpExp := Block39168.hpExp473167, ht := by decide },
  { original := ⟨39422, by norm_num⟩, p := 473173, hp := Block39168.hp473173, r := 271211, t := 263072, hrt := by decide, hc1 := Block39168.hc1473173, hpExp := Block39168.hpExp473173, ht := by decide },
  { original := ⟨39423, by norm_num⟩, p := 473191, hp := Block39168.hp473191, r := 63059, t := 133558, hrt := by decide, hc1 := Block39168.hc1473191, hpExp := Block39168.hpExp473191, ht := by decide },
  { original := ⟨39424, by norm_num⟩, p := 473197, hp := Block39168.hp473197, r := 116973, t := 357405, hrt := by decide, hc1 := Block39168.hc1473197, hpExp := Block39168.hpExp473197, ht := by decide },
  { original := ⟨39425, by norm_num⟩, p := 473201, hp := Block39168.hp473201, r := 290757, t := 392049, hrt := by decide, hc1 := Block39168.hc1473201, hpExp := Block39168.hpExp473201, ht := by decide },
  { original := ⟨39426, by norm_num⟩, p := 473203, hp := Block39168.hp473203, r := 428936, t := 367509, hrt := by decide, hc1 := Block39168.hc1473203, hpExp := Block39168.hpExp473203, ht := by decide },
  { original := ⟨39427, by norm_num⟩, p := 473219, hp := Block39168.hp473219, r := 66986, t := 361876, hrt := by decide, hc1 := Block39168.hc1473219, hpExp := Block39168.hpExp473219, ht := by decide },
  { original := ⟨39428, by norm_num⟩, p := 473227, hp := Block39168.hp473227, r := 406918, t := 171031, hrt := by decide, hc1 := Block39168.hc1473227, hpExp := Block39168.hpExp473227, ht := by decide },
  { original := ⟨39429, by norm_num⟩, p := 473257, hp := Block39168.hp473257, r := 307597, t := 34604, hrt := by decide, hc1 := Block39168.hc1473257, hpExp := Block39168.hpExp473257, ht := by decide },
  { original := ⟨39430, by norm_num⟩, p := 473287, hp := Block39168.hp473287, r := 109662, t := 451751, hrt := by decide, hc1 := Block39168.hc1473287, hpExp := Block39168.hpExp473287, ht := by decide },
  { original := ⟨39431, by norm_num⟩, p := 473293, hp := Block39168.hp473293, r := 47536, t := 324867, hrt := by decide, hc1 := Block39168.hc1473293, hpExp := Block39168.hpExp473293, ht := by decide },
  { original := ⟨39432, by norm_num⟩, p := 473293, hp := Block39168.hp473293, r := 258568, t := 381702, hrt := by decide, hc1 := Block39168.hc1473293, hpExp := Block39168.hpExp473293, ht := by decide },
  { original := ⟨39433, by norm_num⟩, p := 473293, hp := Block39168.hp473293, r := 431742, t := 240017, hrt := by decide, hc1 := Block39168.hc1473293, hpExp := Block39168.hpExp473293, ht := by decide },
  { original := ⟨39434, by norm_num⟩, p := 473327, hp := Block39168.hp473327, r := 339678, t := 227964, hrt := by decide, hc1 := Block39168.hc1473327, hpExp := Block39168.hpExp473327, ht := by decide },
  { original := ⟨39435, by norm_num⟩, p := 473351, hp := Block39168.hp473351, r := 119765, t := 191584, hrt := by decide, hc1 := Block39168.hc1473351, hpExp := Block39168.hpExp473351, ht := by decide },
  { original := ⟨39436, by norm_num⟩, p := 473351, hp := Block39168.hp473351, r := 212780, t := 135835, hrt := by decide, hc1 := Block39168.hc1473351, hpExp := Block39168.hpExp473351, ht := by decide },
  { original := ⟨39437, by norm_num⟩, p := 473351, hp := Block39168.hp473351, r := 234091, t := 145932, hrt := by decide, hc1 := Block39168.hc1473351, hpExp := Block39168.hpExp473351, ht := by decide },
  { original := ⟨39438, by norm_num⟩, p := 473377, hp := Block39168.hp473377, r := 298541, t := 17035, hrt := by decide, hc1 := Block39168.hc1473377, hpExp := Block39168.hpExp473377, ht := by decide },
  { original := ⟨39439, by norm_num⟩, p := 473411, hp := Block39168.hp473411, r := 170366, t := 308291, hrt := by decide, hc1 := Block39168.hc1473411, hpExp := Block39168.hpExp473411, ht := by decide },
  { original := ⟨39440, by norm_num⟩, p := 473443, hp := Block39168.hp473443, r := 156491, t := 205560, hrt := by decide, hc1 := Block39168.hc1473443, hpExp := Block39168.hpExp473443, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime39168 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert39168 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert39168_original : CertSeq 39168 cert39168 := by intro i; fin_cases i <;> rfl

theorem cert39168_rawRoot (i : Fin 256) : rawEval (cert39168 i).p (cert39168 i).r = 0 := by
  exact cert_rawRoot (cert39168 i)

@[simp] theorem prime39168_absNorm (i : Fin 256) :
    (prime39168 i).asIdeal.absNorm = (cert39168 i).p := by
  simp [prime39168]

@[simp] theorem prime39168_inertiaDeg (i : Fin 256) :
    (prime39168 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime39168]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert39168_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert39168_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime39168_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime39168_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
