import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block27136
theorem hp314399 : Nat.Prime 314399 := by norm_num
theorem hc1314399 : (K28Cubic.c1 : ZMod 314399) ≠ 0 := by decide
theorem hpExp314399 : ¬ 314399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 314399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp314407 : Nat.Prime 314407 := by norm_num
theorem hc1314407 : (K28Cubic.c1 : ZMod 314407) ≠ 0 := by decide
theorem hpExp314407 : ¬ 314407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 314407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp314423 : Nat.Prime 314423 := by norm_num
theorem hc1314423 : (K28Cubic.c1 : ZMod 314423) ≠ 0 := by decide
theorem hpExp314423 : ¬ 314423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 314423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp314491 : Nat.Prime 314491 := by norm_num
theorem hc1314491 : (K28Cubic.c1 : ZMod 314491) ≠ 0 := by decide
theorem hpExp314491 : ¬ 314491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 314491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp314497 : Nat.Prime 314497 := by norm_num
theorem hc1314497 : (K28Cubic.c1 : ZMod 314497) ≠ 0 := by decide
theorem hpExp314497 : ¬ 314497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 314497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp314513 : Nat.Prime 314513 := by norm_num
theorem hc1314513 : (K28Cubic.c1 : ZMod 314513) ≠ 0 := by decide
theorem hpExp314513 : ¬ 314513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 314513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp314527 : Nat.Prime 314527 := by norm_num
theorem hc1314527 : (K28Cubic.c1 : ZMod 314527) ≠ 0 := by decide
theorem hpExp314527 : ¬ 314527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 314527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp314543 : Nat.Prime 314543 := by norm_num
theorem hc1314543 : (K28Cubic.c1 : ZMod 314543) ≠ 0 := by decide
theorem hpExp314543 : ¬ 314543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 314543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp314549 : Nat.Prime 314549 := by norm_num
theorem hc1314549 : (K28Cubic.c1 : ZMod 314549) ≠ 0 := by decide
theorem hpExp314549 : ¬ 314549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 314549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp314591 : Nat.Prime 314591 := by norm_num
theorem hc1314591 : (K28Cubic.c1 : ZMod 314591) ≠ 0 := by decide
theorem hpExp314591 : ¬ 314591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 314591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp314597 : Nat.Prime 314597 := by norm_num
theorem hc1314597 : (K28Cubic.c1 : ZMod 314597) ≠ 0 := by decide
theorem hpExp314597 : ¬ 314597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 314597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp314599 : Nat.Prime 314599 := by norm_num
theorem hc1314599 : (K28Cubic.c1 : ZMod 314599) ≠ 0 := by decide
theorem hpExp314599 : ¬ 314599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 314599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp314603 : Nat.Prime 314603 := by norm_num
theorem hc1314603 : (K28Cubic.c1 : ZMod 314603) ≠ 0 := by decide
theorem hpExp314603 : ¬ 314603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 314603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp314623 : Nat.Prime 314623 := by norm_num
theorem hc1314623 : (K28Cubic.c1 : ZMod 314623) ≠ 0 := by decide
theorem hpExp314623 : ¬ 314623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 314623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp314627 : Nat.Prime 314627 := by norm_num
theorem hc1314627 : (K28Cubic.c1 : ZMod 314627) ≠ 0 := by decide
theorem hpExp314627 : ¬ 314627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 314627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp314641 : Nat.Prime 314641 := by norm_num
theorem hc1314641 : (K28Cubic.c1 : ZMod 314641) ≠ 0 := by decide
theorem hpExp314641 : ¬ 314641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 314641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp314651 : Nat.Prime 314651 := by norm_num
theorem hc1314651 : (K28Cubic.c1 : ZMod 314651) ≠ 0 := by decide
theorem hpExp314651 : ¬ 314651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 314651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp314711 : Nat.Prime 314711 := by norm_num
theorem hc1314711 : (K28Cubic.c1 : ZMod 314711) ≠ 0 := by decide
theorem hpExp314711 : ¬ 314711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 314711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp314719 : Nat.Prime 314719 := by norm_num
theorem hc1314719 : (K28Cubic.c1 : ZMod 314719) ≠ 0 := by decide
theorem hpExp314719 : ¬ 314719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 314719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp314747 : Nat.Prime 314747 := by norm_num
theorem hc1314747 : (K28Cubic.c1 : ZMod 314747) ≠ 0 := by decide
theorem hpExp314747 : ¬ 314747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 314747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp314771 : Nat.Prime 314771 := by norm_num
theorem hc1314771 : (K28Cubic.c1 : ZMod 314771) ≠ 0 := by decide
theorem hpExp314771 : ¬ 314771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 314771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp314807 : Nat.Prime 314807 := by norm_num
theorem hc1314807 : (K28Cubic.c1 : ZMod 314807) ≠ 0 := by decide
theorem hpExp314807 : ¬ 314807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 314807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp314813 : Nat.Prime 314813 := by norm_num
theorem hc1314813 : (K28Cubic.c1 : ZMod 314813) ≠ 0 := by decide
theorem hpExp314813 : ¬ 314813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 314813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp314827 : Nat.Prime 314827 := by norm_num
theorem hc1314827 : (K28Cubic.c1 : ZMod 314827) ≠ 0 := by decide
theorem hpExp314827 : ¬ 314827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 314827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp314879 : Nat.Prime 314879 := by norm_num
theorem hc1314879 : (K28Cubic.c1 : ZMod 314879) ≠ 0 := by decide
theorem hpExp314879 : ¬ 314879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 314879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp314903 : Nat.Prime 314903 := by norm_num
theorem hc1314903 : (K28Cubic.c1 : ZMod 314903) ≠ 0 := by decide
theorem hpExp314903 : ¬ 314903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 314903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp314927 : Nat.Prime 314927 := by norm_num
theorem hc1314927 : (K28Cubic.c1 : ZMod 314927) ≠ 0 := by decide
theorem hpExp314927 : ¬ 314927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 314927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp314933 : Nat.Prime 314933 := by norm_num
theorem hc1314933 : (K28Cubic.c1 : ZMod 314933) ≠ 0 := by decide
theorem hpExp314933 : ¬ 314933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 314933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp314953 : Nat.Prime 314953 := by norm_num
theorem hc1314953 : (K28Cubic.c1 : ZMod 314953) ≠ 0 := by decide
theorem hpExp314953 : ¬ 314953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 314953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp314957 : Nat.Prime 314957 := by norm_num
theorem hc1314957 : (K28Cubic.c1 : ZMod 314957) ≠ 0 := by decide
theorem hpExp314957 : ¬ 314957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 314957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp314983 : Nat.Prime 314983 := by norm_num
theorem hc1314983 : (K28Cubic.c1 : ZMod 314983) ≠ 0 := by decide
theorem hpExp314983 : ¬ 314983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 314983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp314989 : Nat.Prime 314989 := by norm_num
theorem hc1314989 : (K28Cubic.c1 : ZMod 314989) ≠ 0 := by decide
theorem hpExp314989 : ¬ 314989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 314989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp315011 : Nat.Prime 315011 := by norm_num
theorem hc1315011 : (K28Cubic.c1 : ZMod 315011) ≠ 0 := by decide
theorem hpExp315011 : ¬ 315011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 315011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp315013 : Nat.Prime 315013 := by norm_num
theorem hc1315013 : (K28Cubic.c1 : ZMod 315013) ≠ 0 := by decide
theorem hpExp315013 : ¬ 315013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 315013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp315047 : Nat.Prime 315047 := by norm_num
theorem hc1315047 : (K28Cubic.c1 : ZMod 315047) ≠ 0 := by decide
theorem hpExp315047 : ¬ 315047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 315047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp315059 : Nat.Prime 315059 := by norm_num
theorem hc1315059 : (K28Cubic.c1 : ZMod 315059) ≠ 0 := by decide
theorem hpExp315059 : ¬ 315059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 315059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp315083 : Nat.Prime 315083 := by norm_num
theorem hc1315083 : (K28Cubic.c1 : ZMod 315083) ≠ 0 := by decide
theorem hpExp315083 : ¬ 315083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 315083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp315097 : Nat.Prime 315097 := by norm_num
theorem hc1315097 : (K28Cubic.c1 : ZMod 315097) ≠ 0 := by decide
theorem hpExp315097 : ¬ 315097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 315097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp315103 : Nat.Prime 315103 := by norm_num
theorem hc1315103 : (K28Cubic.c1 : ZMod 315103) ≠ 0 := by decide
theorem hpExp315103 : ¬ 315103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 315103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp315109 : Nat.Prime 315109 := by norm_num
theorem hc1315109 : (K28Cubic.c1 : ZMod 315109) ≠ 0 := by decide
theorem hpExp315109 : ¬ 315109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 315109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp315127 : Nat.Prime 315127 := by norm_num
theorem hc1315127 : (K28Cubic.c1 : ZMod 315127) ≠ 0 := by decide
theorem hpExp315127 : ¬ 315127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 315127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp315181 : Nat.Prime 315181 := by norm_num
theorem hc1315181 : (K28Cubic.c1 : ZMod 315181) ≠ 0 := by decide
theorem hpExp315181 : ¬ 315181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 315181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp315193 : Nat.Prime 315193 := by norm_num
theorem hc1315193 : (K28Cubic.c1 : ZMod 315193) ≠ 0 := by decide
theorem hpExp315193 : ¬ 315193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 315193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp315199 : Nat.Prime 315199 := by norm_num
theorem hc1315199 : (K28Cubic.c1 : ZMod 315199) ≠ 0 := by decide
theorem hpExp315199 : ¬ 315199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 315199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp315223 : Nat.Prime 315223 := by norm_num
theorem hc1315223 : (K28Cubic.c1 : ZMod 315223) ≠ 0 := by decide
theorem hpExp315223 : ¬ 315223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 315223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp315247 : Nat.Prime 315247 := by norm_num
theorem hc1315247 : (K28Cubic.c1 : ZMod 315247) ≠ 0 := by decide
theorem hpExp315247 : ¬ 315247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 315247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp315251 : Nat.Prime 315251 := by norm_num
theorem hc1315251 : (K28Cubic.c1 : ZMod 315251) ≠ 0 := by decide
theorem hpExp315251 : ¬ 315251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 315251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp315257 : Nat.Prime 315257 := by norm_num
theorem hc1315257 : (K28Cubic.c1 : ZMod 315257) ≠ 0 := by decide
theorem hpExp315257 : ¬ 315257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 315257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp315269 : Nat.Prime 315269 := by norm_num
theorem hc1315269 : (K28Cubic.c1 : ZMod 315269) ≠ 0 := by decide
theorem hpExp315269 : ¬ 315269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 315269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp315281 : Nat.Prime 315281 := by norm_num
theorem hc1315281 : (K28Cubic.c1 : ZMod 315281) ≠ 0 := by decide
theorem hpExp315281 : ¬ 315281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 315281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp315313 : Nat.Prime 315313 := by norm_num
theorem hc1315313 : (K28Cubic.c1 : ZMod 315313) ≠ 0 := by decide
theorem hpExp315313 : ¬ 315313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 315313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp315361 : Nat.Prime 315361 := by norm_num
theorem hc1315361 : (K28Cubic.c1 : ZMod 315361) ≠ 0 := by decide
theorem hpExp315361 : ¬ 315361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 315361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp315373 : Nat.Prime 315373 := by norm_num
theorem hc1315373 : (K28Cubic.c1 : ZMod 315373) ≠ 0 := by decide
theorem hpExp315373 : ¬ 315373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 315373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp315377 : Nat.Prime 315377 := by norm_num
theorem hc1315377 : (K28Cubic.c1 : ZMod 315377) ≠ 0 := by decide
theorem hpExp315377 : ¬ 315377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 315377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp315389 : Nat.Prime 315389 := by norm_num
theorem hc1315389 : (K28Cubic.c1 : ZMod 315389) ≠ 0 := by decide
theorem hpExp315389 : ¬ 315389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 315389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp315407 : Nat.Prime 315407 := by norm_num
theorem hc1315407 : (K28Cubic.c1 : ZMod 315407) ≠ 0 := by decide
theorem hpExp315407 : ¬ 315407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 315407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp315421 : Nat.Prime 315421 := by norm_num
theorem hc1315421 : (K28Cubic.c1 : ZMod 315421) ≠ 0 := by decide
theorem hpExp315421 : ¬ 315421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 315421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp315461 : Nat.Prime 315461 := by norm_num
theorem hc1315461 : (K28Cubic.c1 : ZMod 315461) ≠ 0 := by decide
theorem hpExp315461 : ¬ 315461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 315461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp315467 : Nat.Prime 315467 := by norm_num
theorem hc1315467 : (K28Cubic.c1 : ZMod 315467) ≠ 0 := by decide
theorem hpExp315467 : ¬ 315467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 315467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp315481 : Nat.Prime 315481 := by norm_num
theorem hc1315481 : (K28Cubic.c1 : ZMod 315481) ≠ 0 := by decide
theorem hpExp315481 : ¬ 315481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 315481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp315493 : Nat.Prime 315493 := by norm_num
theorem hc1315493 : (K28Cubic.c1 : ZMod 315493) ≠ 0 := by decide
theorem hpExp315493 : ¬ 315493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 315493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp315517 : Nat.Prime 315517 := by norm_num
theorem hc1315517 : (K28Cubic.c1 : ZMod 315517) ≠ 0 := by decide
theorem hpExp315517 : ¬ 315517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 315517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp315521 : Nat.Prime 315521 := by norm_num
theorem hc1315521 : (K28Cubic.c1 : ZMod 315521) ≠ 0 := by decide
theorem hpExp315521 : ¬ 315521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 315521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp315527 : Nat.Prime 315527 := by norm_num
theorem hc1315527 : (K28Cubic.c1 : ZMod 315527) ≠ 0 := by decide
theorem hpExp315527 : ¬ 315527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 315527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp315529 : Nat.Prime 315529 := by norm_num
theorem hc1315529 : (K28Cubic.c1 : ZMod 315529) ≠ 0 := by decide
theorem hpExp315529 : ¬ 315529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 315529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp315551 : Nat.Prime 315551 := by norm_num
theorem hc1315551 : (K28Cubic.c1 : ZMod 315551) ≠ 0 := by decide
theorem hpExp315551 : ¬ 315551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 315551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp315569 : Nat.Prime 315569 := by norm_num
theorem hc1315569 : (K28Cubic.c1 : ZMod 315569) ≠ 0 := by decide
theorem hpExp315569 : ¬ 315569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 315569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp315593 : Nat.Prime 315593 := by norm_num
theorem hc1315593 : (K28Cubic.c1 : ZMod 315593) ≠ 0 := by decide
theorem hpExp315593 : ¬ 315593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 315593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp315617 : Nat.Prime 315617 := by norm_num
theorem hc1315617 : (K28Cubic.c1 : ZMod 315617) ≠ 0 := by decide
theorem hpExp315617 : ¬ 315617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 315617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp315631 : Nat.Prime 315631 := by norm_num
theorem hc1315631 : (K28Cubic.c1 : ZMod 315631) ≠ 0 := by decide
theorem hpExp315631 : ¬ 315631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 315631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp315677 : Nat.Prime 315677 := by norm_num
theorem hc1315677 : (K28Cubic.c1 : ZMod 315677) ≠ 0 := by decide
theorem hpExp315677 : ¬ 315677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 315677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp315697 : Nat.Prime 315697 := by norm_num
theorem hc1315697 : (K28Cubic.c1 : ZMod 315697) ≠ 0 := by decide
theorem hpExp315697 : ¬ 315697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 315697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp315701 : Nat.Prime 315701 := by norm_num
theorem hc1315701 : (K28Cubic.c1 : ZMod 315701) ≠ 0 := by decide
theorem hpExp315701 : ¬ 315701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 315701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp315743 : Nat.Prime 315743 := by norm_num
theorem hc1315743 : (K28Cubic.c1 : ZMod 315743) ≠ 0 := by decide
theorem hpExp315743 : ¬ 315743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 315743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp315751 : Nat.Prime 315751 := by norm_num
theorem hc1315751 : (K28Cubic.c1 : ZMod 315751) ≠ 0 := by decide
theorem hpExp315751 : ¬ 315751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 315751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp315779 : Nat.Prime 315779 := by norm_num
theorem hc1315779 : (K28Cubic.c1 : ZMod 315779) ≠ 0 := by decide
theorem hpExp315779 : ¬ 315779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 315779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp315803 : Nat.Prime 315803 := by norm_num
theorem hc1315803 : (K28Cubic.c1 : ZMod 315803) ≠ 0 := by decide
theorem hpExp315803 : ¬ 315803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 315803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp315811 : Nat.Prime 315811 := by norm_num
theorem hc1315811 : (K28Cubic.c1 : ZMod 315811) ≠ 0 := by decide
theorem hpExp315811 : ¬ 315811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 315811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp315881 : Nat.Prime 315881 := by norm_num
theorem hc1315881 : (K28Cubic.c1 : ZMod 315881) ≠ 0 := by decide
theorem hpExp315881 : ¬ 315881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 315881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp315883 : Nat.Prime 315883 := by norm_num
theorem hc1315883 : (K28Cubic.c1 : ZMod 315883) ≠ 0 := by decide
theorem hpExp315883 : ¬ 315883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 315883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp315893 : Nat.Prime 315893 := by norm_num
theorem hc1315893 : (K28Cubic.c1 : ZMod 315893) ≠ 0 := by decide
theorem hpExp315893 : ¬ 315893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 315893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp315899 : Nat.Prime 315899 := by norm_num
theorem hc1315899 : (K28Cubic.c1 : ZMod 315899) ≠ 0 := by decide
theorem hpExp315899 : ¬ 315899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 315899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp315907 : Nat.Prime 315907 := by norm_num
theorem hc1315907 : (K28Cubic.c1 : ZMod 315907) ≠ 0 := by decide
theorem hpExp315907 : ¬ 315907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 315907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp315949 : Nat.Prime 315949 := by norm_num
theorem hc1315949 : (K28Cubic.c1 : ZMod 315949) ≠ 0 := by decide
theorem hpExp315949 : ¬ 315949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 315949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp315961 : Nat.Prime 315961 := by norm_num
theorem hc1315961 : (K28Cubic.c1 : ZMod 315961) ≠ 0 := by decide
theorem hpExp315961 : ¬ 315961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 315961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp315967 : Nat.Prime 315967 := by norm_num
theorem hc1315967 : (K28Cubic.c1 : ZMod 315967) ≠ 0 := by decide
theorem hpExp315967 : ¬ 315967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 315967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp315977 : Nat.Prime 315977 := by norm_num
theorem hc1315977 : (K28Cubic.c1 : ZMod 315977) ≠ 0 := by decide
theorem hpExp315977 : ¬ 315977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 315977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp316003 : Nat.Prime 316003 := by norm_num
theorem hc1316003 : (K28Cubic.c1 : ZMod 316003) ≠ 0 := by decide
theorem hpExp316003 : ¬ 316003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 316003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp316031 : Nat.Prime 316031 := by norm_num
theorem hc1316031 : (K28Cubic.c1 : ZMod 316031) ≠ 0 := by decide
theorem hpExp316031 : ¬ 316031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 316031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp316033 : Nat.Prime 316033 := by norm_num
theorem hc1316033 : (K28Cubic.c1 : ZMod 316033) ≠ 0 := by decide
theorem hpExp316033 : ¬ 316033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 316033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp316037 : Nat.Prime 316037 := by norm_num
theorem hc1316037 : (K28Cubic.c1 : ZMod 316037) ≠ 0 := by decide
theorem hpExp316037 : ¬ 316037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 316037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp316051 : Nat.Prime 316051 := by norm_num
theorem hc1316051 : (K28Cubic.c1 : ZMod 316051) ≠ 0 := by decide
theorem hpExp316051 : ¬ 316051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 316051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp316067 : Nat.Prime 316067 := by norm_num
theorem hc1316067 : (K28Cubic.c1 : ZMod 316067) ≠ 0 := by decide
theorem hpExp316067 : ¬ 316067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 316067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp316087 : Nat.Prime 316087 := by norm_num
theorem hc1316087 : (K28Cubic.c1 : ZMod 316087) ≠ 0 := by decide
theorem hpExp316087 : ¬ 316087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 316087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp316097 : Nat.Prime 316097 := by norm_num
theorem hc1316097 : (K28Cubic.c1 : ZMod 316097) ≠ 0 := by decide
theorem hpExp316097 : ¬ 316097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 316097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp316109 : Nat.Prime 316109 := by norm_num
theorem hc1316109 : (K28Cubic.c1 : ZMod 316109) ≠ 0 := by decide
theorem hpExp316109 : ¬ 316109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 316109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp316139 : Nat.Prime 316139 := by norm_num
theorem hc1316139 : (K28Cubic.c1 : ZMod 316139) ≠ 0 := by decide
theorem hpExp316139 : ¬ 316139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 316139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp316177 : Nat.Prime 316177 := by norm_num
theorem hc1316177 : (K28Cubic.c1 : ZMod 316177) ≠ 0 := by decide
theorem hpExp316177 : ¬ 316177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 316177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp316189 : Nat.Prime 316189 := by norm_num
theorem hc1316189 : (K28Cubic.c1 : ZMod 316189) ≠ 0 := by decide
theorem hpExp316189 : ¬ 316189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 316189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp316193 : Nat.Prime 316193 := by norm_num
theorem hc1316193 : (K28Cubic.c1 : ZMod 316193) ≠ 0 := by decide
theorem hpExp316193 : ¬ 316193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 316193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp316219 : Nat.Prime 316219 := by norm_num
theorem hc1316219 : (K28Cubic.c1 : ZMod 316219) ≠ 0 := by decide
theorem hpExp316219 : ¬ 316219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 316219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp316223 : Nat.Prime 316223 := by norm_num
theorem hc1316223 : (K28Cubic.c1 : ZMod 316223) ≠ 0 := by decide
theorem hpExp316223 : ¬ 316223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 316223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp316241 : Nat.Prime 316241 := by norm_num
theorem hc1316241 : (K28Cubic.c1 : ZMod 316241) ≠ 0 := by decide
theorem hpExp316241 : ¬ 316241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 316241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp316243 : Nat.Prime 316243 := by norm_num
theorem hc1316243 : (K28Cubic.c1 : ZMod 316243) ≠ 0 := by decide
theorem hpExp316243 : ¬ 316243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 316243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp316259 : Nat.Prime 316259 := by norm_num
theorem hc1316259 : (K28Cubic.c1 : ZMod 316259) ≠ 0 := by decide
theorem hpExp316259 : ¬ 316259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 316259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp316297 : Nat.Prime 316297 := by norm_num
theorem hc1316297 : (K28Cubic.c1 : ZMod 316297) ≠ 0 := by decide
theorem hpExp316297 : ¬ 316297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 316297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp316301 : Nat.Prime 316301 := by norm_num
theorem hc1316301 : (K28Cubic.c1 : ZMod 316301) ≠ 0 := by decide
theorem hpExp316301 : ¬ 316301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 316301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp316321 : Nat.Prime 316321 := by norm_num
theorem hc1316321 : (K28Cubic.c1 : ZMod 316321) ≠ 0 := by decide
theorem hpExp316321 : ¬ 316321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 316321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp316339 : Nat.Prime 316339 := by norm_num
theorem hc1316339 : (K28Cubic.c1 : ZMod 316339) ≠ 0 := by decide
theorem hpExp316339 : ¬ 316339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 316339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp316343 : Nat.Prime 316343 := by norm_num
theorem hc1316343 : (K28Cubic.c1 : ZMod 316343) ≠ 0 := by decide
theorem hpExp316343 : ¬ 316343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 316343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp316363 : Nat.Prime 316363 := by norm_num
theorem hc1316363 : (K28Cubic.c1 : ZMod 316363) ≠ 0 := by decide
theorem hpExp316363 : ¬ 316363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 316363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp316373 : Nat.Prime 316373 := by norm_num
theorem hc1316373 : (K28Cubic.c1 : ZMod 316373) ≠ 0 := by decide
theorem hpExp316373 : ¬ 316373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 316373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp316391 : Nat.Prime 316391 := by norm_num
theorem hc1316391 : (K28Cubic.c1 : ZMod 316391) ≠ 0 := by decide
theorem hpExp316391 : ¬ 316391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 316391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp316403 : Nat.Prime 316403 := by norm_num
theorem hc1316403 : (K28Cubic.c1 : ZMod 316403) ≠ 0 := by decide
theorem hpExp316403 : ¬ 316403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 316403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp316423 : Nat.Prime 316423 := by norm_num
theorem hc1316423 : (K28Cubic.c1 : ZMod 316423) ≠ 0 := by decide
theorem hpExp316423 : ¬ 316423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 316423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp316429 : Nat.Prime 316429 := by norm_num
theorem hc1316429 : (K28Cubic.c1 : ZMod 316429) ≠ 0 := by decide
theorem hpExp316429 : ¬ 316429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 316429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp316439 : Nat.Prime 316439 := by norm_num
theorem hc1316439 : (K28Cubic.c1 : ZMod 316439) ≠ 0 := by decide
theorem hpExp316439 : ¬ 316439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 316439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp316469 : Nat.Prime 316469 := by norm_num
theorem hc1316469 : (K28Cubic.c1 : ZMod 316469) ≠ 0 := by decide
theorem hpExp316469 : ¬ 316469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 316469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp316471 : Nat.Prime 316471 := by norm_num
theorem hc1316471 : (K28Cubic.c1 : ZMod 316471) ≠ 0 := by decide
theorem hpExp316471 : ¬ 316471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 316471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp316499 : Nat.Prime 316499 := by norm_num
theorem hc1316499 : (K28Cubic.c1 : ZMod 316499) ≠ 0 := by decide
theorem hpExp316499 : ¬ 316499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 316499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp316501 : Nat.Prime 316501 := by norm_num
theorem hc1316501 : (K28Cubic.c1 : ZMod 316501) ≠ 0 := by decide
theorem hpExp316501 : ¬ 316501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 316501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp316507 : Nat.Prime 316507 := by norm_num
theorem hc1316507 : (K28Cubic.c1 : ZMod 316507) ≠ 0 := by decide
theorem hpExp316507 : ¬ 316507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 316507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp316531 : Nat.Prime 316531 := by norm_num
theorem hc1316531 : (K28Cubic.c1 : ZMod 316531) ≠ 0 := by decide
theorem hpExp316531 : ¬ 316531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 316531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp316567 : Nat.Prime 316567 := by norm_num
theorem hc1316567 : (K28Cubic.c1 : ZMod 316567) ≠ 0 := by decide
theorem hpExp316567 : ¬ 316567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 316567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp316583 : Nat.Prime 316583 := by norm_num
theorem hc1316583 : (K28Cubic.c1 : ZMod 316583) ≠ 0 := by decide
theorem hpExp316583 : ¬ 316583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 316583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp316621 : Nat.Prime 316621 := by norm_num
theorem hc1316621 : (K28Cubic.c1 : ZMod 316621) ≠ 0 := by decide
theorem hpExp316621 : ¬ 316621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 316621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp316633 : Nat.Prime 316633 := by norm_num
theorem hc1316633 : (K28Cubic.c1 : ZMod 316633) ≠ 0 := by decide
theorem hpExp316633 : ¬ 316633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 316633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp316637 : Nat.Prime 316637 := by norm_num
theorem hc1316637 : (K28Cubic.c1 : ZMod 316637) ≠ 0 := by decide
theorem hpExp316637 : ¬ 316637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 316637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp316649 : Nat.Prime 316649 := by norm_num
theorem hc1316649 : (K28Cubic.c1 : ZMod 316649) ≠ 0 := by decide
theorem hpExp316649 : ¬ 316649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 316649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp316681 : Nat.Prime 316681 := by norm_num
theorem hc1316681 : (K28Cubic.c1 : ZMod 316681) ≠ 0 := by decide
theorem hpExp316681 : ¬ 316681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 316681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp316691 : Nat.Prime 316691 := by norm_num
theorem hc1316691 : (K28Cubic.c1 : ZMod 316691) ≠ 0 := by decide
theorem hpExp316691 : ¬ 316691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 316691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp316697 : Nat.Prime 316697 := by norm_num
theorem hc1316697 : (K28Cubic.c1 : ZMod 316697) ≠ 0 := by decide
theorem hpExp316697 : ¬ 316697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 316697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp316699 : Nat.Prime 316699 := by norm_num
theorem hc1316699 : (K28Cubic.c1 : ZMod 316699) ≠ 0 := by decide
theorem hpExp316699 : ¬ 316699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 316699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp316703 : Nat.Prime 316703 := by norm_num
theorem hc1316703 : (K28Cubic.c1 : ZMod 316703) ≠ 0 := by decide
theorem hpExp316703 : ¬ 316703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 316703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp316717 : Nat.Prime 316717 := by norm_num
theorem hc1316717 : (K28Cubic.c1 : ZMod 316717) ≠ 0 := by decide
theorem hpExp316717 : ¬ 316717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 316717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp316753 : Nat.Prime 316753 := by norm_num
theorem hc1316753 : (K28Cubic.c1 : ZMod 316753) ≠ 0 := by decide
theorem hpExp316753 : ¬ 316753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 316753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp316769 : Nat.Prime 316769 := by norm_num
theorem hc1316769 : (K28Cubic.c1 : ZMod 316769) ≠ 0 := by decide
theorem hpExp316769 : ¬ 316769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 316769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp316783 : Nat.Prime 316783 := by norm_num
theorem hc1316783 : (K28Cubic.c1 : ZMod 316783) ≠ 0 := by decide
theorem hpExp316783 : ¬ 316783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 316783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp316793 : Nat.Prime 316793 := by norm_num
theorem hc1316793 : (K28Cubic.c1 : ZMod 316793) ≠ 0 := by decide
theorem hpExp316793 : ¬ 316793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 316793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp316819 : Nat.Prime 316819 := by norm_num
theorem hc1316819 : (K28Cubic.c1 : ZMod 316819) ≠ 0 := by decide
theorem hpExp316819 : ¬ 316819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 316819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp316847 : Nat.Prime 316847 := by norm_num
theorem hc1316847 : (K28Cubic.c1 : ZMod 316847) ≠ 0 := by decide
theorem hpExp316847 : ¬ 316847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 316847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp316853 : Nat.Prime 316853 := by norm_num
theorem hc1316853 : (K28Cubic.c1 : ZMod 316853) ≠ 0 := by decide
theorem hpExp316853 : ¬ 316853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 316853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp316861 : Nat.Prime 316861 := by norm_num
theorem hc1316861 : (K28Cubic.c1 : ZMod 316861) ≠ 0 := by decide
theorem hpExp316861 : ¬ 316861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 316861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp316879 : Nat.Prime 316879 := by norm_num
theorem hc1316879 : (K28Cubic.c1 : ZMod 316879) ≠ 0 := by decide
theorem hpExp316879 : ¬ 316879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 316879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp316937 : Nat.Prime 316937 := by norm_num
theorem hc1316937 : (K28Cubic.c1 : ZMod 316937) ≠ 0 := by decide
theorem hpExp316937 : ¬ 316937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 316937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp316951 : Nat.Prime 316951 := by norm_num
theorem hc1316951 : (K28Cubic.c1 : ZMod 316951) ≠ 0 := by decide
theorem hpExp316951 : ¬ 316951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 316951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp316961 : Nat.Prime 316961 := by norm_num
theorem hc1316961 : (K28Cubic.c1 : ZMod 316961) ≠ 0 := by decide
theorem hpExp316961 : ¬ 316961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 316961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp317003 : Nat.Prime 317003 := by norm_num
theorem hc1317003 : (K28Cubic.c1 : ZMod 317003) ≠ 0 := by decide
theorem hpExp317003 : ¬ 317003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 317003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp317011 : Nat.Prime 317011 := by norm_num
theorem hc1317011 : (K28Cubic.c1 : ZMod 317011) ≠ 0 := by decide
theorem hpExp317011 : ¬ 317011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 317011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp317029 : Nat.Prime 317029 := by norm_num
theorem hc1317029 : (K28Cubic.c1 : ZMod 317029) ≠ 0 := by decide
theorem hpExp317029 : ¬ 317029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 317029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp317047 : Nat.Prime 317047 := by norm_num
theorem hc1317047 : (K28Cubic.c1 : ZMod 317047) ≠ 0 := by decide
theorem hpExp317047 : ¬ 317047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 317047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp317063 : Nat.Prime 317063 := by norm_num
theorem hc1317063 : (K28Cubic.c1 : ZMod 317063) ≠ 0 := by decide
theorem hpExp317063 : ¬ 317063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 317063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp317087 : Nat.Prime 317087 := by norm_num
theorem hc1317087 : (K28Cubic.c1 : ZMod 317087) ≠ 0 := by decide
theorem hpExp317087 : ¬ 317087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 317087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp317089 : Nat.Prime 317089 := by norm_num
theorem hc1317089 : (K28Cubic.c1 : ZMod 317089) ≠ 0 := by decide
theorem hpExp317089 : ¬ 317089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 317089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp317159 : Nat.Prime 317159 := by norm_num
theorem hc1317159 : (K28Cubic.c1 : ZMod 317159) ≠ 0 := by decide
theorem hpExp317159 : ¬ 317159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 317159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp317171 : Nat.Prime 317171 := by norm_num
theorem hc1317171 : (K28Cubic.c1 : ZMod 317171) ≠ 0 := by decide
theorem hpExp317171 : ¬ 317171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 317171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp317197 : Nat.Prime 317197 := by norm_num
theorem hc1317197 : (K28Cubic.c1 : ZMod 317197) ≠ 0 := by decide
theorem hpExp317197 : ¬ 317197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 317197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp317227 : Nat.Prime 317227 := by norm_num
theorem hc1317227 : (K28Cubic.c1 : ZMod 317227) ≠ 0 := by decide
theorem hpExp317227 : ¬ 317227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 317227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp317257 : Nat.Prime 317257 := by norm_num
theorem hc1317257 : (K28Cubic.c1 : ZMod 317257) ≠ 0 := by decide
theorem hpExp317257 : ¬ 317257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 317257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp317267 : Nat.Prime 317267 := by norm_num
theorem hc1317267 : (K28Cubic.c1 : ZMod 317267) ≠ 0 := by decide
theorem hpExp317267 : ¬ 317267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 317267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp317269 : Nat.Prime 317269 := by norm_num
theorem hc1317269 : (K28Cubic.c1 : ZMod 317269) ≠ 0 := by decide
theorem hpExp317269 : ¬ 317269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 317269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp317279 : Nat.Prime 317279 := by norm_num
theorem hc1317279 : (K28Cubic.c1 : ZMod 317279) ≠ 0 := by decide
theorem hpExp317279 : ¬ 317279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 317279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block27136

/-- Raw-root certificates 27136 through 27391; original columns are stored explicitly. -/
def cert27136 : Fin 256 → RootCert := ![
  { original := ⟨27153, by norm_num⟩, p := 314399, hp := Block27136.hp314399, r := 202759, t := 90380, hrt := by decide, hc1 := Block27136.hc1314399, hpExp := Block27136.hpExp314399, ht := by decide },
  { original := ⟨27154, by norm_num⟩, p := 314407, hp := Block27136.hp314407, r := 41424, t := 19386, hrt := by decide, hc1 := Block27136.hc1314407, hpExp := Block27136.hpExp314407, ht := by decide },
  { original := ⟨27155, by norm_num⟩, p := 314407, hp := Block27136.hp314407, r := 127092, t := 219915, hrt := by decide, hc1 := Block27136.hc1314407, hpExp := Block27136.hpExp314407, ht := by decide },
  { original := ⟨27156, by norm_num⟩, p := 314407, hp := Block27136.hp314407, r := 204339, t := 75106, hrt := by decide, hc1 := Block27136.hc1314407, hpExp := Block27136.hpExp314407, ht := by decide },
  { original := ⟨27157, by norm_num⟩, p := 314423, hp := Block27136.hp314423, r := 98496, t := 71586, hrt := by decide, hc1 := Block27136.hc1314423, hpExp := Block27136.hpExp314423, ht := by decide },
  { original := ⟨27158, by norm_num⟩, p := 314423, hp := Block27136.hp314423, r := 154505, t := 79507, hrt := by decide, hc1 := Block27136.hc1314423, hpExp := Block27136.hpExp314423, ht := by decide },
  { original := ⟨27159, by norm_num⟩, p := 314423, hp := Block27136.hp314423, r := 262023, t := 163330, hrt := by decide, hc1 := Block27136.hc1314423, hpExp := Block27136.hpExp314423, ht := by decide },
  { original := ⟨27160, by norm_num⟩, p := 314491, hp := Block27136.hp314491, r := 63535, t := 122538, hrt := by decide, hc1 := Block27136.hc1314491, hpExp := Block27136.hpExp314491, ht := by decide },
  { original := ⟨27161, by norm_num⟩, p := 314497, hp := Block27136.hp314497, r := 223841, t := 305190, hrt := by decide, hc1 := Block27136.hc1314497, hpExp := Block27136.hpExp314497, ht := by decide },
  { original := ⟨27162, by norm_num⟩, p := 314513, hp := Block27136.hp314513, r := 207395, t := 130632, hrt := by decide, hc1 := Block27136.hc1314513, hpExp := Block27136.hpExp314513, ht := by decide },
  { original := ⟨27163, by norm_num⟩, p := 314513, hp := Block27136.hp314513, r := 218627, t := 92026, hrt := by decide, hc1 := Block27136.hc1314513, hpExp := Block27136.hpExp314513, ht := by decide },
  { original := ⟨27164, by norm_num⟩, p := 314513, hp := Block27136.hp314513, r := 236290, t := 91855, hrt := by decide, hc1 := Block27136.hc1314513, hpExp := Block27136.hpExp314513, ht := by decide },
  { original := ⟨27165, by norm_num⟩, p := 314527, hp := Block27136.hp314527, r := 16629, t := 178559, hrt := by decide, hc1 := Block27136.hc1314527, hpExp := Block27136.hpExp314527, ht := by decide },
  { original := ⟨27166, by norm_num⟩, p := 314527, hp := Block27136.hp314527, r := 188165, t := 256775, hrt := by decide, hc1 := Block27136.hc1314527, hpExp := Block27136.hpExp314527, ht := by decide },
  { original := ⟨27167, by norm_num⟩, p := 314527, hp := Block27136.hp314527, r := 210890, t := 193720, hrt := by decide, hc1 := Block27136.hc1314527, hpExp := Block27136.hpExp314527, ht := by decide },
  { original := ⟨27168, by norm_num⟩, p := 314543, hp := Block27136.hp314543, r := 180040, t := 199327, hrt := by decide, hc1 := Block27136.hc1314543, hpExp := Block27136.hpExp314543, ht := by decide },
  { original := ⟨27169, by norm_num⟩, p := 314549, hp := Block27136.hp314549, r := 160187, t := 233290, hrt := by decide, hc1 := Block27136.hc1314549, hpExp := Block27136.hpExp314549, ht := by decide },
  { original := ⟨27170, by norm_num⟩, p := 314591, hp := Block27136.hp314591, r := 216046, t := 154319, hrt := by decide, hc1 := Block27136.hc1314591, hpExp := Block27136.hpExp314591, ht := by decide },
  { original := ⟨27171, by norm_num⟩, p := 314597, hp := Block27136.hp314597, r := 11453, t := 254910, hrt := by decide, hc1 := Block27136.hc1314597, hpExp := Block27136.hpExp314597, ht := by decide },
  { original := ⟨27172, by norm_num⟩, p := 314597, hp := Block27136.hp314597, r := 155961, t := 272747, hrt := by decide, hc1 := Block27136.hc1314597, hpExp := Block27136.hpExp314597, ht := by decide },
  { original := ⟨27173, by norm_num⟩, p := 314597, hp := Block27136.hp314597, r := 232081, t := 101537, hrt := by decide, hc1 := Block27136.hc1314597, hpExp := Block27136.hpExp314597, ht := by decide },
  { original := ⟨27174, by norm_num⟩, p := 314599, hp := Block27136.hp314599, r := 310156, t := 11487, hrt := by decide, hc1 := Block27136.hc1314599, hpExp := Block27136.hpExp314599, ht := by decide },
  { original := ⟨27175, by norm_num⟩, p := 314603, hp := Block27136.hp314603, r := 115679, t := 21652, hrt := by decide, hc1 := Block27136.hc1314603, hpExp := Block27136.hpExp314603, ht := by decide },
  { original := ⟨27176, by norm_num⟩, p := 314623, hp := Block27136.hp314623, r := 51193, t := 233637, hrt := by decide, hc1 := Block27136.hc1314623, hpExp := Block27136.hpExp314623, ht := by decide },
  { original := ⟨27177, by norm_num⟩, p := 314623, hp := Block27136.hp314623, r := 283732, t := 279114, hrt := by decide, hc1 := Block27136.hc1314623, hpExp := Block27136.hpExp314623, ht := by decide },
  { original := ⟨27178, by norm_num⟩, p := 314623, hp := Block27136.hp314623, r := 287030, t := 116495, hrt := by decide, hc1 := Block27136.hc1314623, hpExp := Block27136.hpExp314623, ht := by decide },
  { original := ⟨27179, by norm_num⟩, p := 314627, hp := Block27136.hp314627, r := 20261, t := 150461, hrt := by decide, hc1 := Block27136.hc1314627, hpExp := Block27136.hpExp314627, ht := by decide },
  { original := ⟨27180, by norm_num⟩, p := 314641, hp := Block27136.hp314641, r := 2318, t := 227320, hrt := by decide, hc1 := Block27136.hc1314641, hpExp := Block27136.hpExp314641, ht := by decide },
  { original := ⟨27181, by norm_num⟩, p := 314651, hp := Block27136.hp314651, r := 152940, t := 238003, hrt := by decide, hc1 := Block27136.hc1314651, hpExp := Block27136.hpExp314651, ht := by decide },
  { original := ⟨27182, by norm_num⟩, p := 314711, hp := Block27136.hp314711, r := 214571, t := 270308, hrt := by decide, hc1 := Block27136.hc1314711, hpExp := Block27136.hpExp314711, ht := by decide },
  { original := ⟨27183, by norm_num⟩, p := 314719, hp := Block27136.hp314719, r := 109210, t := 181953, hrt := by decide, hc1 := Block27136.hc1314719, hpExp := Block27136.hpExp314719, ht := by decide },
  { original := ⟨27184, by norm_num⟩, p := 314747, hp := Block27136.hp314747, r := 34535, t := 277456, hrt := by decide, hc1 := Block27136.hc1314747, hpExp := Block27136.hpExp314747, ht := by decide },
  { original := ⟨27185, by norm_num⟩, p := 314771, hp := Block27136.hp314771, r := 15106, t := 62840, hrt := by decide, hc1 := Block27136.hc1314771, hpExp := Block27136.hpExp314771, ht := by decide },
  { original := ⟨27186, by norm_num⟩, p := 314771, hp := Block27136.hp314771, r := 104160, t := 136451, hrt := by decide, hc1 := Block27136.hc1314771, hpExp := Block27136.hpExp314771, ht := by decide },
  { original := ⟨27187, by norm_num⟩, p := 314771, hp := Block27136.hp314771, r := 166027, t := 115480, hrt := by decide, hc1 := Block27136.hc1314771, hpExp := Block27136.hpExp314771, ht := by decide },
  { original := ⟨27188, by norm_num⟩, p := 314807, hp := Block27136.hp314807, r := 88633, t := 164241, hrt := by decide, hc1 := Block27136.hc1314807, hpExp := Block27136.hpExp314807, ht := by decide },
  { original := ⟨27189, by norm_num⟩, p := 314807, hp := Block27136.hp314807, r := 142145, t := 67353, hrt := by decide, hc1 := Block27136.hc1314807, hpExp := Block27136.hpExp314807, ht := by decide },
  { original := ⟨27190, by norm_num⟩, p := 314807, hp := Block27136.hp314807, r := 226624, t := 83213, hrt := by decide, hc1 := Block27136.hc1314807, hpExp := Block27136.hpExp314807, ht := by decide },
  { original := ⟨27191, by norm_num⟩, p := 314813, hp := Block27136.hp314813, r := 152081, t := 231024, hrt := by decide, hc1 := Block27136.hc1314813, hpExp := Block27136.hpExp314813, ht := by decide },
  { original := ⟨27192, by norm_num⟩, p := 314813, hp := Block27136.hp314813, r := 221808, t := 216529, hrt := by decide, hc1 := Block27136.hc1314813, hpExp := Block27136.hpExp314813, ht := by decide },
  { original := ⟨27193, by norm_num⟩, p := 314813, hp := Block27136.hp314813, r := 238044, t := 182073, hrt := by decide, hc1 := Block27136.hc1314813, hpExp := Block27136.hpExp314813, ht := by decide },
  { original := ⟨27194, by norm_num⟩, p := 314827, hp := Block27136.hp314827, r := 216526, t := 167309, hrt := by decide, hc1 := Block27136.hc1314827, hpExp := Block27136.hpExp314827, ht := by decide },
  { original := ⟨27195, by norm_num⟩, p := 314879, hp := Block27136.hp314879, r := 7874, t := 20794, hrt := by decide, hc1 := Block27136.hc1314879, hpExp := Block27136.hpExp314879, ht := by decide },
  { original := ⟨27196, by norm_num⟩, p := 314879, hp := Block27136.hp314879, r := 28563, t := 278211, hrt := by decide, hc1 := Block27136.hc1314879, hpExp := Block27136.hpExp314879, ht := by decide },
  { original := ⟨27197, by norm_num⟩, p := 314879, hp := Block27136.hp314879, r := 185086, t := 15874, hrt := by decide, hc1 := Block27136.hc1314879, hpExp := Block27136.hpExp314879, ht := by decide },
  { original := ⟨27198, by norm_num⟩, p := 314903, hp := Block27136.hp314903, r := 82296, t := 268302, hrt := by decide, hc1 := Block27136.hc1314903, hpExp := Block27136.hpExp314903, ht := by decide },
  { original := ⟨27199, by norm_num⟩, p := 314903, hp := Block27136.hp314903, r := 196442, t := 138657, hrt := by decide, hc1 := Block27136.hc1314903, hpExp := Block27136.hpExp314903, ht := by decide },
  { original := ⟨27200, by norm_num⟩, p := 314903, hp := Block27136.hp314903, r := 242502, t := 222847, hrt := by decide, hc1 := Block27136.hc1314903, hpExp := Block27136.hpExp314903, ht := by decide },
  { original := ⟨27201, by norm_num⟩, p := 314927, hp := Block27136.hp314927, r := 124420, t := 243430, hrt := by decide, hc1 := Block27136.hc1314927, hpExp := Block27136.hpExp314927, ht := by decide },
  { original := ⟨27202, by norm_num⟩, p := 314933, hp := Block27136.hp314933, r := 20289, t := 172261, hrt := by decide, hc1 := Block27136.hc1314933, hpExp := Block27136.hpExp314933, ht := by decide },
  { original := ⟨27203, by norm_num⟩, p := 314953, hp := Block27136.hp314953, r := 266991, t := 38499, hrt := by decide, hc1 := Block27136.hc1314953, hpExp := Block27136.hpExp314953, ht := by decide },
  { original := ⟨27204, by norm_num⟩, p := 314957, hp := Block27136.hp314957, r := 52541, t := 178828, hrt := by decide, hc1 := Block27136.hc1314957, hpExp := Block27136.hpExp314957, ht := by decide },
  { original := ⟨27205, by norm_num⟩, p := 314983, hp := Block27136.hp314983, r := 110580, t := 136251, hrt := by decide, hc1 := Block27136.hc1314983, hpExp := Block27136.hpExp314983, ht := by decide },
  { original := ⟨27206, by norm_num⟩, p := 314989, hp := Block27136.hp314989, r := 126000, t := 65131, hrt := by decide, hc1 := Block27136.hc1314989, hpExp := Block27136.hpExp314989, ht := by decide },
  { original := ⟨27207, by norm_num⟩, p := 315011, hp := Block27136.hp315011, r := 77025, t := 227814, hrt := by decide, hc1 := Block27136.hc1315011, hpExp := Block27136.hpExp315011, ht := by decide },
  { original := ⟨27208, by norm_num⟩, p := 315013, hp := Block27136.hp315013, r := 211297, t := 249991, hrt := by decide, hc1 := Block27136.hc1315013, hpExp := Block27136.hpExp315013, ht := by decide },
  { original := ⟨27209, by norm_num⟩, p := 315047, hp := Block27136.hp315047, r := 71231, t := 170928, hrt := by decide, hc1 := Block27136.hc1315047, hpExp := Block27136.hpExp315047, ht := by decide },
  { original := ⟨27210, by norm_num⟩, p := 315059, hp := Block27136.hp315059, r := 104874, t := 249912, hrt := by decide, hc1 := Block27136.hc1315059, hpExp := Block27136.hpExp315059, ht := by decide },
  { original := ⟨27211, by norm_num⟩, p := 315083, hp := Block27136.hp315083, r := 128822, t := 188905, hrt := by decide, hc1 := Block27136.hc1315083, hpExp := Block27136.hpExp315083, ht := by decide },
  { original := ⟨27212, by norm_num⟩, p := 315097, hp := Block27136.hp315097, r := 97351, t := 68277, hrt := by decide, hc1 := Block27136.hc1315097, hpExp := Block27136.hpExp315097, ht := by decide },
  { original := ⟨27213, by norm_num⟩, p := 315103, hp := Block27136.hp315103, r := 212659, t := 260440, hrt := by decide, hc1 := Block27136.hc1315103, hpExp := Block27136.hpExp315103, ht := by decide },
  { original := ⟨27214, by norm_num⟩, p := 315103, hp := Block27136.hp315103, r := 270586, t := 9568, hrt := by decide, hc1 := Block27136.hc1315103, hpExp := Block27136.hpExp315103, ht := by decide },
  { original := ⟨27215, by norm_num⟩, p := 315103, hp := Block27136.hp315103, r := 273947, t := 45095, hrt := by decide, hc1 := Block27136.hc1315103, hpExp := Block27136.hpExp315103, ht := by decide },
  { original := ⟨27216, by norm_num⟩, p := 315109, hp := Block27136.hp315109, r := 55863, t := 306758, hrt := by decide, hc1 := Block27136.hc1315109, hpExp := Block27136.hpExp315109, ht := by decide },
  { original := ⟨27217, by norm_num⟩, p := 315127, hp := Block27136.hp315127, r := 66362, t := 310928, hrt := by decide, hc1 := Block27136.hc1315127, hpExp := Block27136.hpExp315127, ht := by decide },
  { original := ⟨27218, by norm_num⟩, p := 315127, hp := Block27136.hp315127, r := 147967, t := 152354, hrt := by decide, hc1 := Block27136.hc1315127, hpExp := Block27136.hpExp315127, ht := by decide },
  { original := ⟨27219, by norm_num⟩, p := 315127, hp := Block27136.hp315127, r := 218301, t := 166972, hrt := by decide, hc1 := Block27136.hc1315127, hpExp := Block27136.hpExp315127, ht := by decide },
  { original := ⟨27220, by norm_num⟩, p := 315181, hp := Block27136.hp315181, r := 109723, t := 20351, hrt := by decide, hc1 := Block27136.hc1315181, hpExp := Block27136.hpExp315181, ht := by decide },
  { original := ⟨27221, by norm_num⟩, p := 315193, hp := Block27136.hp315193, r := 37850, t := 254196, hrt := by decide, hc1 := Block27136.hc1315193, hpExp := Block27136.hpExp315193, ht := by decide },
  { original := ⟨27222, by norm_num⟩, p := 315199, hp := Block27136.hp315199, r := 25700, t := 249507, hrt := by decide, hc1 := Block27136.hc1315199, hpExp := Block27136.hpExp315199, ht := by decide },
  { original := ⟨27223, by norm_num⟩, p := 315199, hp := Block27136.hp315199, r := 181773, t := 56463, hrt := by decide, hc1 := Block27136.hc1315199, hpExp := Block27136.hpExp315199, ht := by decide },
  { original := ⟨27224, by norm_num⟩, p := 315199, hp := Block27136.hp315199, r := 274780, t := 9229, hrt := by decide, hc1 := Block27136.hc1315199, hpExp := Block27136.hpExp315199, ht := by decide },
  { original := ⟨27225, by norm_num⟩, p := 315223, hp := Block27136.hp315223, r := 119262, t := 162404, hrt := by decide, hc1 := Block27136.hc1315223, hpExp := Block27136.hpExp315223, ht := by decide },
  { original := ⟨27226, by norm_num⟩, p := 315223, hp := Block27136.hp315223, r := 135373, t := 145080, hrt := by decide, hc1 := Block27136.hc1315223, hpExp := Block27136.hpExp315223, ht := by decide },
  { original := ⟨27227, by norm_num⟩, p := 315223, hp := Block27136.hp315223, r := 252817, t := 7739, hrt := by decide, hc1 := Block27136.hc1315223, hpExp := Block27136.hpExp315223, ht := by decide },
  { original := ⟨27228, by norm_num⟩, p := 315247, hp := Block27136.hp315247, r := 145622, t := 36217, hrt := by decide, hc1 := Block27136.hc1315247, hpExp := Block27136.hpExp315247, ht := by decide },
  { original := ⟨27229, by norm_num⟩, p := 315247, hp := Block27136.hp315247, r := 147299, t := 93847, hrt := by decide, hc1 := Block27136.hc1315247, hpExp := Block27136.hpExp315247, ht := by decide },
  { original := ⟨27230, by norm_num⟩, p := 315247, hp := Block27136.hp315247, r := 190294, t := 185183, hrt := by decide, hc1 := Block27136.hc1315247, hpExp := Block27136.hpExp315247, ht := by decide },
  { original := ⟨27231, by norm_num⟩, p := 315251, hp := Block27136.hp315251, r := 120014, t := 255253, hrt := by decide, hc1 := Block27136.hc1315251, hpExp := Block27136.hpExp315251, ht := by decide },
  { original := ⟨27232, by norm_num⟩, p := 315257, hp := Block27136.hp315257, r := 124951, t := 98059, hrt := by decide, hc1 := Block27136.hc1315257, hpExp := Block27136.hpExp315257, ht := by decide },
  { original := ⟨27233, by norm_num⟩, p := 315269, hp := Block27136.hp315269, r := 31230, t := 140982, hrt := by decide, hc1 := Block27136.hc1315269, hpExp := Block27136.hpExp315269, ht := by decide },
  { original := ⟨27234, by norm_num⟩, p := 315269, hp := Block27136.hp315269, r := 137203, t := 23732, hrt := by decide, hc1 := Block27136.hc1315269, hpExp := Block27136.hpExp315269, ht := by decide },
  { original := ⟨27235, by norm_num⟩, p := 315269, hp := Block27136.hp315269, r := 269391, t := 150555, hrt := by decide, hc1 := Block27136.hc1315269, hpExp := Block27136.hpExp315269, ht := by decide },
  { original := ⟨27236, by norm_num⟩, p := 315281, hp := Block27136.hp315281, r := 283298, t := 190016, hrt := by decide, hc1 := Block27136.hc1315281, hpExp := Block27136.hpExp315281, ht := by decide },
  { original := ⟨27237, by norm_num⟩, p := 315313, hp := Block27136.hp315313, r := 92896, t := 66005, hrt := by decide, hc1 := Block27136.hc1315313, hpExp := Block27136.hpExp315313, ht := by decide },
  { original := ⟨27238, by norm_num⟩, p := 315313, hp := Block27136.hp315313, r := 120110, t := 59761, hrt := by decide, hc1 := Block27136.hc1315313, hpExp := Block27136.hpExp315313, ht := by decide },
  { original := ⟨27239, by norm_num⟩, p := 315313, hp := Block27136.hp315313, r := 275163, t := 189547, hrt := by decide, hc1 := Block27136.hc1315313, hpExp := Block27136.hpExp315313, ht := by decide },
  { original := ⟨27240, by norm_num⟩, p := 315361, hp := Block27136.hp315361, r := 126360, t := 245062, hrt := by decide, hc1 := Block27136.hc1315361, hpExp := Block27136.hpExp315361, ht := by decide },
  { original := ⟨27241, by norm_num⟩, p := 315373, hp := Block27136.hp315373, r := 290271, t := 265153, hrt := by decide, hc1 := Block27136.hc1315373, hpExp := Block27136.hpExp315373, ht := by decide },
  { original := ⟨27242, by norm_num⟩, p := 315377, hp := Block27136.hp315377, r := 269459, t := 303409, hrt := by decide, hc1 := Block27136.hc1315377, hpExp := Block27136.hpExp315377, ht := by decide },
  { original := ⟨27243, by norm_num⟩, p := 315389, hp := Block27136.hp315389, r := 38541, t := 151806, hrt := by decide, hc1 := Block27136.hc1315389, hpExp := Block27136.hpExp315389, ht := by decide },
  { original := ⟨27244, by norm_num⟩, p := 315389, hp := Block27136.hp315389, r := 66303, t := 145317, hrt := by decide, hc1 := Block27136.hc1315389, hpExp := Block27136.hpExp315389, ht := by decide },
  { original := ⟨27245, by norm_num⟩, p := 315389, hp := Block27136.hp315389, r := 314892, t := 18266, hrt := by decide, hc1 := Block27136.hc1315389, hpExp := Block27136.hpExp315389, ht := by decide },
  { original := ⟨27246, by norm_num⟩, p := 315407, hp := Block27136.hp315407, r := 146317, t := 279744, hrt := by decide, hc1 := Block27136.hc1315407, hpExp := Block27136.hpExp315407, ht := by decide },
  { original := ⟨27247, by norm_num⟩, p := 315421, hp := Block27136.hp315421, r := 124579, t := 171944, hrt := by decide, hc1 := Block27136.hc1315421, hpExp := Block27136.hpExp315421, ht := by decide },
  { original := ⟨27248, by norm_num⟩, p := 315421, hp := Block27136.hp315421, r := 136137, t := 199394, hrt := by decide, hc1 := Block27136.hc1315421, hpExp := Block27136.hpExp315421, ht := by decide },
  { original := ⟨27249, by norm_num⟩, p := 315421, hp := Block27136.hp315421, r := 230621, t := 259504, hrt := by decide, hc1 := Block27136.hc1315421, hpExp := Block27136.hpExp315421, ht := by decide },
  { original := ⟨27250, by norm_num⟩, p := 315461, hp := Block27136.hp315461, r := 131652, t := 197558, hrt := by decide, hc1 := Block27136.hc1315461, hpExp := Block27136.hpExp315461, ht := by decide },
  { original := ⟨27251, by norm_num⟩, p := 315467, hp := Block27136.hp315467, r := 15212, t := 229895, hrt := by decide, hc1 := Block27136.hc1315467, hpExp := Block27136.hpExp315467, ht := by decide },
  { original := ⟨27252, by norm_num⟩, p := 315467, hp := Block27136.hp315467, r := 163319, t := 182721, hrt := by decide, hc1 := Block27136.hc1315467, hpExp := Block27136.hpExp315467, ht := by decide },
  { original := ⟨27253, by norm_num⟩, p := 315467, hp := Block27136.hp315467, r := 266469, t := 218318, hrt := by decide, hc1 := Block27136.hc1315467, hpExp := Block27136.hpExp315467, ht := by decide },
  { original := ⟨27254, by norm_num⟩, p := 315481, hp := Block27136.hp315481, r := 266803, t := 143306, hrt := by decide, hc1 := Block27136.hc1315481, hpExp := Block27136.hpExp315481, ht := by decide },
  { original := ⟨27255, by norm_num⟩, p := 315493, hp := Block27136.hp315493, r := 180459, t := 127910, hrt := by decide, hc1 := Block27136.hc1315493, hpExp := Block27136.hpExp315493, ht := by decide },
  { original := ⟨27256, by norm_num⟩, p := 315517, hp := Block27136.hp315517, r := 289392, t := 104845, hrt := by decide, hc1 := Block27136.hc1315517, hpExp := Block27136.hpExp315517, ht := by decide },
  { original := ⟨27257, by norm_num⟩, p := 315521, hp := Block27136.hp315521, r := 135107, t := 101651, hrt := by decide, hc1 := Block27136.hc1315521, hpExp := Block27136.hpExp315521, ht := by decide },
  { original := ⟨27258, by norm_num⟩, p := 315527, hp := Block27136.hp315527, r := 74331, t := 107993, hrt := by decide, hc1 := Block27136.hc1315527, hpExp := Block27136.hpExp315527, ht := by decide },
  { original := ⟨27259, by norm_num⟩, p := 315529, hp := Block27136.hp315529, r := 178487, t := 88579, hrt := by decide, hc1 := Block27136.hc1315529, hpExp := Block27136.hpExp315529, ht := by decide },
  { original := ⟨27260, by norm_num⟩, p := 315551, hp := Block27136.hp315551, r := 177597, t := 226736, hrt := by decide, hc1 := Block27136.hc1315551, hpExp := Block27136.hpExp315551, ht := by decide },
  { original := ⟨27261, by norm_num⟩, p := 315569, hp := Block27136.hp315569, r := 97116, t := 178628, hrt := by decide, hc1 := Block27136.hc1315569, hpExp := Block27136.hpExp315569, ht := by decide },
  { original := ⟨27262, by norm_num⟩, p := 315569, hp := Block27136.hp315569, r := 101426, t := 273099, hrt := by decide, hc1 := Block27136.hc1315569, hpExp := Block27136.hpExp315569, ht := by decide },
  { original := ⟨27263, by norm_num⟩, p := 315569, hp := Block27136.hp315569, r := 197627, t := 179411, hrt := by decide, hc1 := Block27136.hc1315569, hpExp := Block27136.hpExp315569, ht := by decide },
  { original := ⟨27264, by norm_num⟩, p := 315593, hp := Block27136.hp315593, r := 107950, t := 81839, hrt := by decide, hc1 := Block27136.hc1315593, hpExp := Block27136.hpExp315593, ht := by decide },
  { original := ⟨27265, by norm_num⟩, p := 315617, hp := Block27136.hp315617, r := 123625, t := 13219, hrt := by decide, hc1 := Block27136.hc1315617, hpExp := Block27136.hpExp315617, ht := by decide },
  { original := ⟨27266, by norm_num⟩, p := 315631, hp := Block27136.hp315631, r := 84920, t := 84071, hrt := by decide, hc1 := Block27136.hc1315631, hpExp := Block27136.hpExp315631, ht := by decide },
  { original := ⟨27267, by norm_num⟩, p := 315631, hp := Block27136.hp315631, r := 102892, t := 110780, hrt := by decide, hc1 := Block27136.hc1315631, hpExp := Block27136.hpExp315631, ht := by decide },
  { original := ⟨27268, by norm_num⟩, p := 315631, hp := Block27136.hp315631, r := 127536, t := 120780, hrt := by decide, hc1 := Block27136.hc1315631, hpExp := Block27136.hpExp315631, ht := by decide },
  { original := ⟨27269, by norm_num⟩, p := 315677, hp := Block27136.hp315677, r := 145689, t := 26686, hrt := by decide, hc1 := Block27136.hc1315677, hpExp := Block27136.hpExp315677, ht := by decide },
  { original := ⟨27270, by norm_num⟩, p := 315677, hp := Block27136.hp315677, r := 157294, t := 143386, hrt := by decide, hc1 := Block27136.hc1315677, hpExp := Block27136.hpExp315677, ht := by decide },
  { original := ⟨27271, by norm_num⟩, p := 315677, hp := Block27136.hp315677, r := 158502, t := 145605, hrt := by decide, hc1 := Block27136.hc1315677, hpExp := Block27136.hpExp315677, ht := by decide },
  { original := ⟨27272, by norm_num⟩, p := 315697, hp := Block27136.hp315697, r := 237038, t := 193270, hrt := by decide, hc1 := Block27136.hc1315697, hpExp := Block27136.hpExp315697, ht := by decide },
  { original := ⟨27273, by norm_num⟩, p := 315701, hp := Block27136.hp315701, r := 151615, t := 126781, hrt := by decide, hc1 := Block27136.hc1315701, hpExp := Block27136.hpExp315701, ht := by decide },
  { original := ⟨27274, by norm_num⟩, p := 315743, hp := Block27136.hp315743, r := 267487, t := 101050, hrt := by decide, hc1 := Block27136.hc1315743, hpExp := Block27136.hpExp315743, ht := by decide },
  { original := ⟨27275, by norm_num⟩, p := 315751, hp := Block27136.hp315751, r := 266559, t := 157752, hrt := by decide, hc1 := Block27136.hc1315751, hpExp := Block27136.hpExp315751, ht := by decide },
  { original := ⟨27276, by norm_num⟩, p := 315779, hp := Block27136.hp315779, r := 37610, t := 37585, hrt := by decide, hc1 := Block27136.hc1315779, hpExp := Block27136.hpExp315779, ht := by decide },
  { original := ⟨27277, by norm_num⟩, p := 315803, hp := Block27136.hp315803, r := 50946, t := 214446, hrt := by decide, hc1 := Block27136.hc1315803, hpExp := Block27136.hpExp315803, ht := by decide },
  { original := ⟨27278, by norm_num⟩, p := 315811, hp := Block27136.hp315811, r := 41946, t := 169462, hrt := by decide, hc1 := Block27136.hc1315811, hpExp := Block27136.hpExp315811, ht := by decide },
  { original := ⟨27279, by norm_num⟩, p := 315811, hp := Block27136.hp315811, r := 199110, t := 141689, hrt := by decide, hc1 := Block27136.hc1315811, hpExp := Block27136.hpExp315811, ht := by decide },
  { original := ⟨27280, by norm_num⟩, p := 315811, hp := Block27136.hp315811, r := 295421, t := 4660, hrt := by decide, hc1 := Block27136.hc1315811, hpExp := Block27136.hpExp315811, ht := by decide },
  { original := ⟨27281, by norm_num⟩, p := 315881, hp := Block27136.hp315881, r := 56566, t := 143439, hrt := by decide, hc1 := Block27136.hc1315881, hpExp := Block27136.hpExp315881, ht := by decide },
  { original := ⟨27282, by norm_num⟩, p := 315883, hp := Block27136.hp315883, r := 54449, t := 122222, hrt := by decide, hc1 := Block27136.hc1315883, hpExp := Block27136.hpExp315883, ht := by decide },
  { original := ⟨27283, by norm_num⟩, p := 315883, hp := Block27136.hp315883, r := 69708, t := 39178, hrt := by decide, hc1 := Block27136.hc1315883, hpExp := Block27136.hpExp315883, ht := by decide },
  { original := ⟨27284, by norm_num⟩, p := 315883, hp := Block27136.hp315883, r := 201590, t := 154483, hrt := by decide, hc1 := Block27136.hc1315883, hpExp := Block27136.hpExp315883, ht := by decide },
  { original := ⟨27285, by norm_num⟩, p := 315893, hp := Block27136.hp315893, r := 139647, t := 36280, hrt := by decide, hc1 := Block27136.hc1315893, hpExp := Block27136.hpExp315893, ht := by decide },
  { original := ⟨27286, by norm_num⟩, p := 315899, hp := Block27136.hp315899, r := 7580, t := 192578, hrt := by decide, hc1 := Block27136.hc1315899, hpExp := Block27136.hpExp315899, ht := by decide },
  { original := ⟨27287, by norm_num⟩, p := 315907, hp := Block27136.hp315907, r := 17861, t := 283381, hrt := by decide, hc1 := Block27136.hc1315907, hpExp := Block27136.hpExp315907, ht := by decide },
  { original := ⟨27288, by norm_num⟩, p := 315949, hp := Block27136.hp315949, r := 250446, t := 97559, hrt := by decide, hc1 := Block27136.hc1315949, hpExp := Block27136.hpExp315949, ht := by decide },
  { original := ⟨27289, by norm_num⟩, p := 315961, hp := Block27136.hp315961, r := 268599, t := 278787, hrt := by decide, hc1 := Block27136.hc1315961, hpExp := Block27136.hpExp315961, ht := by decide },
  { original := ⟨27290, by norm_num⟩, p := 315967, hp := Block27136.hp315967, r := 20251, t := 242500, hrt := by decide, hc1 := Block27136.hc1315967, hpExp := Block27136.hpExp315967, ht := by decide },
  { original := ⟨27291, by norm_num⟩, p := 315967, hp := Block27136.hp315967, r := 186312, t := 229541, hrt := by decide, hc1 := Block27136.hc1315967, hpExp := Block27136.hpExp315967, ht := by decide },
  { original := ⟨27292, by norm_num⟩, p := 315967, hp := Block27136.hp315967, r := 195809, t := 159893, hrt := by decide, hc1 := Block27136.hc1315967, hpExp := Block27136.hpExp315967, ht := by decide },
  { original := ⟨27293, by norm_num⟩, p := 315977, hp := Block27136.hp315977, r := 247594, t := 167434, hrt := by decide, hc1 := Block27136.hc1315977, hpExp := Block27136.hpExp315977, ht := by decide },
  { original := ⟨27294, by norm_num⟩, p := 316003, hp := Block27136.hp316003, r := 229043, t := 239866, hrt := by decide, hc1 := Block27136.hc1316003, hpExp := Block27136.hpExp316003, ht := by decide },
  { original := ⟨27295, by norm_num⟩, p := 316031, hp := Block27136.hp316031, r := 89319, t := 109496, hrt := by decide, hc1 := Block27136.hc1316031, hpExp := Block27136.hpExp316031, ht := by decide },
  { original := ⟨27296, by norm_num⟩, p := 316031, hp := Block27136.hp316031, r := 166656, t := 51358, hrt := by decide, hc1 := Block27136.hc1316031, hpExp := Block27136.hpExp316031, ht := by decide },
  { original := ⟨27297, by norm_num⟩, p := 316031, hp := Block27136.hp316031, r := 237448, t := 155177, hrt := by decide, hc1 := Block27136.hc1316031, hpExp := Block27136.hpExp316031, ht := by decide },
  { original := ⟨27298, by norm_num⟩, p := 316033, hp := Block27136.hp316033, r := 26701, t := 232635, hrt := by decide, hc1 := Block27136.hc1316033, hpExp := Block27136.hpExp316033, ht := by decide },
  { original := ⟨27299, by norm_num⟩, p := 316037, hp := Block27136.hp316037, r := 310945, t := 91295, hrt := by decide, hc1 := Block27136.hc1316037, hpExp := Block27136.hpExp316037, ht := by decide },
  { original := ⟨27300, by norm_num⟩, p := 316051, hp := Block27136.hp316051, r := 30256, t := 257964, hrt := by decide, hc1 := Block27136.hc1316051, hpExp := Block27136.hpExp316051, ht := by decide },
  { original := ⟨27301, by norm_num⟩, p := 316051, hp := Block27136.hp316051, r := 120563, t := 138184, hrt := by decide, hc1 := Block27136.hc1316051, hpExp := Block27136.hpExp316051, ht := by decide },
  { original := ⟨27302, by norm_num⟩, p := 316051, hp := Block27136.hp316051, r := 249468, t := 235954, hrt := by decide, hc1 := Block27136.hc1316051, hpExp := Block27136.hpExp316051, ht := by decide },
  { original := ⟨27303, by norm_num⟩, p := 316067, hp := Block27136.hp316067, r := 86781, t := 35352, hrt := by decide, hc1 := Block27136.hc1316067, hpExp := Block27136.hpExp316067, ht := by decide },
  { original := ⟨27304, by norm_num⟩, p := 316067, hp := Block27136.hp316067, r := 219118, t := 37199, hrt := by decide, hc1 := Block27136.hc1316067, hpExp := Block27136.hpExp316067, ht := by decide },
  { original := ⟨27305, by norm_num⟩, p := 316067, hp := Block27136.hp316067, r := 277602, t := 243516, hrt := by decide, hc1 := Block27136.hc1316067, hpExp := Block27136.hpExp316067, ht := by decide },
  { original := ⟨27306, by norm_num⟩, p := 316087, hp := Block27136.hp316087, r := 75438, t := 219630, hrt := by decide, hc1 := Block27136.hc1316087, hpExp := Block27136.hpExp316087, ht := by decide },
  { original := ⟨27307, by norm_num⟩, p := 316097, hp := Block27136.hp316097, r := 106219, t := 249390, hrt := by decide, hc1 := Block27136.hc1316097, hpExp := Block27136.hpExp316097, ht := by decide },
  { original := ⟨27308, by norm_num⟩, p := 316109, hp := Block27136.hp316109, r := 300177, t := 112948, hrt := by decide, hc1 := Block27136.hc1316109, hpExp := Block27136.hpExp316109, ht := by decide },
  { original := ⟨27309, by norm_num⟩, p := 316139, hp := Block27136.hp316139, r := 39784, t := 54396, hrt := by decide, hc1 := Block27136.hc1316139, hpExp := Block27136.hpExp316139, ht := by decide },
  { original := ⟨27310, by norm_num⟩, p := 316139, hp := Block27136.hp316139, r := 131992, t := 175939, hrt := by decide, hc1 := Block27136.hc1316139, hpExp := Block27136.hpExp316139, ht := by decide },
  { original := ⟨27311, by norm_num⟩, p := 316139, hp := Block27136.hp316139, r := 164207, t := 85804, hrt := by decide, hc1 := Block27136.hc1316139, hpExp := Block27136.hpExp316139, ht := by decide },
  { original := ⟨27312, by norm_num⟩, p := 316177, hp := Block27136.hp316177, r := 127466, t := 6236, hrt := by decide, hc1 := Block27136.hc1316177, hpExp := Block27136.hpExp316177, ht := by decide },
  { original := ⟨27313, by norm_num⟩, p := 316189, hp := Block27136.hp316189, r := 242758, t := 124370, hrt := by decide, hc1 := Block27136.hc1316189, hpExp := Block27136.hpExp316189, ht := by decide },
  { original := ⟨27314, by norm_num⟩, p := 316193, hp := Block27136.hp316193, r := 271007, t := 63509, hrt := by decide, hc1 := Block27136.hc1316193, hpExp := Block27136.hpExp316193, ht := by decide },
  { original := ⟨27315, by norm_num⟩, p := 316219, hp := Block27136.hp316219, r := 224000, t := 263639, hrt := by decide, hc1 := Block27136.hc1316219, hpExp := Block27136.hpExp316219, ht := by decide },
  { original := ⟨27316, by norm_num⟩, p := 316223, hp := Block27136.hp316223, r := 37298, t := 263236, hrt := by decide, hc1 := Block27136.hc1316223, hpExp := Block27136.hpExp316223, ht := by decide },
  { original := ⟨27317, by norm_num⟩, p := 316223, hp := Block27136.hp316223, r := 174280, t := 31100, hrt := by decide, hc1 := Block27136.hc1316223, hpExp := Block27136.hpExp316223, ht := by decide },
  { original := ⟨27318, by norm_num⟩, p := 316223, hp := Block27136.hp316223, r := 287875, t := 21887, hrt := by decide, hc1 := Block27136.hc1316223, hpExp := Block27136.hpExp316223, ht := by decide },
  { original := ⟨27319, by norm_num⟩, p := 316241, hp := Block27136.hp316241, r := 88909, t := 254759, hrt := by decide, hc1 := Block27136.hc1316241, hpExp := Block27136.hpExp316241, ht := by decide },
  { original := ⟨27320, by norm_num⟩, p := 316243, hp := Block27136.hp316243, r := 63469, t := 106705, hrt := by decide, hc1 := Block27136.hc1316243, hpExp := Block27136.hpExp316243, ht := by decide },
  { original := ⟨27321, by norm_num⟩, p := 316243, hp := Block27136.hp316243, r := 110263, t := 194607, hrt := by decide, hc1 := Block27136.hc1316243, hpExp := Block27136.hpExp316243, ht := by decide },
  { original := ⟨27322, by norm_num⟩, p := 316243, hp := Block27136.hp316243, r := 204125, t := 14931, hrt := by decide, hc1 := Block27136.hc1316243, hpExp := Block27136.hpExp316243, ht := by decide },
  { original := ⟨27323, by norm_num⟩, p := 316259, hp := Block27136.hp316259, r := 19136, t := 102606, hrt := by decide, hc1 := Block27136.hc1316259, hpExp := Block27136.hpExp316259, ht := by decide },
  { original := ⟨27324, by norm_num⟩, p := 316297, hp := Block27136.hp316297, r := 203184, t := 115867, hrt := by decide, hc1 := Block27136.hc1316297, hpExp := Block27136.hpExp316297, ht := by decide },
  { original := ⟨27325, by norm_num⟩, p := 316301, hp := Block27136.hp316301, r := 1089, t := 244578, hrt := by decide, hc1 := Block27136.hc1316301, hpExp := Block27136.hpExp316301, ht := by decide },
  { original := ⟨27326, by norm_num⟩, p := 316301, hp := Block27136.hp316301, r := 223460, t := 272976, hrt := by decide, hc1 := Block27136.hc1316301, hpExp := Block27136.hpExp316301, ht := by decide },
  { original := ⟨27327, by norm_num⟩, p := 316301, hp := Block27136.hp316301, r := 299477, t := 115048, hrt := by decide, hc1 := Block27136.hc1316301, hpExp := Block27136.hpExp316301, ht := by decide },
  { original := ⟨27328, by norm_num⟩, p := 316321, hp := Block27136.hp316321, r := 144539, t := 92537, hrt := by decide, hc1 := Block27136.hc1316321, hpExp := Block27136.hpExp316321, ht := by decide },
  { original := ⟨27329, by norm_num⟩, p := 316339, hp := Block27136.hp316339, r := 49884, t := 190581, hrt := by decide, hc1 := Block27136.hc1316339, hpExp := Block27136.hpExp316339, ht := by decide },
  { original := ⟨27330, by norm_num⟩, p := 316343, hp := Block27136.hp316343, r := 197588, t := 253179, hrt := by decide, hc1 := Block27136.hc1316343, hpExp := Block27136.hpExp316343, ht := by decide },
  { original := ⟨27331, by norm_num⟩, p := 316363, hp := Block27136.hp316363, r := 81267, t := 196173, hrt := by decide, hc1 := Block27136.hc1316363, hpExp := Block27136.hpExp316363, ht := by decide },
  { original := ⟨27332, by norm_num⟩, p := 316373, hp := Block27136.hp316373, r := 48738, t := 58669, hrt := by decide, hc1 := Block27136.hc1316373, hpExp := Block27136.hpExp316373, ht := by decide },
  { original := ⟨27333, by norm_num⟩, p := 316391, hp := Block27136.hp316391, r := 74060, t := 115243, hrt := by decide, hc1 := Block27136.hc1316391, hpExp := Block27136.hpExp316391, ht := by decide },
  { original := ⟨27334, by norm_num⟩, p := 316403, hp := Block27136.hp316403, r := 74475, t := 234586, hrt := by decide, hc1 := Block27136.hc1316403, hpExp := Block27136.hpExp316403, ht := by decide },
  { original := ⟨27335, by norm_num⟩, p := 316423, hp := Block27136.hp316423, r := 301564, t := 102709, hrt := by decide, hc1 := Block27136.hc1316423, hpExp := Block27136.hpExp316423, ht := by decide },
  { original := ⟨27336, by norm_num⟩, p := 316429, hp := Block27136.hp316429, r := 114103, t := 93329, hrt := by decide, hc1 := Block27136.hc1316429, hpExp := Block27136.hpExp316429, ht := by decide },
  { original := ⟨27337, by norm_num⟩, p := 316439, hp := Block27136.hp316439, r := 104875, t := 133349, hrt := by decide, hc1 := Block27136.hc1316439, hpExp := Block27136.hpExp316439, ht := by decide },
  { original := ⟨27338, by norm_num⟩, p := 316469, hp := Block27136.hp316469, r := 109468, t := 85344, hrt := by decide, hc1 := Block27136.hc1316469, hpExp := Block27136.hpExp316469, ht := by decide },
  { original := ⟨27339, by norm_num⟩, p := 316471, hp := Block27136.hp316471, r := 26292, t := 92368, hrt := by decide, hc1 := Block27136.hc1316471, hpExp := Block27136.hpExp316471, ht := by decide },
  { original := ⟨27340, by norm_num⟩, p := 316499, hp := Block27136.hp316499, r := 167064, t := 138495, hrt := by decide, hc1 := Block27136.hc1316499, hpExp := Block27136.hpExp316499, ht := by decide },
  { original := ⟨27341, by norm_num⟩, p := 316499, hp := Block27136.hp316499, r := 234242, t := 23285, hrt := by decide, hc1 := Block27136.hc1316499, hpExp := Block27136.hpExp316499, ht := by decide },
  { original := ⟨27342, by norm_num⟩, p := 316499, hp := Block27136.hp316499, r := 293857, t := 154719, hrt := by decide, hc1 := Block27136.hc1316499, hpExp := Block27136.hpExp316499, ht := by decide },
  { original := ⟨27343, by norm_num⟩, p := 316501, hp := Block27136.hp316501, r := 312412, t := 91632, hrt := by decide, hc1 := Block27136.hc1316501, hpExp := Block27136.hpExp316501, ht := by decide },
  { original := ⟨27344, by norm_num⟩, p := 316507, hp := Block27136.hp316507, r := 117191, t := 61507, hrt := by decide, hc1 := Block27136.hc1316507, hpExp := Block27136.hpExp316507, ht := by decide },
  { original := ⟨27345, by norm_num⟩, p := 316531, hp := Block27136.hp316531, r := 205377, t := 313673, hrt := by decide, hc1 := Block27136.hc1316531, hpExp := Block27136.hpExp316531, ht := by decide },
  { original := ⟨27346, by norm_num⟩, p := 316567, hp := Block27136.hp316567, r := 201657, t := 220640, hrt := by decide, hc1 := Block27136.hc1316567, hpExp := Block27136.hpExp316567, ht := by decide },
  { original := ⟨27347, by norm_num⟩, p := 316583, hp := Block27136.hp316583, r := 160877, t := 296195, hrt := by decide, hc1 := Block27136.hc1316583, hpExp := Block27136.hpExp316583, ht := by decide },
  { original := ⟨27348, by norm_num⟩, p := 316621, hp := Block27136.hp316621, r := 31566, t := 19545, hrt := by decide, hc1 := Block27136.hc1316621, hpExp := Block27136.hpExp316621, ht := by decide },
  { original := ⟨27349, by norm_num⟩, p := 316633, hp := Block27136.hp316633, r := 215544, t := 240248, hrt := by decide, hc1 := Block27136.hc1316633, hpExp := Block27136.hpExp316633, ht := by decide },
  { original := ⟨27350, by norm_num⟩, p := 316637, hp := Block27136.hp316637, r := 126649, t := 79368, hrt := by decide, hc1 := Block27136.hc1316637, hpExp := Block27136.hpExp316637, ht := by decide },
  { original := ⟨27351, by norm_num⟩, p := 316649, hp := Block27136.hp316649, r := 58147, t := 203400, hrt := by decide, hc1 := Block27136.hc1316649, hpExp := Block27136.hpExp316649, ht := by decide },
  { original := ⟨27352, by norm_num⟩, p := 316649, hp := Block27136.hp316649, r := 94362, t := 87809, hrt := by decide, hc1 := Block27136.hc1316649, hpExp := Block27136.hpExp316649, ht := by decide },
  { original := ⟨27353, by norm_num⟩, p := 316649, hp := Block27136.hp316649, r := 191471, t := 25440, hrt := by decide, hc1 := Block27136.hc1316649, hpExp := Block27136.hpExp316649, ht := by decide },
  { original := ⟨27354, by norm_num⟩, p := 316681, hp := Block27136.hp316681, r := 108627, t := 221891, hrt := by decide, hc1 := Block27136.hc1316681, hpExp := Block27136.hpExp316681, ht := by decide },
  { original := ⟨27355, by norm_num⟩, p := 316681, hp := Block27136.hp316681, r := 157177, t := 60449, hrt := by decide, hc1 := Block27136.hc1316681, hpExp := Block27136.hpExp316681, ht := by decide },
  { original := ⟨27356, by norm_num⟩, p := 316681, hp := Block27136.hp316681, r := 280836, t := 34341, hrt := by decide, hc1 := Block27136.hc1316681, hpExp := Block27136.hpExp316681, ht := by decide },
  { original := ⟨27357, by norm_num⟩, p := 316691, hp := Block27136.hp316691, r := 209097, t := 297102, hrt := by decide, hc1 := Block27136.hc1316691, hpExp := Block27136.hpExp316691, ht := by decide },
  { original := ⟨27358, by norm_num⟩, p := 316697, hp := Block27136.hp316697, r := 101575, t := 277557, hrt := by decide, hc1 := Block27136.hc1316697, hpExp := Block27136.hpExp316697, ht := by decide },
  { original := ⟨27359, by norm_num⟩, p := 316699, hp := Block27136.hp316699, r := 70352, t := 210984, hrt := by decide, hc1 := Block27136.hc1316699, hpExp := Block27136.hpExp316699, ht := by decide },
  { original := ⟨27360, by norm_num⟩, p := 316703, hp := Block27136.hp316703, r := 181383, t := 120564, hrt := by decide, hc1 := Block27136.hc1316703, hpExp := Block27136.hpExp316703, ht := by decide },
  { original := ⟨27361, by norm_num⟩, p := 316717, hp := Block27136.hp316717, r := 113635, t := 281433, hrt := by decide, hc1 := Block27136.hc1316717, hpExp := Block27136.hpExp316717, ht := by decide },
  { original := ⟨27362, by norm_num⟩, p := 316753, hp := Block27136.hp316753, r := 287187, t := 44161, hrt := by decide, hc1 := Block27136.hc1316753, hpExp := Block27136.hpExp316753, ht := by decide },
  { original := ⟨27363, by norm_num⟩, p := 316753, hp := Block27136.hp316753, r := 294671, t := 70479, hrt := by decide, hc1 := Block27136.hc1316753, hpExp := Block27136.hpExp316753, ht := by decide },
  { original := ⟨27364, by norm_num⟩, p := 316753, hp := Block27136.hp316753, r := 302520, t := 202113, hrt := by decide, hc1 := Block27136.hc1316753, hpExp := Block27136.hpExp316753, ht := by decide },
  { original := ⟨27365, by norm_num⟩, p := 316769, hp := Block27136.hp316769, r := 152513, t := 181898, hrt := by decide, hc1 := Block27136.hc1316769, hpExp := Block27136.hpExp316769, ht := by decide },
  { original := ⟨27366, by norm_num⟩, p := 316783, hp := Block27136.hp316783, r := 239108, t := 161464, hrt := by decide, hc1 := Block27136.hc1316783, hpExp := Block27136.hpExp316783, ht := by decide },
  { original := ⟨27367, by norm_num⟩, p := 316793, hp := Block27136.hp316793, r := 61282, t := 170513, hrt := by decide, hc1 := Block27136.hc1316793, hpExp := Block27136.hpExp316793, ht := by decide },
  { original := ⟨27368, by norm_num⟩, p := 316793, hp := Block27136.hp316793, r := 79130, t := 114694, hrt := by decide, hc1 := Block27136.hc1316793, hpExp := Block27136.hpExp316793, ht := by decide },
  { original := ⟨27369, by norm_num⟩, p := 316793, hp := Block27136.hp316793, r := 288297, t := 31586, hrt := by decide, hc1 := Block27136.hc1316793, hpExp := Block27136.hpExp316793, ht := by decide },
  { original := ⟨27370, by norm_num⟩, p := 316819, hp := Block27136.hp316819, r := 74667, t := 8442, hrt := by decide, hc1 := Block27136.hc1316819, hpExp := Block27136.hpExp316819, ht := by decide },
  { original := ⟨27371, by norm_num⟩, p := 316819, hp := Block27136.hp316819, r := 260242, t := 226121, hrt := by decide, hc1 := Block27136.hc1316819, hpExp := Block27136.hpExp316819, ht := by decide },
  { original := ⟨27372, by norm_num⟩, p := 316819, hp := Block27136.hp316819, r := 269136, t := 82256, hrt := by decide, hc1 := Block27136.hc1316819, hpExp := Block27136.hpExp316819, ht := by decide },
  { original := ⟨27373, by norm_num⟩, p := 316847, hp := Block27136.hp316847, r := 163755, t := 19484, hrt := by decide, hc1 := Block27136.hc1316847, hpExp := Block27136.hpExp316847, ht := by decide },
  { original := ⟨27374, by norm_num⟩, p := 316847, hp := Block27136.hp316847, r := 234338, t := 223130, hrt := by decide, hc1 := Block27136.hc1316847, hpExp := Block27136.hpExp316847, ht := by decide },
  { original := ⟨27375, by norm_num⟩, p := 316847, hp := Block27136.hp316847, r := 248219, t := 74233, hrt := by decide, hc1 := Block27136.hc1316847, hpExp := Block27136.hpExp316847, ht := by decide },
  { original := ⟨27376, by norm_num⟩, p := 316853, hp := Block27136.hp316853, r := 82445, t := 164267, hrt := by decide, hc1 := Block27136.hc1316853, hpExp := Block27136.hpExp316853, ht := by decide },
  { original := ⟨27377, by norm_num⟩, p := 316861, hp := Block27136.hp316861, r := 87985, t := 275026, hrt := by decide, hc1 := Block27136.hc1316861, hpExp := Block27136.hpExp316861, ht := by decide },
  { original := ⟨27378, by norm_num⟩, p := 316879, hp := Block27136.hp316879, r := 128459, t := 31636, hrt := by decide, hc1 := Block27136.hc1316879, hpExp := Block27136.hpExp316879, ht := by decide },
  { original := ⟨27379, by norm_num⟩, p := 316937, hp := Block27136.hp316937, r := 290991, t := 298998, hrt := by decide, hc1 := Block27136.hc1316937, hpExp := Block27136.hpExp316937, ht := by decide },
  { original := ⟨27380, by norm_num⟩, p := 316951, hp := Block27136.hp316951, r := 48788, t := 273082, hrt := by decide, hc1 := Block27136.hc1316951, hpExp := Block27136.hpExp316951, ht := by decide },
  { original := ⟨27381, by norm_num⟩, p := 316951, hp := Block27136.hp316951, r := 114479, t := 129614, hrt := by decide, hc1 := Block27136.hc1316951, hpExp := Block27136.hpExp316951, ht := by decide },
  { original := ⟨27382, by norm_num⟩, p := 316951, hp := Block27136.hp316951, r := 243073, t := 231206, hrt := by decide, hc1 := Block27136.hc1316951, hpExp := Block27136.hpExp316951, ht := by decide },
  { original := ⟨27383, by norm_num⟩, p := 316961, hp := Block27136.hp316961, r := 224077, t := 75635, hrt := by decide, hc1 := Block27136.hc1316961, hpExp := Block27136.hpExp316961, ht := by decide },
  { original := ⟨27384, by norm_num⟩, p := 316961, hp := Block27136.hp316961, r := 299008, t := 77857, hrt := by decide, hc1 := Block27136.hc1316961, hpExp := Block27136.hpExp316961, ht := by decide },
  { original := ⟨27385, by norm_num⟩, p := 316961, hp := Block27136.hp316961, r := 300871, t := 163469, hrt := by decide, hc1 := Block27136.hc1316961, hpExp := Block27136.hpExp316961, ht := by decide },
  { original := ⟨27386, by norm_num⟩, p := 317003, hp := Block27136.hp317003, r := 166568, t := 262126, hrt := by decide, hc1 := Block27136.hc1317003, hpExp := Block27136.hpExp317003, ht := by decide },
  { original := ⟨27387, by norm_num⟩, p := 317011, hp := Block27136.hp317011, r := 297121, t := 260513, hrt := by decide, hc1 := Block27136.hc1317011, hpExp := Block27136.hpExp317011, ht := by decide },
  { original := ⟨27388, by norm_num⟩, p := 317029, hp := Block27136.hp317029, r := 35224, t := 196090, hrt := by decide, hc1 := Block27136.hc1317029, hpExp := Block27136.hpExp317029, ht := by decide },
  { original := ⟨27389, by norm_num⟩, p := 317029, hp := Block27136.hp317029, r := 174847, t := 60143, hrt := by decide, hc1 := Block27136.hc1317029, hpExp := Block27136.hpExp317029, ht := by decide },
  { original := ⟨27390, by norm_num⟩, p := 317029, hp := Block27136.hp317029, r := 244969, t := 60796, hrt := by decide, hc1 := Block27136.hc1317029, hpExp := Block27136.hpExp317029, ht := by decide },
  { original := ⟨27391, by norm_num⟩, p := 317047, hp := Block27136.hp317047, r := 301303, t := 95379, hrt := by decide, hc1 := Block27136.hc1317047, hpExp := Block27136.hpExp317047, ht := by decide },
  { original := ⟨27392, by norm_num⟩, p := 317063, hp := Block27136.hp317063, r := 170511, t := 244225, hrt := by decide, hc1 := Block27136.hc1317063, hpExp := Block27136.hpExp317063, ht := by decide },
  { original := ⟨27393, by norm_num⟩, p := 317063, hp := Block27136.hp317063, r := 288162, t := 161698, hrt := by decide, hc1 := Block27136.hc1317063, hpExp := Block27136.hpExp317063, ht := by decide },
  { original := ⟨27394, by norm_num⟩, p := 317063, hp := Block27136.hp317063, r := 316217, t := 228203, hrt := by decide, hc1 := Block27136.hc1317063, hpExp := Block27136.hpExp317063, ht := by decide },
  { original := ⟨27395, by norm_num⟩, p := 317087, hp := Block27136.hp317087, r := 172865, t := 208043, hrt := by decide, hc1 := Block27136.hc1317087, hpExp := Block27136.hpExp317087, ht := by decide },
  { original := ⟨27396, by norm_num⟩, p := 317087, hp := Block27136.hp317087, r := 182132, t := 32541, hrt := by decide, hc1 := Block27136.hc1317087, hpExp := Block27136.hpExp317087, ht := by decide },
  { original := ⟨27397, by norm_num⟩, p := 317087, hp := Block27136.hp317087, r := 260601, t := 76503, hrt := by decide, hc1 := Block27136.hc1317087, hpExp := Block27136.hpExp317087, ht := by decide },
  { original := ⟨27398, by norm_num⟩, p := 317089, hp := Block27136.hp317089, r := 119166, t := 10186, hrt := by decide, hc1 := Block27136.hc1317089, hpExp := Block27136.hpExp317089, ht := by decide },
  { original := ⟨27399, by norm_num⟩, p := 317159, hp := Block27136.hp317159, r := 229369, t := 297854, hrt := by decide, hc1 := Block27136.hc1317159, hpExp := Block27136.hpExp317159, ht := by decide },
  { original := ⟨27400, by norm_num⟩, p := 317171, hp := Block27136.hp317171, r := 172419, t := 269234, hrt := by decide, hc1 := Block27136.hc1317171, hpExp := Block27136.hpExp317171, ht := by decide },
  { original := ⟨27401, by norm_num⟩, p := 317197, hp := Block27136.hp317197, r := 217540, t := 178903, hrt := by decide, hc1 := Block27136.hc1317197, hpExp := Block27136.hpExp317197, ht := by decide },
  { original := ⟨27402, by norm_num⟩, p := 317227, hp := Block27136.hp317227, r := 43382, t := 154311, hrt := by decide, hc1 := Block27136.hc1317227, hpExp := Block27136.hpExp317227, ht := by decide },
  { original := ⟨27403, by norm_num⟩, p := 317227, hp := Block27136.hp317227, r := 96730, t := 279662, hrt := by decide, hc1 := Block27136.hc1317227, hpExp := Block27136.hpExp317227, ht := by decide },
  { original := ⟨27404, by norm_num⟩, p := 317227, hp := Block27136.hp317227, r := 165963, t := 200481, hrt := by decide, hc1 := Block27136.hc1317227, hpExp := Block27136.hpExp317227, ht := by decide },
  { original := ⟨27405, by norm_num⟩, p := 317257, hp := Block27136.hp317257, r := 21926, t := 64627, hrt := by decide, hc1 := Block27136.hc1317257, hpExp := Block27136.hpExp317257, ht := by decide },
  { original := ⟨27406, by norm_num⟩, p := 317267, hp := Block27136.hp317267, r := 262737, t := 111405, hrt := by decide, hc1 := Block27136.hc1317267, hpExp := Block27136.hpExp317267, ht := by decide },
  { original := ⟨27407, by norm_num⟩, p := 317269, hp := Block27136.hp317269, r := 191896, t := 219989, hrt := by decide, hc1 := Block27136.hc1317269, hpExp := Block27136.hpExp317269, ht := by decide },
  { original := ⟨27408, by norm_num⟩, p := 317279, hp := Block27136.hp317279, r := 279042, t := 109409, hrt := by decide, hc1 := Block27136.hc1317279, hpExp := Block27136.hpExp317279, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime27136 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert27136 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert27136_original : CertSeq 27136 cert27136 := by intro i; fin_cases i <;> rfl

theorem cert27136_rawRoot (i : Fin 256) : rawEval (cert27136 i).p (cert27136 i).r = 0 := by
  exact cert_rawRoot (cert27136 i)

@[simp] theorem prime27136_absNorm (i : Fin 256) :
    (prime27136 i).asIdeal.absNorm = (cert27136 i).p := by
  simp [prime27136]

@[simp] theorem prime27136_inertiaDeg (i : Fin 256) :
    (prime27136 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime27136]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert27136_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert27136_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime27136_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime27136_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
