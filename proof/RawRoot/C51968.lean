import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block51968
theorem hp640463 : Nat.Prime 640463 := by norm_num
theorem hc1640463 : (K28Cubic.c1 : ZMod 640463) ≠ 0 := by decide
theorem hpExp640463 : ¬ 640463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 640463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp640477 : Nat.Prime 640477 := by norm_num
theorem hc1640477 : (K28Cubic.c1 : ZMod 640477) ≠ 0 := by decide
theorem hpExp640477 : ¬ 640477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 640477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp640483 : Nat.Prime 640483 := by norm_num
theorem hc1640483 : (K28Cubic.c1 : ZMod 640483) ≠ 0 := by decide
theorem hpExp640483 : ¬ 640483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 640483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp640499 : Nat.Prime 640499 := by norm_num
theorem hc1640499 : (K28Cubic.c1 : ZMod 640499) ≠ 0 := by decide
theorem hpExp640499 : ¬ 640499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 640499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp640529 : Nat.Prime 640529 := by norm_num
theorem hc1640529 : (K28Cubic.c1 : ZMod 640529) ≠ 0 := by decide
theorem hpExp640529 : ¬ 640529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 640529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp640579 : Nat.Prime 640579 := by norm_num
theorem hc1640579 : (K28Cubic.c1 : ZMod 640579) ≠ 0 := by decide
theorem hpExp640579 : ¬ 640579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 640579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp640583 : Nat.Prime 640583 := by norm_num
theorem hc1640583 : (K28Cubic.c1 : ZMod 640583) ≠ 0 := by decide
theorem hpExp640583 : ¬ 640583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 640583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp640589 : Nat.Prime 640589 := by norm_num
theorem hc1640589 : (K28Cubic.c1 : ZMod 640589) ≠ 0 := by decide
theorem hpExp640589 : ¬ 640589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 640589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp640613 : Nat.Prime 640613 := by norm_num
theorem hc1640613 : (K28Cubic.c1 : ZMod 640613) ≠ 0 := by decide
theorem hpExp640613 : ¬ 640613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 640613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp640621 : Nat.Prime 640621 := by norm_num
theorem hc1640621 : (K28Cubic.c1 : ZMod 640621) ≠ 0 := by decide
theorem hpExp640621 : ¬ 640621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 640621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp640649 : Nat.Prime 640649 := by norm_num
theorem hc1640649 : (K28Cubic.c1 : ZMod 640649) ≠ 0 := by decide
theorem hpExp640649 : ¬ 640649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 640649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp640663 : Nat.Prime 640663 := by norm_num
theorem hc1640663 : (K28Cubic.c1 : ZMod 640663) ≠ 0 := by decide
theorem hpExp640663 : ¬ 640663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 640663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp640669 : Nat.Prime 640669 := by norm_num
theorem hc1640669 : (K28Cubic.c1 : ZMod 640669) ≠ 0 := by decide
theorem hpExp640669 : ¬ 640669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 640669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp640687 : Nat.Prime 640687 := by norm_num
theorem hc1640687 : (K28Cubic.c1 : ZMod 640687) ≠ 0 := by decide
theorem hpExp640687 : ¬ 640687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 640687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp640691 : Nat.Prime 640691 := by norm_num
theorem hc1640691 : (K28Cubic.c1 : ZMod 640691) ≠ 0 := by decide
theorem hpExp640691 : ¬ 640691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 640691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp640727 : Nat.Prime 640727 := by norm_num
theorem hc1640727 : (K28Cubic.c1 : ZMod 640727) ≠ 0 := by decide
theorem hpExp640727 : ¬ 640727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 640727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp640733 : Nat.Prime 640733 := by norm_num
theorem hc1640733 : (K28Cubic.c1 : ZMod 640733) ≠ 0 := by decide
theorem hpExp640733 : ¬ 640733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 640733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp640741 : Nat.Prime 640741 := by norm_num
theorem hc1640741 : (K28Cubic.c1 : ZMod 640741) ≠ 0 := by decide
theorem hpExp640741 : ¬ 640741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 640741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp640771 : Nat.Prime 640771 := by norm_num
theorem hc1640771 : (K28Cubic.c1 : ZMod 640771) ≠ 0 := by decide
theorem hpExp640771 : ¬ 640771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 640771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp640847 : Nat.Prime 640847 := by norm_num
theorem hc1640847 : (K28Cubic.c1 : ZMod 640847) ≠ 0 := by decide
theorem hpExp640847 : ¬ 640847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 640847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp640859 : Nat.Prime 640859 := by norm_num
theorem hc1640859 : (K28Cubic.c1 : ZMod 640859) ≠ 0 := by decide
theorem hpExp640859 : ¬ 640859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 640859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp640873 : Nat.Prime 640873 := by norm_num
theorem hc1640873 : (K28Cubic.c1 : ZMod 640873) ≠ 0 := by decide
theorem hpExp640873 : ¬ 640873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 640873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp640907 : Nat.Prime 640907 := by norm_num
theorem hc1640907 : (K28Cubic.c1 : ZMod 640907) ≠ 0 := by decide
theorem hpExp640907 : ¬ 640907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 640907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp640919 : Nat.Prime 640919 := by norm_num
theorem hc1640919 : (K28Cubic.c1 : ZMod 640919) ≠ 0 := by decide
theorem hpExp640919 : ¬ 640919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 640919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp640933 : Nat.Prime 640933 := by norm_num
theorem hc1640933 : (K28Cubic.c1 : ZMod 640933) ≠ 0 := by decide
theorem hpExp640933 : ¬ 640933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 640933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp640943 : Nat.Prime 640943 := by norm_num
theorem hc1640943 : (K28Cubic.c1 : ZMod 640943) ≠ 0 := by decide
theorem hpExp640943 : ¬ 640943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 640943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp640949 : Nat.Prime 640949 := by norm_num
theorem hc1640949 : (K28Cubic.c1 : ZMod 640949) ≠ 0 := by decide
theorem hpExp640949 : ¬ 640949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 640949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp640957 : Nat.Prime 640957 := by norm_num
theorem hc1640957 : (K28Cubic.c1 : ZMod 640957) ≠ 0 := by decide
theorem hpExp640957 : ¬ 640957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 640957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp641051 : Nat.Prime 641051 := by norm_num
theorem hc1641051 : (K28Cubic.c1 : ZMod 641051) ≠ 0 := by decide
theorem hpExp641051 : ¬ 641051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 641051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp641057 : Nat.Prime 641057 := by norm_num
theorem hc1641057 : (K28Cubic.c1 : ZMod 641057) ≠ 0 := by decide
theorem hpExp641057 : ¬ 641057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 641057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp641077 : Nat.Prime 641077 := by norm_num
theorem hc1641077 : (K28Cubic.c1 : ZMod 641077) ≠ 0 := by decide
theorem hpExp641077 : ¬ 641077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 641077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp641089 : Nat.Prime 641089 := by norm_num
theorem hc1641089 : (K28Cubic.c1 : ZMod 641089) ≠ 0 := by decide
theorem hpExp641089 : ¬ 641089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 641089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp641143 : Nat.Prime 641143 := by norm_num
theorem hc1641143 : (K28Cubic.c1 : ZMod 641143) ≠ 0 := by decide
theorem hpExp641143 : ¬ 641143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 641143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp641197 : Nat.Prime 641197 := by norm_num
theorem hc1641197 : (K28Cubic.c1 : ZMod 641197) ≠ 0 := by decide
theorem hpExp641197 : ¬ 641197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 641197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp641203 : Nat.Prime 641203 := by norm_num
theorem hc1641203 : (K28Cubic.c1 : ZMod 641203) ≠ 0 := by decide
theorem hpExp641203 : ¬ 641203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 641203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp641213 : Nat.Prime 641213 := by norm_num
theorem hc1641213 : (K28Cubic.c1 : ZMod 641213) ≠ 0 := by decide
theorem hpExp641213 : ¬ 641213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 641213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp641227 : Nat.Prime 641227 := by norm_num
theorem hc1641227 : (K28Cubic.c1 : ZMod 641227) ≠ 0 := by decide
theorem hpExp641227 : ¬ 641227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 641227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp641239 : Nat.Prime 641239 := by norm_num
theorem hc1641239 : (K28Cubic.c1 : ZMod 641239) ≠ 0 := by decide
theorem hpExp641239 : ¬ 641239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 641239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp641261 : Nat.Prime 641261 := by norm_num
theorem hc1641261 : (K28Cubic.c1 : ZMod 641261) ≠ 0 := by decide
theorem hpExp641261 : ¬ 641261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 641261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp641287 : Nat.Prime 641287 := by norm_num
theorem hc1641287 : (K28Cubic.c1 : ZMod 641287) ≠ 0 := by decide
theorem hpExp641287 : ¬ 641287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 641287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp641317 : Nat.Prime 641317 := by norm_num
theorem hc1641317 : (K28Cubic.c1 : ZMod 641317) ≠ 0 := by decide
theorem hpExp641317 : ¬ 641317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 641317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp641371 : Nat.Prime 641371 := by norm_num
theorem hc1641371 : (K28Cubic.c1 : ZMod 641371) ≠ 0 := by decide
theorem hpExp641371 : ¬ 641371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 641371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp641387 : Nat.Prime 641387 := by norm_num
theorem hc1641387 : (K28Cubic.c1 : ZMod 641387) ≠ 0 := by decide
theorem hpExp641387 : ¬ 641387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 641387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp641411 : Nat.Prime 641411 := by norm_num
theorem hc1641411 : (K28Cubic.c1 : ZMod 641411) ≠ 0 := by decide
theorem hpExp641411 : ¬ 641411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 641411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp641419 : Nat.Prime 641419 := by norm_num
theorem hc1641419 : (K28Cubic.c1 : ZMod 641419) ≠ 0 := by decide
theorem hpExp641419 : ¬ 641419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 641419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp641437 : Nat.Prime 641437 := by norm_num
theorem hc1641437 : (K28Cubic.c1 : ZMod 641437) ≠ 0 := by decide
theorem hpExp641437 : ¬ 641437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 641437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp641453 : Nat.Prime 641453 := by norm_num
theorem hc1641453 : (K28Cubic.c1 : ZMod 641453) ≠ 0 := by decide
theorem hpExp641453 : ¬ 641453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 641453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp641467 : Nat.Prime 641467 := by norm_num
theorem hc1641467 : (K28Cubic.c1 : ZMod 641467) ≠ 0 := by decide
theorem hpExp641467 : ¬ 641467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 641467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp641471 : Nat.Prime 641471 := by norm_num
theorem hc1641471 : (K28Cubic.c1 : ZMod 641471) ≠ 0 := by decide
theorem hpExp641471 : ¬ 641471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 641471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp641519 : Nat.Prime 641519 := by norm_num
theorem hc1641519 : (K28Cubic.c1 : ZMod 641519) ≠ 0 := by decide
theorem hpExp641519 : ¬ 641519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 641519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp641549 : Nat.Prime 641549 := by norm_num
theorem hc1641549 : (K28Cubic.c1 : ZMod 641549) ≠ 0 := by decide
theorem hpExp641549 : ¬ 641549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 641549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp641551 : Nat.Prime 641551 := by norm_num
theorem hc1641551 : (K28Cubic.c1 : ZMod 641551) ≠ 0 := by decide
theorem hpExp641551 : ¬ 641551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 641551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp641579 : Nat.Prime 641579 := by norm_num
theorem hc1641579 : (K28Cubic.c1 : ZMod 641579) ≠ 0 := by decide
theorem hpExp641579 : ¬ 641579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 641579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp641581 : Nat.Prime 641581 := by norm_num
theorem hc1641581 : (K28Cubic.c1 : ZMod 641581) ≠ 0 := by decide
theorem hpExp641581 : ¬ 641581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 641581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp641623 : Nat.Prime 641623 := by norm_num
theorem hc1641623 : (K28Cubic.c1 : ZMod 641623) ≠ 0 := by decide
theorem hpExp641623 : ¬ 641623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 641623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp641633 : Nat.Prime 641633 := by norm_num
theorem hc1641633 : (K28Cubic.c1 : ZMod 641633) ≠ 0 := by decide
theorem hpExp641633 : ¬ 641633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 641633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp641701 : Nat.Prime 641701 := by norm_num
theorem hc1641701 : (K28Cubic.c1 : ZMod 641701) ≠ 0 := by decide
theorem hpExp641701 : ¬ 641701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 641701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp641713 : Nat.Prime 641713 := by norm_num
theorem hc1641713 : (K28Cubic.c1 : ZMod 641713) ≠ 0 := by decide
theorem hpExp641713 : ¬ 641713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 641713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp641747 : Nat.Prime 641747 := by norm_num
theorem hc1641747 : (K28Cubic.c1 : ZMod 641747) ≠ 0 := by decide
theorem hpExp641747 : ¬ 641747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 641747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp641761 : Nat.Prime 641761 := by norm_num
theorem hc1641761 : (K28Cubic.c1 : ZMod 641761) ≠ 0 := by decide
theorem hpExp641761 : ¬ 641761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 641761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp641791 : Nat.Prime 641791 := by norm_num
theorem hc1641791 : (K28Cubic.c1 : ZMod 641791) ≠ 0 := by decide
theorem hpExp641791 : ¬ 641791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 641791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp641803 : Nat.Prime 641803 := by norm_num
theorem hc1641803 : (K28Cubic.c1 : ZMod 641803) ≠ 0 := by decide
theorem hpExp641803 : ¬ 641803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 641803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp641813 : Nat.Prime 641813 := by norm_num
theorem hc1641813 : (K28Cubic.c1 : ZMod 641813) ≠ 0 := by decide
theorem hpExp641813 : ¬ 641813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 641813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp641819 : Nat.Prime 641819 := by norm_num
theorem hc1641819 : (K28Cubic.c1 : ZMod 641819) ≠ 0 := by decide
theorem hpExp641819 : ¬ 641819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 641819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp641827 : Nat.Prime 641827 := by norm_num
theorem hc1641827 : (K28Cubic.c1 : ZMod 641827) ≠ 0 := by decide
theorem hpExp641827 : ¬ 641827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 641827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp641843 : Nat.Prime 641843 := by norm_num
theorem hc1641843 : (K28Cubic.c1 : ZMod 641843) ≠ 0 := by decide
theorem hpExp641843 : ¬ 641843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 641843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp641881 : Nat.Prime 641881 := by norm_num
theorem hc1641881 : (K28Cubic.c1 : ZMod 641881) ≠ 0 := by decide
theorem hpExp641881 : ¬ 641881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 641881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp641891 : Nat.Prime 641891 := by norm_num
theorem hc1641891 : (K28Cubic.c1 : ZMod 641891) ≠ 0 := by decide
theorem hpExp641891 : ¬ 641891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 641891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp641897 : Nat.Prime 641897 := by norm_num
theorem hc1641897 : (K28Cubic.c1 : ZMod 641897) ≠ 0 := by decide
theorem hpExp641897 : ¬ 641897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 641897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp641909 : Nat.Prime 641909 := by norm_num
theorem hc1641909 : (K28Cubic.c1 : ZMod 641909) ≠ 0 := by decide
theorem hpExp641909 : ¬ 641909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 641909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp641923 : Nat.Prime 641923 := by norm_num
theorem hc1641923 : (K28Cubic.c1 : ZMod 641923) ≠ 0 := by decide
theorem hpExp641923 : ¬ 641923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 641923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp641929 : Nat.Prime 641929 := by norm_num
theorem hc1641929 : (K28Cubic.c1 : ZMod 641929) ≠ 0 := by decide
theorem hpExp641929 : ¬ 641929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 641929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp641959 : Nat.Prime 641959 := by norm_num
theorem hc1641959 : (K28Cubic.c1 : ZMod 641959) ≠ 0 := by decide
theorem hpExp641959 : ¬ 641959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 641959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp641969 : Nat.Prime 641969 := by norm_num
theorem hc1641969 : (K28Cubic.c1 : ZMod 641969) ≠ 0 := by decide
theorem hpExp641969 : ¬ 641969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 641969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp642011 : Nat.Prime 642011 := by norm_num
theorem hc1642011 : (K28Cubic.c1 : ZMod 642011) ≠ 0 := by decide
theorem hpExp642011 : ¬ 642011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 642011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp642071 : Nat.Prime 642071 := by norm_num
theorem hc1642071 : (K28Cubic.c1 : ZMod 642071) ≠ 0 := by decide
theorem hpExp642071 : ¬ 642071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 642071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp642077 : Nat.Prime 642077 := by norm_num
theorem hc1642077 : (K28Cubic.c1 : ZMod 642077) ≠ 0 := by decide
theorem hpExp642077 : ¬ 642077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 642077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp642121 : Nat.Prime 642121 := by norm_num
theorem hc1642121 : (K28Cubic.c1 : ZMod 642121) ≠ 0 := by decide
theorem hpExp642121 : ¬ 642121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 642121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp642149 : Nat.Prime 642149 := by norm_num
theorem hc1642149 : (K28Cubic.c1 : ZMod 642149) ≠ 0 := by decide
theorem hpExp642149 : ¬ 642149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 642149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp642151 : Nat.Prime 642151 := by norm_num
theorem hc1642151 : (K28Cubic.c1 : ZMod 642151) ≠ 0 := by decide
theorem hpExp642151 : ¬ 642151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 642151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp642197 : Nat.Prime 642197 := by norm_num
theorem hc1642197 : (K28Cubic.c1 : ZMod 642197) ≠ 0 := by decide
theorem hpExp642197 : ¬ 642197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 642197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp642199 : Nat.Prime 642199 := by norm_num
theorem hc1642199 : (K28Cubic.c1 : ZMod 642199) ≠ 0 := by decide
theorem hpExp642199 : ¬ 642199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 642199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp642211 : Nat.Prime 642211 := by norm_num
theorem hc1642211 : (K28Cubic.c1 : ZMod 642211) ≠ 0 := by decide
theorem hpExp642211 : ¬ 642211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 642211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp642217 : Nat.Prime 642217 := by norm_num
theorem hc1642217 : (K28Cubic.c1 : ZMod 642217) ≠ 0 := by decide
theorem hpExp642217 : ¬ 642217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 642217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp642223 : Nat.Prime 642223 := by norm_num
theorem hc1642223 : (K28Cubic.c1 : ZMod 642223) ≠ 0 := by decide
theorem hpExp642223 : ¬ 642223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 642223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp642233 : Nat.Prime 642233 := by norm_num
theorem hc1642233 : (K28Cubic.c1 : ZMod 642233) ≠ 0 := by decide
theorem hpExp642233 : ¬ 642233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 642233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp642247 : Nat.Prime 642247 := by norm_num
theorem hc1642247 : (K28Cubic.c1 : ZMod 642247) ≠ 0 := by decide
theorem hpExp642247 : ¬ 642247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 642247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp642253 : Nat.Prime 642253 := by norm_num
theorem hc1642253 : (K28Cubic.c1 : ZMod 642253) ≠ 0 := by decide
theorem hpExp642253 : ¬ 642253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 642253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp642281 : Nat.Prime 642281 := by norm_num
theorem hc1642281 : (K28Cubic.c1 : ZMod 642281) ≠ 0 := by decide
theorem hpExp642281 : ¬ 642281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 642281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp642359 : Nat.Prime 642359 := by norm_num
theorem hc1642359 : (K28Cubic.c1 : ZMod 642359) ≠ 0 := by decide
theorem hpExp642359 : ¬ 642359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 642359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp642361 : Nat.Prime 642361 := by norm_num
theorem hc1642361 : (K28Cubic.c1 : ZMod 642361) ≠ 0 := by decide
theorem hpExp642361 : ¬ 642361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 642361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp642373 : Nat.Prime 642373 := by norm_num
theorem hc1642373 : (K28Cubic.c1 : ZMod 642373) ≠ 0 := by decide
theorem hpExp642373 : ¬ 642373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 642373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp642403 : Nat.Prime 642403 := by norm_num
theorem hc1642403 : (K28Cubic.c1 : ZMod 642403) ≠ 0 := by decide
theorem hpExp642403 : ¬ 642403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 642403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp642407 : Nat.Prime 642407 := by norm_num
theorem hc1642407 : (K28Cubic.c1 : ZMod 642407) ≠ 0 := by decide
theorem hpExp642407 : ¬ 642407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 642407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp642419 : Nat.Prime 642419 := by norm_num
theorem hc1642419 : (K28Cubic.c1 : ZMod 642419) ≠ 0 := by decide
theorem hpExp642419 : ¬ 642419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 642419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp642427 : Nat.Prime 642427 := by norm_num
theorem hc1642427 : (K28Cubic.c1 : ZMod 642427) ≠ 0 := by decide
theorem hpExp642427 : ¬ 642427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 642427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp642487 : Nat.Prime 642487 := by norm_num
theorem hc1642487 : (K28Cubic.c1 : ZMod 642487) ≠ 0 := by decide
theorem hpExp642487 : ¬ 642487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 642487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp642527 : Nat.Prime 642527 := by norm_num
theorem hc1642527 : (K28Cubic.c1 : ZMod 642527) ≠ 0 := by decide
theorem hpExp642527 : ¬ 642527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 642527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp642529 : Nat.Prime 642529 := by norm_num
theorem hc1642529 : (K28Cubic.c1 : ZMod 642529) ≠ 0 := by decide
theorem hpExp642529 : ¬ 642529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 642529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp642581 : Nat.Prime 642581 := by norm_num
theorem hc1642581 : (K28Cubic.c1 : ZMod 642581) ≠ 0 := by decide
theorem hpExp642581 : ¬ 642581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 642581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp642613 : Nat.Prime 642613 := by norm_num
theorem hc1642613 : (K28Cubic.c1 : ZMod 642613) ≠ 0 := by decide
theorem hpExp642613 : ¬ 642613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 642613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp642623 : Nat.Prime 642623 := by norm_num
theorem hc1642623 : (K28Cubic.c1 : ZMod 642623) ≠ 0 := by decide
theorem hpExp642623 : ¬ 642623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 642623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp642673 : Nat.Prime 642673 := by norm_num
theorem hc1642673 : (K28Cubic.c1 : ZMod 642673) ≠ 0 := by decide
theorem hpExp642673 : ¬ 642673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 642673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp642701 : Nat.Prime 642701 := by norm_num
theorem hc1642701 : (K28Cubic.c1 : ZMod 642701) ≠ 0 := by decide
theorem hpExp642701 : ¬ 642701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 642701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp642737 : Nat.Prime 642737 := by norm_num
theorem hc1642737 : (K28Cubic.c1 : ZMod 642737) ≠ 0 := by decide
theorem hpExp642737 : ¬ 642737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 642737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp642739 : Nat.Prime 642739 := by norm_num
theorem hc1642739 : (K28Cubic.c1 : ZMod 642739) ≠ 0 := by decide
theorem hpExp642739 : ¬ 642739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 642739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp642779 : Nat.Prime 642779 := by norm_num
theorem hc1642779 : (K28Cubic.c1 : ZMod 642779) ≠ 0 := by decide
theorem hpExp642779 : ¬ 642779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 642779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp642797 : Nat.Prime 642797 := by norm_num
theorem hc1642797 : (K28Cubic.c1 : ZMod 642797) ≠ 0 := by decide
theorem hpExp642797 : ¬ 642797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 642797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp642799 : Nat.Prime 642799 := by norm_num
theorem hc1642799 : (K28Cubic.c1 : ZMod 642799) ≠ 0 := by decide
theorem hpExp642799 : ¬ 642799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 642799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp642809 : Nat.Prime 642809 := by norm_num
theorem hc1642809 : (K28Cubic.c1 : ZMod 642809) ≠ 0 := by decide
theorem hpExp642809 : ¬ 642809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 642809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp642853 : Nat.Prime 642853 := by norm_num
theorem hc1642853 : (K28Cubic.c1 : ZMod 642853) ≠ 0 := by decide
theorem hpExp642853 : ¬ 642853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 642853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp642869 : Nat.Prime 642869 := by norm_num
theorem hc1642869 : (K28Cubic.c1 : ZMod 642869) ≠ 0 := by decide
theorem hpExp642869 : ¬ 642869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 642869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp642871 : Nat.Prime 642871 := by norm_num
theorem hc1642871 : (K28Cubic.c1 : ZMod 642871) ≠ 0 := by decide
theorem hpExp642871 : ¬ 642871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 642871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp642881 : Nat.Prime 642881 := by norm_num
theorem hc1642881 : (K28Cubic.c1 : ZMod 642881) ≠ 0 := by decide
theorem hpExp642881 : ¬ 642881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 642881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp642899 : Nat.Prime 642899 := by norm_num
theorem hc1642899 : (K28Cubic.c1 : ZMod 642899) ≠ 0 := by decide
theorem hpExp642899 : ¬ 642899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 642899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp642907 : Nat.Prime 642907 := by norm_num
theorem hc1642907 : (K28Cubic.c1 : ZMod 642907) ≠ 0 := by decide
theorem hpExp642907 : ¬ 642907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 642907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp642931 : Nat.Prime 642931 := by norm_num
theorem hc1642931 : (K28Cubic.c1 : ZMod 642931) ≠ 0 := by decide
theorem hpExp642931 : ¬ 642931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 642931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp642947 : Nat.Prime 642947 := by norm_num
theorem hc1642947 : (K28Cubic.c1 : ZMod 642947) ≠ 0 := by decide
theorem hpExp642947 : ¬ 642947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 642947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp642953 : Nat.Prime 642953 := by norm_num
theorem hc1642953 : (K28Cubic.c1 : ZMod 642953) ≠ 0 := by decide
theorem hpExp642953 : ¬ 642953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 642953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp642997 : Nat.Prime 642997 := by norm_num
theorem hc1642997 : (K28Cubic.c1 : ZMod 642997) ≠ 0 := by decide
theorem hpExp642997 : ¬ 642997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 642997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp643021 : Nat.Prime 643021 := by norm_num
theorem hc1643021 : (K28Cubic.c1 : ZMod 643021) ≠ 0 := by decide
theorem hpExp643021 : ¬ 643021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 643021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp643031 : Nat.Prime 643031 := by norm_num
theorem hc1643031 : (K28Cubic.c1 : ZMod 643031) ≠ 0 := by decide
theorem hpExp643031 : ¬ 643031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 643031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp643039 : Nat.Prime 643039 := by norm_num
theorem hc1643039 : (K28Cubic.c1 : ZMod 643039) ≠ 0 := by decide
theorem hpExp643039 : ¬ 643039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 643039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp643061 : Nat.Prime 643061 := by norm_num
theorem hc1643061 : (K28Cubic.c1 : ZMod 643061) ≠ 0 := by decide
theorem hpExp643061 : ¬ 643061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 643061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp643073 : Nat.Prime 643073 := by norm_num
theorem hc1643073 : (K28Cubic.c1 : ZMod 643073) ≠ 0 := by decide
theorem hpExp643073 : ¬ 643073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 643073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp643129 : Nat.Prime 643129 := by norm_num
theorem hc1643129 : (K28Cubic.c1 : ZMod 643129) ≠ 0 := by decide
theorem hpExp643129 : ¬ 643129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 643129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp643183 : Nat.Prime 643183 := by norm_num
theorem hc1643183 : (K28Cubic.c1 : ZMod 643183) ≠ 0 := by decide
theorem hpExp643183 : ¬ 643183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 643183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp643187 : Nat.Prime 643187 := by norm_num
theorem hc1643187 : (K28Cubic.c1 : ZMod 643187) ≠ 0 := by decide
theorem hpExp643187 : ¬ 643187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 643187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp643199 : Nat.Prime 643199 := by norm_num
theorem hc1643199 : (K28Cubic.c1 : ZMod 643199) ≠ 0 := by decide
theorem hpExp643199 : ¬ 643199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 643199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp643217 : Nat.Prime 643217 := by norm_num
theorem hc1643217 : (K28Cubic.c1 : ZMod 643217) ≠ 0 := by decide
theorem hpExp643217 : ¬ 643217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 643217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp643231 : Nat.Prime 643231 := by norm_num
theorem hc1643231 : (K28Cubic.c1 : ZMod 643231) ≠ 0 := by decide
theorem hpExp643231 : ¬ 643231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 643231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp643243 : Nat.Prime 643243 := by norm_num
theorem hc1643243 : (K28Cubic.c1 : ZMod 643243) ≠ 0 := by decide
theorem hpExp643243 : ¬ 643243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 643243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp643301 : Nat.Prime 643301 := by norm_num
theorem hc1643301 : (K28Cubic.c1 : ZMod 643301) ≠ 0 := by decide
theorem hpExp643301 : ¬ 643301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 643301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp643403 : Nat.Prime 643403 := by norm_num
theorem hc1643403 : (K28Cubic.c1 : ZMod 643403) ≠ 0 := by decide
theorem hpExp643403 : ¬ 643403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 643403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp643421 : Nat.Prime 643421 := by norm_num
theorem hc1643421 : (K28Cubic.c1 : ZMod 643421) ≠ 0 := by decide
theorem hpExp643421 : ¬ 643421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 643421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp643429 : Nat.Prime 643429 := by norm_num
theorem hc1643429 : (K28Cubic.c1 : ZMod 643429) ≠ 0 := by decide
theorem hpExp643429 : ¬ 643429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 643429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp643453 : Nat.Prime 643453 := by norm_num
theorem hc1643453 : (K28Cubic.c1 : ZMod 643453) ≠ 0 := by decide
theorem hpExp643453 : ¬ 643453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 643453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp643493 : Nat.Prime 643493 := by norm_num
theorem hc1643493 : (K28Cubic.c1 : ZMod 643493) ≠ 0 := by decide
theorem hpExp643493 : ¬ 643493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 643493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp643507 : Nat.Prime 643507 := by norm_num
theorem hc1643507 : (K28Cubic.c1 : ZMod 643507) ≠ 0 := by decide
theorem hpExp643507 : ¬ 643507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 643507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp643523 : Nat.Prime 643523 := by norm_num
theorem hc1643523 : (K28Cubic.c1 : ZMod 643523) ≠ 0 := by decide
theorem hpExp643523 : ¬ 643523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 643523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp643553 : Nat.Prime 643553 := by norm_num
theorem hc1643553 : (K28Cubic.c1 : ZMod 643553) ≠ 0 := by decide
theorem hpExp643553 : ¬ 643553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 643553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp643567 : Nat.Prime 643567 := by norm_num
theorem hc1643567 : (K28Cubic.c1 : ZMod 643567) ≠ 0 := by decide
theorem hpExp643567 : ¬ 643567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 643567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp643583 : Nat.Prime 643583 := by norm_num
theorem hc1643583 : (K28Cubic.c1 : ZMod 643583) ≠ 0 := by decide
theorem hpExp643583 : ¬ 643583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 643583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp643589 : Nat.Prime 643589 := by norm_num
theorem hc1643589 : (K28Cubic.c1 : ZMod 643589) ≠ 0 := by decide
theorem hpExp643589 : ¬ 643589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 643589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp643619 : Nat.Prime 643619 := by norm_num
theorem hc1643619 : (K28Cubic.c1 : ZMod 643619) ≠ 0 := by decide
theorem hpExp643619 : ¬ 643619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 643619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp643633 : Nat.Prime 643633 := by norm_num
theorem hc1643633 : (K28Cubic.c1 : ZMod 643633) ≠ 0 := by decide
theorem hpExp643633 : ¬ 643633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 643633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp643639 : Nat.Prime 643639 := by norm_num
theorem hc1643639 : (K28Cubic.c1 : ZMod 643639) ≠ 0 := by decide
theorem hpExp643639 : ¬ 643639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 643639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp643651 : Nat.Prime 643651 := by norm_num
theorem hc1643651 : (K28Cubic.c1 : ZMod 643651) ≠ 0 := by decide
theorem hpExp643651 : ¬ 643651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 643651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp643661 : Nat.Prime 643661 := by norm_num
theorem hc1643661 : (K28Cubic.c1 : ZMod 643661) ≠ 0 := by decide
theorem hpExp643661 : ¬ 643661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 643661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp643681 : Nat.Prime 643681 := by norm_num
theorem hc1643681 : (K28Cubic.c1 : ZMod 643681) ≠ 0 := by decide
theorem hpExp643681 : ¬ 643681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 643681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp643691 : Nat.Prime 643691 := by norm_num
theorem hc1643691 : (K28Cubic.c1 : ZMod 643691) ≠ 0 := by decide
theorem hpExp643691 : ¬ 643691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 643691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp643693 : Nat.Prime 643693 := by norm_num
theorem hc1643693 : (K28Cubic.c1 : ZMod 643693) ≠ 0 := by decide
theorem hpExp643693 : ¬ 643693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 643693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp643723 : Nat.Prime 643723 := by norm_num
theorem hc1643723 : (K28Cubic.c1 : ZMod 643723) ≠ 0 := by decide
theorem hpExp643723 : ¬ 643723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 643723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp643729 : Nat.Prime 643729 := by norm_num
theorem hc1643729 : (K28Cubic.c1 : ZMod 643729) ≠ 0 := by decide
theorem hpExp643729 : ¬ 643729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 643729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp643751 : Nat.Prime 643751 := by norm_num
theorem hc1643751 : (K28Cubic.c1 : ZMod 643751) ≠ 0 := by decide
theorem hpExp643751 : ¬ 643751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 643751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp643781 : Nat.Prime 643781 := by norm_num
theorem hc1643781 : (K28Cubic.c1 : ZMod 643781) ≠ 0 := by decide
theorem hpExp643781 : ¬ 643781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 643781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp643849 : Nat.Prime 643849 := by norm_num
theorem hc1643849 : (K28Cubic.c1 : ZMod 643849) ≠ 0 := by decide
theorem hpExp643849 : ¬ 643849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 643849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp643859 : Nat.Prime 643859 := by norm_num
theorem hc1643859 : (K28Cubic.c1 : ZMod 643859) ≠ 0 := by decide
theorem hpExp643859 : ¬ 643859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 643859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp643879 : Nat.Prime 643879 := by norm_num
theorem hc1643879 : (K28Cubic.c1 : ZMod 643879) ≠ 0 := by decide
theorem hpExp643879 : ¬ 643879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 643879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp643883 : Nat.Prime 643883 := by norm_num
theorem hc1643883 : (K28Cubic.c1 : ZMod 643883) ≠ 0 := by decide
theorem hpExp643883 : ¬ 643883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 643883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp643919 : Nat.Prime 643919 := by norm_num
theorem hc1643919 : (K28Cubic.c1 : ZMod 643919) ≠ 0 := by decide
theorem hpExp643919 : ¬ 643919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 643919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp643949 : Nat.Prime 643949 := by norm_num
theorem hc1643949 : (K28Cubic.c1 : ZMod 643949) ≠ 0 := by decide
theorem hpExp643949 : ¬ 643949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 643949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp643957 : Nat.Prime 643957 := by norm_num
theorem hc1643957 : (K28Cubic.c1 : ZMod 643957) ≠ 0 := by decide
theorem hpExp643957 : ¬ 643957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 643957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp643961 : Nat.Prime 643961 := by norm_num
theorem hc1643961 : (K28Cubic.c1 : ZMod 643961) ≠ 0 := by decide
theorem hpExp643961 : ¬ 643961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 643961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp643991 : Nat.Prime 643991 := by norm_num
theorem hc1643991 : (K28Cubic.c1 : ZMod 643991) ≠ 0 := by decide
theorem hpExp643991 : ¬ 643991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 643991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp644029 : Nat.Prime 644029 := by norm_num
theorem hc1644029 : (K28Cubic.c1 : ZMod 644029) ≠ 0 := by decide
theorem hpExp644029 : ¬ 644029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 644029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp644051 : Nat.Prime 644051 := by norm_num
theorem hc1644051 : (K28Cubic.c1 : ZMod 644051) ≠ 0 := by decide
theorem hpExp644051 : ¬ 644051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 644051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp644053 : Nat.Prime 644053 := by norm_num
theorem hc1644053 : (K28Cubic.c1 : ZMod 644053) ≠ 0 := by decide
theorem hpExp644053 : ¬ 644053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 644053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp644057 : Nat.Prime 644057 := by norm_num
theorem hc1644057 : (K28Cubic.c1 : ZMod 644057) ≠ 0 := by decide
theorem hpExp644057 : ¬ 644057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 644057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp644101 : Nat.Prime 644101 := by norm_num
theorem hc1644101 : (K28Cubic.c1 : ZMod 644101) ≠ 0 := by decide
theorem hpExp644101 : ¬ 644101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 644101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp644107 : Nat.Prime 644107 := by norm_num
theorem hc1644107 : (K28Cubic.c1 : ZMod 644107) ≠ 0 := by decide
theorem hpExp644107 : ¬ 644107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 644107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp644117 : Nat.Prime 644117 := by norm_num
theorem hc1644117 : (K28Cubic.c1 : ZMod 644117) ≠ 0 := by decide
theorem hpExp644117 : ¬ 644117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 644117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp644129 : Nat.Prime 644129 := by norm_num
theorem hc1644129 : (K28Cubic.c1 : ZMod 644129) ≠ 0 := by decide
theorem hpExp644129 : ¬ 644129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 644129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp644131 : Nat.Prime 644131 := by norm_num
theorem hc1644131 : (K28Cubic.c1 : ZMod 644131) ≠ 0 := by decide
theorem hpExp644131 : ¬ 644131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 644131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp644143 : Nat.Prime 644143 := by norm_num
theorem hc1644143 : (K28Cubic.c1 : ZMod 644143) ≠ 0 := by decide
theorem hpExp644143 : ¬ 644143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 644143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp644153 : Nat.Prime 644153 := by norm_num
theorem hc1644153 : (K28Cubic.c1 : ZMod 644153) ≠ 0 := by decide
theorem hpExp644153 : ¬ 644153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 644153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp644173 : Nat.Prime 644173 := by norm_num
theorem hc1644173 : (K28Cubic.c1 : ZMod 644173) ≠ 0 := by decide
theorem hpExp644173 : ¬ 644173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 644173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp644191 : Nat.Prime 644191 := by norm_num
theorem hc1644191 : (K28Cubic.c1 : ZMod 644191) ≠ 0 := by decide
theorem hpExp644191 : ¬ 644191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 644191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp644197 : Nat.Prime 644197 := by norm_num
theorem hc1644197 : (K28Cubic.c1 : ZMod 644197) ≠ 0 := by decide
theorem hpExp644197 : ¬ 644197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 644197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp644227 : Nat.Prime 644227 := by norm_num
theorem hc1644227 : (K28Cubic.c1 : ZMod 644227) ≠ 0 := by decide
theorem hpExp644227 : ¬ 644227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 644227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block51968

/-- Raw-root certificates 51968 through 52223; original columns are stored explicitly. -/
def cert51968 : Fin 256 → RootCert := ![
  { original := ⟨51985, by norm_num⟩, p := 640463, hp := Block51968.hp640463, r := 311946, t := 511333, hrt := by decide, hc1 := Block51968.hc1640463, hpExp := Block51968.hpExp640463, ht := by decide },
  { original := ⟨51986, by norm_num⟩, p := 640477, hp := Block51968.hp640477, r := 60020, t := 637200, hrt := by decide, hc1 := Block51968.hc1640477, hpExp := Block51968.hpExp640477, ht := by decide },
  { original := ⟨51987, by norm_num⟩, p := 640483, hp := Block51968.hp640483, r := 106389, t := 564459, hrt := by decide, hc1 := Block51968.hc1640483, hpExp := Block51968.hpExp640483, ht := by decide },
  { original := ⟨51988, by norm_num⟩, p := 640483, hp := Block51968.hp640483, r := 470688, t := 276214, hrt := by decide, hc1 := Block51968.hc1640483, hpExp := Block51968.hpExp640483, ht := by decide },
  { original := ⟨51989, by norm_num⟩, p := 640483, hp := Block51968.hp640483, r := 481000, t := 440293, hrt := by decide, hc1 := Block51968.hc1640483, hpExp := Block51968.hpExp640483, ht := by decide },
  { original := ⟨51990, by norm_num⟩, p := 640499, hp := Block51968.hp640499, r := 441455, t := 326138, hrt := by decide, hc1 := Block51968.hc1640499, hpExp := Block51968.hpExp640499, ht := by decide },
  { original := ⟨51991, by norm_num⟩, p := 640529, hp := Block51968.hp640529, r := 328281, t := 428858, hrt := by decide, hc1 := Block51968.hc1640529, hpExp := Block51968.hpExp640529, ht := by decide },
  { original := ⟨51992, by norm_num⟩, p := 640579, hp := Block51968.hp640579, r := 168026, t := 444443, hrt := by decide, hc1 := Block51968.hc1640579, hpExp := Block51968.hpExp640579, ht := by decide },
  { original := ⟨51993, by norm_num⟩, p := 640579, hp := Block51968.hp640579, r := 234347, t := 497177, hrt := by decide, hc1 := Block51968.hc1640579, hpExp := Block51968.hpExp640579, ht := by decide },
  { original := ⟨51994, by norm_num⟩, p := 640579, hp := Block51968.hp640579, r := 397634, t := 339538, hrt := by decide, hc1 := Block51968.hc1640579, hpExp := Block51968.hpExp640579, ht := by decide },
  { original := ⟨51995, by norm_num⟩, p := 640583, hp := Block51968.hp640583, r := 382978, t := 284837, hrt := by decide, hc1 := Block51968.hc1640583, hpExp := Block51968.hpExp640583, ht := by decide },
  { original := ⟨51996, by norm_num⟩, p := 640589, hp := Block51968.hp640589, r := 261377, t := 133242, hrt := by decide, hc1 := Block51968.hc1640589, hpExp := Block51968.hpExp640589, ht := by decide },
  { original := ⟨51997, by norm_num⟩, p := 640613, hp := Block51968.hp640613, r := 604595, t := 558510, hrt := by decide, hc1 := Block51968.hc1640613, hpExp := Block51968.hpExp640613, ht := by decide },
  { original := ⟨51998, by norm_num⟩, p := 640621, hp := Block51968.hp640621, r := 468329, t := 363680, hrt := by decide, hc1 := Block51968.hc1640621, hpExp := Block51968.hpExp640621, ht := by decide },
  { original := ⟨51999, by norm_num⟩, p := 640649, hp := Block51968.hp640649, r := 214954, t := 90567, hrt := by decide, hc1 := Block51968.hc1640649, hpExp := Block51968.hpExp640649, ht := by decide },
  { original := ⟨52000, by norm_num⟩, p := 640663, hp := Block51968.hp640663, r := 81988, t := 356435, hrt := by decide, hc1 := Block51968.hc1640663, hpExp := Block51968.hpExp640663, ht := by decide },
  { original := ⟨52001, by norm_num⟩, p := 640669, hp := Block51968.hp640669, r := 414202, t := 481669, hrt := by decide, hc1 := Block51968.hc1640669, hpExp := Block51968.hpExp640669, ht := by decide },
  { original := ⟨52002, by norm_num⟩, p := 640687, hp := Block51968.hp640687, r := 393902, t := 88717, hrt := by decide, hc1 := Block51968.hc1640687, hpExp := Block51968.hpExp640687, ht := by decide },
  { original := ⟨52003, by norm_num⟩, p := 640691, hp := Block51968.hp640691, r := 178084, t := 220354, hrt := by decide, hc1 := Block51968.hc1640691, hpExp := Block51968.hpExp640691, ht := by decide },
  { original := ⟨52004, by norm_num⟩, p := 640691, hp := Block51968.hp640691, r := 514830, t := 451305, hrt := by decide, hc1 := Block51968.hc1640691, hpExp := Block51968.hpExp640691, ht := by decide },
  { original := ⟨52005, by norm_num⟩, p := 640691, hp := Block51968.hp640691, r := 609218, t := 609723, hrt := by decide, hc1 := Block51968.hc1640691, hpExp := Block51968.hpExp640691, ht := by decide },
  { original := ⟨52006, by norm_num⟩, p := 640727, hp := Block51968.hp640727, r := 625477, t := 219573, hrt := by decide, hc1 := Block51968.hc1640727, hpExp := Block51968.hpExp640727, ht := by decide },
  { original := ⟨52007, by norm_num⟩, p := 640733, hp := Block51968.hp640733, r := 129275, t := 184611, hrt := by decide, hc1 := Block51968.hc1640733, hpExp := Block51968.hpExp640733, ht := by decide },
  { original := ⟨52008, by norm_num⟩, p := 640733, hp := Block51968.hp640733, r := 269329, t := 22249, hrt := by decide, hc1 := Block51968.hc1640733, hpExp := Block51968.hpExp640733, ht := by decide },
  { original := ⟨52009, by norm_num⟩, p := 640733, hp := Block51968.hp640733, r := 618940, t := 433873, hrt := by decide, hc1 := Block51968.hc1640733, hpExp := Block51968.hpExp640733, ht := by decide },
  { original := ⟨52010, by norm_num⟩, p := 640741, hp := Block51968.hp640741, r := 147902, t := 538657, hrt := by decide, hc1 := Block51968.hc1640741, hpExp := Block51968.hpExp640741, ht := by decide },
  { original := ⟨52011, by norm_num⟩, p := 640741, hp := Block51968.hp640741, r := 569140, t := 267358, hrt := by decide, hc1 := Block51968.hc1640741, hpExp := Block51968.hpExp640741, ht := by decide },
  { original := ⟨52012, by norm_num⟩, p := 640741, hp := Block51968.hp640741, r := 576226, t := 475467, hrt := by decide, hc1 := Block51968.hc1640741, hpExp := Block51968.hpExp640741, ht := by decide },
  { original := ⟨52013, by norm_num⟩, p := 640771, hp := Block51968.hp640771, r := 546811, t := 172932, hrt := by decide, hc1 := Block51968.hc1640771, hpExp := Block51968.hpExp640771, ht := by decide },
  { original := ⟨52014, by norm_num⟩, p := 640847, hp := Block51968.hp640847, r := 144767, t := 534390, hrt := by decide, hc1 := Block51968.hc1640847, hpExp := Block51968.hpExp640847, ht := by decide },
  { original := ⟨52015, by norm_num⟩, p := 640859, hp := Block51968.hp640859, r := 212941, t := 565077, hrt := by decide, hc1 := Block51968.hc1640859, hpExp := Block51968.hpExp640859, ht := by decide },
  { original := ⟨52016, by norm_num⟩, p := 640873, hp := Block51968.hp640873, r := 29067, t := 466553, hrt := by decide, hc1 := Block51968.hc1640873, hpExp := Block51968.hpExp640873, ht := by decide },
  { original := ⟨52017, by norm_num⟩, p := 640907, hp := Block51968.hp640907, r := 257065, t := 302369, hrt := by decide, hc1 := Block51968.hc1640907, hpExp := Block51968.hpExp640907, ht := by decide },
  { original := ⟨52018, by norm_num⟩, p := 640907, hp := Block51968.hp640907, r := 367817, t := 374923, hrt := by decide, hc1 := Block51968.hc1640907, hpExp := Block51968.hpExp640907, ht := by decide },
  { original := ⟨52019, by norm_num⟩, p := 640907, hp := Block51968.hp640907, r := 451328, t := 604522, hrt := by decide, hc1 := Block51968.hc1640907, hpExp := Block51968.hpExp640907, ht := by decide },
  { original := ⟨52020, by norm_num⟩, p := 640919, hp := Block51968.hp640919, r := 441234, t := 261455, hrt := by decide, hc1 := Block51968.hc1640919, hpExp := Block51968.hpExp640919, ht := by decide },
  { original := ⟨52021, by norm_num⟩, p := 640933, hp := Block51968.hp640933, r := 47421, t := 222836, hrt := by decide, hc1 := Block51968.hc1640933, hpExp := Block51968.hpExp640933, ht := by decide },
  { original := ⟨52022, by norm_num⟩, p := 640943, hp := Block51968.hp640943, r := 175743, t := 225966, hrt := by decide, hc1 := Block51968.hc1640943, hpExp := Block51968.hpExp640943, ht := by decide },
  { original := ⟨52023, by norm_num⟩, p := 640949, hp := Block51968.hp640949, r := 28672, t := 257451, hrt := by decide, hc1 := Block51968.hc1640949, hpExp := Block51968.hpExp640949, ht := by decide },
  { original := ⟨52024, by norm_num⟩, p := 640957, hp := Block51968.hp640957, r := 428629, t := 84552, hrt := by decide, hc1 := Block51968.hc1640957, hpExp := Block51968.hpExp640957, ht := by decide },
  { original := ⟨52025, by norm_num⟩, p := 641051, hp := Block51968.hp641051, r := 11011, t := 30049, hrt := by decide, hc1 := Block51968.hc1641051, hpExp := Block51968.hpExp641051, ht := by decide },
  { original := ⟨52026, by norm_num⟩, p := 641057, hp := Block51968.hp641057, r := 393118, t := 389050, hrt := by decide, hc1 := Block51968.hc1641057, hpExp := Block51968.hpExp641057, ht := by decide },
  { original := ⟨52027, by norm_num⟩, p := 641077, hp := Block51968.hp641077, r := 490448, t := 512405, hrt := by decide, hc1 := Block51968.hc1641077, hpExp := Block51968.hpExp641077, ht := by decide },
  { original := ⟨52028, by norm_num⟩, p := 641089, hp := Block51968.hp641089, r := 543813, t := 190011, hrt := by decide, hc1 := Block51968.hc1641089, hpExp := Block51968.hpExp641089, ht := by decide },
  { original := ⟨52029, by norm_num⟩, p := 641143, hp := Block51968.hp641143, r := 116552, t := 297698, hrt := by decide, hc1 := Block51968.hc1641143, hpExp := Block51968.hpExp641143, ht := by decide },
  { original := ⟨52030, by norm_num⟩, p := 641197, hp := Block51968.hp641197, r := 634879, t := 133921, hrt := by decide, hc1 := Block51968.hc1641197, hpExp := Block51968.hpExp641197, ht := by decide },
  { original := ⟨52031, by norm_num⟩, p := 641203, hp := Block51968.hp641203, r := 125490, t := 442370, hrt := by decide, hc1 := Block51968.hc1641203, hpExp := Block51968.hpExp641203, ht := by decide },
  { original := ⟨52032, by norm_num⟩, p := 641213, hp := Block51968.hp641213, r := 169867, t := 478300, hrt := by decide, hc1 := Block51968.hc1641213, hpExp := Block51968.hpExp641213, ht := by decide },
  { original := ⟨52033, by norm_num⟩, p := 641227, hp := Block51968.hp641227, r := 170977, t := 595526, hrt := by decide, hc1 := Block51968.hc1641227, hpExp := Block51968.hpExp641227, ht := by decide },
  { original := ⟨52034, by norm_num⟩, p := 641239, hp := Block51968.hp641239, r := 620075, t := 155813, hrt := by decide, hc1 := Block51968.hc1641239, hpExp := Block51968.hpExp641239, ht := by decide },
  { original := ⟨52035, by norm_num⟩, p := 641261, hp := Block51968.hp641261, r := 544744, t := 10465, hrt := by decide, hc1 := Block51968.hc1641261, hpExp := Block51968.hpExp641261, ht := by decide },
  { original := ⟨52036, by norm_num⟩, p := 641287, hp := Block51968.hp641287, r := 546136, t := 313445, hrt := by decide, hc1 := Block51968.hc1641287, hpExp := Block51968.hpExp641287, ht := by decide },
  { original := ⟨52037, by norm_num⟩, p := 641287, hp := Block51968.hp641287, r := 589352, t := 78442, hrt := by decide, hc1 := Block51968.hc1641287, hpExp := Block51968.hpExp641287, ht := by decide },
  { original := ⟨52038, by norm_num⟩, p := 641287, hp := Block51968.hp641287, r := 603881, t := 249400, hrt := by decide, hc1 := Block51968.hc1641287, hpExp := Block51968.hpExp641287, ht := by decide },
  { original := ⟨52039, by norm_num⟩, p := 641317, hp := Block51968.hp641317, r := 545678, t := 528553, hrt := by decide, hc1 := Block51968.hc1641317, hpExp := Block51968.hpExp641317, ht := by decide },
  { original := ⟨52040, by norm_num⟩, p := 641371, hp := Block51968.hp641371, r := 86278, t := 165948, hrt := by decide, hc1 := Block51968.hc1641371, hpExp := Block51968.hpExp641371, ht := by decide },
  { original := ⟨52041, by norm_num⟩, p := 641387, hp := Block51968.hp641387, r := 53259, t := 459784, hrt := by decide, hc1 := Block51968.hc1641387, hpExp := Block51968.hpExp641387, ht := by decide },
  { original := ⟨52042, by norm_num⟩, p := 641411, hp := Block51968.hp641411, r := 321810, t := 29184, hrt := by decide, hc1 := Block51968.hc1641411, hpExp := Block51968.hpExp641411, ht := by decide },
  { original := ⟨52043, by norm_num⟩, p := 641419, hp := Block51968.hp641419, r := 582641, t := 127446, hrt := by decide, hc1 := Block51968.hc1641419, hpExp := Block51968.hpExp641419, ht := by decide },
  { original := ⟨52044, by norm_num⟩, p := 641437, hp := Block51968.hp641437, r := 346109, t := 357613, hrt := by decide, hc1 := Block51968.hc1641437, hpExp := Block51968.hpExp641437, ht := by decide },
  { original := ⟨52045, by norm_num⟩, p := 641453, hp := Block51968.hp641453, r := 527673, t := 178016, hrt := by decide, hc1 := Block51968.hc1641453, hpExp := Block51968.hpExp641453, ht := by decide },
  { original := ⟨52046, by norm_num⟩, p := 641467, hp := Block51968.hp641467, r := 529395, t := 630522, hrt := by decide, hc1 := Block51968.hc1641467, hpExp := Block51968.hpExp641467, ht := by decide },
  { original := ⟨52047, by norm_num⟩, p := 641471, hp := Block51968.hp641471, r := 110050, t := 287112, hrt := by decide, hc1 := Block51968.hc1641471, hpExp := Block51968.hpExp641471, ht := by decide },
  { original := ⟨52048, by norm_num⟩, p := 641519, hp := Block51968.hp641519, r := 147078, t := 179074, hrt := by decide, hc1 := Block51968.hc1641519, hpExp := Block51968.hpExp641519, ht := by decide },
  { original := ⟨52049, by norm_num⟩, p := 641519, hp := Block51968.hp641519, r := 274732, t := 522627, hrt := by decide, hc1 := Block51968.hc1641519, hpExp := Block51968.hpExp641519, ht := by decide },
  { original := ⟨52050, by norm_num⟩, p := 641519, hp := Block51968.hp641519, r := 628063, t := 581337, hrt := by decide, hc1 := Block51968.hc1641519, hpExp := Block51968.hpExp641519, ht := by decide },
  { original := ⟨52051, by norm_num⟩, p := 641549, hp := Block51968.hp641549, r := 283688, t := 614511, hrt := by decide, hc1 := Block51968.hc1641549, hpExp := Block51968.hpExp641549, ht := by decide },
  { original := ⟨52052, by norm_num⟩, p := 641551, hp := Block51968.hp641551, r := 497610, t := 148067, hrt := by decide, hc1 := Block51968.hc1641551, hpExp := Block51968.hpExp641551, ht := by decide },
  { original := ⟨52053, by norm_num⟩, p := 641579, hp := Block51968.hp641579, r := 48858, t := 522662, hrt := by decide, hc1 := Block51968.hc1641579, hpExp := Block51968.hpExp641579, ht := by decide },
  { original := ⟨52054, by norm_num⟩, p := 641581, hp := Block51968.hp641581, r := 577543, t := 483427, hrt := by decide, hc1 := Block51968.hc1641581, hpExp := Block51968.hpExp641581, ht := by decide },
  { original := ⟨52055, by norm_num⟩, p := 641623, hp := Block51968.hp641623, r := 124459, t := 14719, hrt := by decide, hc1 := Block51968.hc1641623, hpExp := Block51968.hpExp641623, ht := by decide },
  { original := ⟨52056, by norm_num⟩, p := 641623, hp := Block51968.hp641623, r := 228052, t := 10774, hrt := by decide, hc1 := Block51968.hc1641623, hpExp := Block51968.hpExp641623, ht := by decide },
  { original := ⟨52057, by norm_num⟩, p := 641623, hp := Block51968.hp641623, r := 529505, t := 616130, hrt := by decide, hc1 := Block51968.hc1641623, hpExp := Block51968.hpExp641623, ht := by decide },
  { original := ⟨52058, by norm_num⟩, p := 641633, hp := Block51968.hp641633, r := 281642, t := 392246, hrt := by decide, hc1 := Block51968.hc1641633, hpExp := Block51968.hpExp641633, ht := by decide },
  { original := ⟨52059, by norm_num⟩, p := 641701, hp := Block51968.hp641701, r := 638052, t := 147272, hrt := by decide, hc1 := Block51968.hc1641701, hpExp := Block51968.hpExp641701, ht := by decide },
  { original := ⟨52060, by norm_num⟩, p := 641713, hp := Block51968.hp641713, r := 71235, t := 420151, hrt := by decide, hc1 := Block51968.hc1641713, hpExp := Block51968.hpExp641713, ht := by decide },
  { original := ⟨52061, by norm_num⟩, p := 641747, hp := Block51968.hp641747, r := 173672, t := 18834, hrt := by decide, hc1 := Block51968.hc1641747, hpExp := Block51968.hpExp641747, ht := by decide },
  { original := ⟨52062, by norm_num⟩, p := 641761, hp := Block51968.hp641761, r := 448214, t := 233656, hrt := by decide, hc1 := Block51968.hc1641761, hpExp := Block51968.hpExp641761, ht := by decide },
  { original := ⟨52063, by norm_num⟩, p := 641791, hp := Block51968.hp641791, r := 22389, t := 320360, hrt := by decide, hc1 := Block51968.hc1641791, hpExp := Block51968.hpExp641791, ht := by decide },
  { original := ⟨52064, by norm_num⟩, p := 641791, hp := Block51968.hp641791, r := 261150, t := 240017, hrt := by decide, hc1 := Block51968.hc1641791, hpExp := Block51968.hpExp641791, ht := by decide },
  { original := ⟨52065, by norm_num⟩, p := 641791, hp := Block51968.hp641791, r := 352526, t := 81414, hrt := by decide, hc1 := Block51968.hc1641791, hpExp := Block51968.hpExp641791, ht := by decide },
  { original := ⟨52066, by norm_num⟩, p := 641803, hp := Block51968.hp641803, r := 593187, t := 601149, hrt := by decide, hc1 := Block51968.hc1641803, hpExp := Block51968.hpExp641803, ht := by decide },
  { original := ⟨52067, by norm_num⟩, p := 641813, hp := Block51968.hp641813, r := 199175, t := 341536, hrt := by decide, hc1 := Block51968.hc1641813, hpExp := Block51968.hpExp641813, ht := by decide },
  { original := ⟨52068, by norm_num⟩, p := 641813, hp := Block51968.hp641813, r := 358069, t := 532460, hrt := by decide, hc1 := Block51968.hc1641813, hpExp := Block51968.hpExp641813, ht := by decide },
  { original := ⟨52069, by norm_num⟩, p := 641813, hp := Block51968.hp641813, r := 595234, t := 409630, hrt := by decide, hc1 := Block51968.hc1641813, hpExp := Block51968.hpExp641813, ht := by decide },
  { original := ⟨52070, by norm_num⟩, p := 641819, hp := Block51968.hp641819, r := 71199, t := 560509, hrt := by decide, hc1 := Block51968.hc1641819, hpExp := Block51968.hpExp641819, ht := by decide },
  { original := ⟨52071, by norm_num⟩, p := 641819, hp := Block51968.hp641819, r := 210410, t := 66413, hrt := by decide, hc1 := Block51968.hc1641819, hpExp := Block51968.hpExp641819, ht := by decide },
  { original := ⟨52072, by norm_num⟩, p := 641819, hp := Block51968.hp641819, r := 326915, t := 14897, hrt := by decide, hc1 := Block51968.hc1641819, hpExp := Block51968.hpExp641819, ht := by decide },
  { original := ⟨52073, by norm_num⟩, p := 641827, hp := Block51968.hp641827, r := 153312, t := 486726, hrt := by decide, hc1 := Block51968.hc1641827, hpExp := Block51968.hpExp641827, ht := by decide },
  { original := ⟨52074, by norm_num⟩, p := 641827, hp := Block51968.hp641827, r := 567019, t := 576366, hrt := by decide, hc1 := Block51968.hc1641827, hpExp := Block51968.hpExp641827, ht := by decide },
  { original := ⟨52075, by norm_num⟩, p := 641827, hp := Block51968.hp641827, r := 578911, t := 220562, hrt := by decide, hc1 := Block51968.hc1641827, hpExp := Block51968.hpExp641827, ht := by decide },
  { original := ⟨52076, by norm_num⟩, p := 641843, hp := Block51968.hp641843, r := 228254, t := 136629, hrt := by decide, hc1 := Block51968.hc1641843, hpExp := Block51968.hpExp641843, ht := by decide },
  { original := ⟨52077, by norm_num⟩, p := 641881, hp := Block51968.hp641881, r := 165769, t := 238795, hrt := by decide, hc1 := Block51968.hc1641881, hpExp := Block51968.hpExp641881, ht := by decide },
  { original := ⟨52078, by norm_num⟩, p := 641891, hp := Block51968.hp641891, r := 12655, t := 200304, hrt := by decide, hc1 := Block51968.hc1641891, hpExp := Block51968.hpExp641891, ht := by decide },
  { original := ⟨52079, by norm_num⟩, p := 641897, hp := Block51968.hp641897, r := 583935, t := 202981, hrt := by decide, hc1 := Block51968.hc1641897, hpExp := Block51968.hpExp641897, ht := by decide },
  { original := ⟨52080, by norm_num⟩, p := 641909, hp := Block51968.hp641909, r := 187739, t := 532256, hrt := by decide, hc1 := Block51968.hc1641909, hpExp := Block51968.hpExp641909, ht := by decide },
  { original := ⟨52081, by norm_num⟩, p := 641909, hp := Block51968.hp641909, r := 454628, t := 354482, hrt := by decide, hc1 := Block51968.hc1641909, hpExp := Block51968.hpExp641909, ht := by decide },
  { original := ⟨52082, by norm_num⟩, p := 641909, hp := Block51968.hp641909, r := 569845, t := 397080, hrt := by decide, hc1 := Block51968.hc1641909, hpExp := Block51968.hpExp641909, ht := by decide },
  { original := ⟨52083, by norm_num⟩, p := 641923, hp := Block51968.hp641923, r := 279385, t := 143057, hrt := by decide, hc1 := Block51968.hc1641923, hpExp := Block51968.hpExp641923, ht := by decide },
  { original := ⟨52084, by norm_num⟩, p := 641929, hp := Block51968.hp641929, r := 569147, t := 125263, hrt := by decide, hc1 := Block51968.hc1641929, hpExp := Block51968.hpExp641929, ht := by decide },
  { original := ⟨52085, by norm_num⟩, p := 641959, hp := Block51968.hp641959, r := 233626, t := 293963, hrt := by decide, hc1 := Block51968.hc1641959, hpExp := Block51968.hpExp641959, ht := by decide },
  { original := ⟨52086, by norm_num⟩, p := 641959, hp := Block51968.hp641959, r := 523090, t := 143395, hrt := by decide, hc1 := Block51968.hc1641959, hpExp := Block51968.hpExp641959, ht := by decide },
  { original := ⟨52087, by norm_num⟩, p := 641959, hp := Block51968.hp641959, r := 609256, t := 204601, hrt := by decide, hc1 := Block51968.hc1641959, hpExp := Block51968.hpExp641959, ht := by decide },
  { original := ⟨52088, by norm_num⟩, p := 641969, hp := Block51968.hp641969, r := 622885, t := 477509, hrt := by decide, hc1 := Block51968.hc1641969, hpExp := Block51968.hpExp641969, ht := by decide },
  { original := ⟨52089, by norm_num⟩, p := 642011, hp := Block51968.hp642011, r := 224750, t := 195178, hrt := by decide, hc1 := Block51968.hc1642011, hpExp := Block51968.hpExp642011, ht := by decide },
  { original := ⟨52090, by norm_num⟩, p := 642071, hp := Block51968.hp642071, r := 384936, t := 499641, hrt := by decide, hc1 := Block51968.hc1642071, hpExp := Block51968.hpExp642071, ht := by decide },
  { original := ⟨52091, by norm_num⟩, p := 642077, hp := Block51968.hp642077, r := 293614, t := 554631, hrt := by decide, hc1 := Block51968.hc1642077, hpExp := Block51968.hpExp642077, ht := by decide },
  { original := ⟨52092, by norm_num⟩, p := 642077, hp := Block51968.hp642077, r := 514302, t := 175095, hrt := by decide, hc1 := Block51968.hc1642077, hpExp := Block51968.hpExp642077, ht := by decide },
  { original := ⟨52093, by norm_num⟩, p := 642077, hp := Block51968.hp642077, r := 601196, t := 554428, hrt := by decide, hc1 := Block51968.hc1642077, hpExp := Block51968.hpExp642077, ht := by decide },
  { original := ⟨52094, by norm_num⟩, p := 642121, hp := Block51968.hp642121, r := 590844, t := 464346, hrt := by decide, hc1 := Block51968.hc1642121, hpExp := Block51968.hpExp642121, ht := by decide },
  { original := ⟨52095, by norm_num⟩, p := 642149, hp := Block51968.hp642149, r := 77160, t := 611358, hrt := by decide, hc1 := Block51968.hc1642149, hpExp := Block51968.hpExp642149, ht := by decide },
  { original := ⟨52096, by norm_num⟩, p := 642151, hp := Block51968.hp642151, r := 532562, t := 410936, hrt := by decide, hc1 := Block51968.hc1642151, hpExp := Block51968.hpExp642151, ht := by decide },
  { original := ⟨52097, by norm_num⟩, p := 642197, hp := Block51968.hp642197, r := 159496, t := 98178, hrt := by decide, hc1 := Block51968.hc1642197, hpExp := Block51968.hpExp642197, ht := by decide },
  { original := ⟨52098, by norm_num⟩, p := 642199, hp := Block51968.hp642199, r := 305641, t := 316097, hrt := by decide, hc1 := Block51968.hc1642199, hpExp := Block51968.hpExp642199, ht := by decide },
  { original := ⟨52099, by norm_num⟩, p := 642199, hp := Block51968.hp642199, r := 453891, t := 209321, hrt := by decide, hc1 := Block51968.hc1642199, hpExp := Block51968.hpExp642199, ht := by decide },
  { original := ⟨52100, by norm_num⟩, p := 642199, hp := Block51968.hp642199, r := 469400, t := 116781, hrt := by decide, hc1 := Block51968.hc1642199, hpExp := Block51968.hpExp642199, ht := by decide },
  { original := ⟨52101, by norm_num⟩, p := 642211, hp := Block51968.hp642211, r := 438658, t := 31296, hrt := by decide, hc1 := Block51968.hc1642211, hpExp := Block51968.hpExp642211, ht := by decide },
  { original := ⟨52102, by norm_num⟩, p := 642217, hp := Block51968.hp642217, r := 528888, t := 36895, hrt := by decide, hc1 := Block51968.hc1642217, hpExp := Block51968.hpExp642217, ht := by decide },
  { original := ⟨52103, by norm_num⟩, p := 642223, hp := Block51968.hp642223, r := 4900, t := 177789, hrt := by decide, hc1 := Block51968.hc1642223, hpExp := Block51968.hpExp642223, ht := by decide },
  { original := ⟨52104, by norm_num⟩, p := 642223, hp := Block51968.hp642223, r := 455722, t := 93488, hrt := by decide, hc1 := Block51968.hc1642223, hpExp := Block51968.hpExp642223, ht := by decide },
  { original := ⟨52105, by norm_num⟩, p := 642223, hp := Block51968.hp642223, r := 578958, t := 370946, hrt := by decide, hc1 := Block51968.hc1642223, hpExp := Block51968.hpExp642223, ht := by decide },
  { original := ⟨52106, by norm_num⟩, p := 642233, hp := Block51968.hp642233, r := 498949, t := 586280, hrt := by decide, hc1 := Block51968.hc1642233, hpExp := Block51968.hpExp642233, ht := by decide },
  { original := ⟨52107, by norm_num⟩, p := 642247, hp := Block51968.hp642247, r := 562255, t := 306858, hrt := by decide, hc1 := Block51968.hc1642247, hpExp := Block51968.hpExp642247, ht := by decide },
  { original := ⟨52108, by norm_num⟩, p := 642253, hp := Block51968.hp642253, r := 87731, t := 220783, hrt := by decide, hc1 := Block51968.hc1642253, hpExp := Block51968.hpExp642253, ht := by decide },
  { original := ⟨52109, by norm_num⟩, p := 642281, hp := Block51968.hp642281, r := 152178, t := 377176, hrt := by decide, hc1 := Block51968.hc1642281, hpExp := Block51968.hpExp642281, ht := by decide },
  { original := ⟨52110, by norm_num⟩, p := 642359, hp := Block51968.hp642359, r := 296017, t := 396623, hrt := by decide, hc1 := Block51968.hc1642359, hpExp := Block51968.hpExp642359, ht := by decide },
  { original := ⟨52111, by norm_num⟩, p := 642361, hp := Block51968.hp642361, r := 338455, t := 565787, hrt := by decide, hc1 := Block51968.hc1642361, hpExp := Block51968.hpExp642361, ht := by decide },
  { original := ⟨52112, by norm_num⟩, p := 642373, hp := Block51968.hp642373, r := 545543, t := 533385, hrt := by decide, hc1 := Block51968.hc1642373, hpExp := Block51968.hpExp642373, ht := by decide },
  { original := ⟨52113, by norm_num⟩, p := 642403, hp := Block51968.hp642403, r := 251048, t := 586658, hrt := by decide, hc1 := Block51968.hc1642403, hpExp := Block51968.hpExp642403, ht := by decide },
  { original := ⟨52114, by norm_num⟩, p := 642407, hp := Block51968.hp642407, r := 428738, t := 244733, hrt := by decide, hc1 := Block51968.hc1642407, hpExp := Block51968.hpExp642407, ht := by decide },
  { original := ⟨52115, by norm_num⟩, p := 642419, hp := Block51968.hp642419, r := 612322, t := 93030, hrt := by decide, hc1 := Block51968.hc1642419, hpExp := Block51968.hpExp642419, ht := by decide },
  { original := ⟨52116, by norm_num⟩, p := 642427, hp := Block51968.hp642427, r := 253269, t := 601557, hrt := by decide, hc1 := Block51968.hc1642427, hpExp := Block51968.hpExp642427, ht := by decide },
  { original := ⟨52117, by norm_num⟩, p := 642487, hp := Block51968.hp642487, r := 229698, t := 560348, hrt := by decide, hc1 := Block51968.hc1642487, hpExp := Block51968.hpExp642487, ht := by decide },
  { original := ⟨52118, by norm_num⟩, p := 642487, hp := Block51968.hp642487, r := 379226, t := 459498, hrt := by decide, hc1 := Block51968.hc1642487, hpExp := Block51968.hpExp642487, ht := by decide },
  { original := ⟨52119, by norm_num⟩, p := 642487, hp := Block51968.hp642487, r := 473553, t := 265128, hrt := by decide, hc1 := Block51968.hc1642487, hpExp := Block51968.hpExp642487, ht := by decide },
  { original := ⟨52120, by norm_num⟩, p := 642527, hp := Block51968.hp642527, r := 577536, t := 500611, hrt := by decide, hc1 := Block51968.hc1642527, hpExp := Block51968.hpExp642527, ht := by decide },
  { original := ⟨52121, by norm_num⟩, p := 642529, hp := Block51968.hp642529, r := 335425, t := 68739, hrt := by decide, hc1 := Block51968.hc1642529, hpExp := Block51968.hpExp642529, ht := by decide },
  { original := ⟨52122, by norm_num⟩, p := 642581, hp := Block51968.hp642581, r := 23457, t := 339699, hrt := by decide, hc1 := Block51968.hc1642581, hpExp := Block51968.hpExp642581, ht := by decide },
  { original := ⟨52123, by norm_num⟩, p := 642581, hp := Block51968.hp642581, r := 333315, t := 609104, hrt := by decide, hc1 := Block51968.hc1642581, hpExp := Block51968.hpExp642581, ht := by decide },
  { original := ⟨52124, by norm_num⟩, p := 642581, hp := Block51968.hp642581, r := 423499, t := 336359, hrt := by decide, hc1 := Block51968.hc1642581, hpExp := Block51968.hpExp642581, ht := by decide },
  { original := ⟨52125, by norm_num⟩, p := 642613, hp := Block51968.hp642613, r := 368799, t := 442495, hrt := by decide, hc1 := Block51968.hc1642613, hpExp := Block51968.hpExp642613, ht := by decide },
  { original := ⟨52126, by norm_num⟩, p := 642623, hp := Block51968.hp642623, r := 396646, t := 409978, hrt := by decide, hc1 := Block51968.hc1642623, hpExp := Block51968.hpExp642623, ht := by decide },
  { original := ⟨52127, by norm_num⟩, p := 642673, hp := Block51968.hp642673, r := 509726, t := 586543, hrt := by decide, hc1 := Block51968.hc1642673, hpExp := Block51968.hpExp642673, ht := by decide },
  { original := ⟨52128, by norm_num⟩, p := 642701, hp := Block51968.hp642701, r := 9130, t := 131094, hrt := by decide, hc1 := Block51968.hc1642701, hpExp := Block51968.hpExp642701, ht := by decide },
  { original := ⟨52129, by norm_num⟩, p := 642701, hp := Block51968.hp642701, r := 160276, t := 353806, hrt := by decide, hc1 := Block51968.hc1642701, hpExp := Block51968.hpExp642701, ht := by decide },
  { original := ⟨52130, by norm_num⟩, p := 642701, hp := Block51968.hp642701, r := 385030, t := 157801, hrt := by decide, hc1 := Block51968.hc1642701, hpExp := Block51968.hpExp642701, ht := by decide },
  { original := ⟨52131, by norm_num⟩, p := 642737, hp := Block51968.hp642737, r := 124106, t := 203877, hrt := by decide, hc1 := Block51968.hc1642737, hpExp := Block51968.hpExp642737, ht := by decide },
  { original := ⟨52132, by norm_num⟩, p := 642737, hp := Block51968.hp642737, r := 410768, t := 178440, hrt := by decide, hc1 := Block51968.hc1642737, hpExp := Block51968.hpExp642737, ht := by decide },
  { original := ⟨52133, by norm_num⟩, p := 642737, hp := Block51968.hp642737, r := 538819, t := 260420, hrt := by decide, hc1 := Block51968.hc1642737, hpExp := Block51968.hpExp642737, ht := by decide },
  { original := ⟨52134, by norm_num⟩, p := 642739, hp := Block51968.hp642739, r := 597313, t := 114830, hrt := by decide, hc1 := Block51968.hc1642739, hpExp := Block51968.hpExp642739, ht := by decide },
  { original := ⟨52135, by norm_num⟩, p := 642779, hp := Block51968.hp642779, r := 254556, t := 151268, hrt := by decide, hc1 := Block51968.hc1642779, hpExp := Block51968.hpExp642779, ht := by decide },
  { original := ⟨52136, by norm_num⟩, p := 642797, hp := Block51968.hp642797, r := 323933, t := 515873, hrt := by decide, hc1 := Block51968.hc1642797, hpExp := Block51968.hpExp642797, ht := by decide },
  { original := ⟨52137, by norm_num⟩, p := 642799, hp := Block51968.hp642799, r := 443149, t := 203244, hrt := by decide, hc1 := Block51968.hc1642799, hpExp := Block51968.hpExp642799, ht := by decide },
  { original := ⟨52138, by norm_num⟩, p := 642809, hp := Block51968.hp642809, r := 41635, t := 32086, hrt := by decide, hc1 := Block51968.hc1642809, hpExp := Block51968.hpExp642809, ht := by decide },
  { original := ⟨52139, by norm_num⟩, p := 642853, hp := Block51968.hp642853, r := 336377, t := 312168, hrt := by decide, hc1 := Block51968.hc1642853, hpExp := Block51968.hpExp642853, ht := by decide },
  { original := ⟨52140, by norm_num⟩, p := 642869, hp := Block51968.hp642869, r := 524025, t := 512647, hrt := by decide, hc1 := Block51968.hc1642869, hpExp := Block51968.hpExp642869, ht := by decide },
  { original := ⟨52141, by norm_num⟩, p := 642871, hp := Block51968.hp642871, r := 450933, t := 314126, hrt := by decide, hc1 := Block51968.hc1642871, hpExp := Block51968.hpExp642871, ht := by decide },
  { original := ⟨52142, by norm_num⟩, p := 642881, hp := Block51968.hp642881, r := 554375, t := 478858, hrt := by decide, hc1 := Block51968.hc1642881, hpExp := Block51968.hpExp642881, ht := by decide },
  { original := ⟨52143, by norm_num⟩, p := 642899, hp := Block51968.hp642899, r := 26768, t := 534693, hrt := by decide, hc1 := Block51968.hc1642899, hpExp := Block51968.hpExp642899, ht := by decide },
  { original := ⟨52144, by norm_num⟩, p := 642907, hp := Block51968.hp642907, r := 567484, t := 106258, hrt := by decide, hc1 := Block51968.hc1642907, hpExp := Block51968.hpExp642907, ht := by decide },
  { original := ⟨52145, by norm_num⟩, p := 642931, hp := Block51968.hp642931, r := 182699, t := 542379, hrt := by decide, hc1 := Block51968.hc1642931, hpExp := Block51968.hpExp642931, ht := by decide },
  { original := ⟨52146, by norm_num⟩, p := 642947, hp := Block51968.hp642947, r := 138750, t := 452171, hrt := by decide, hc1 := Block51968.hc1642947, hpExp := Block51968.hpExp642947, ht := by decide },
  { original := ⟨52147, by norm_num⟩, p := 642953, hp := Block51968.hp642953, r := 626743, t := 532962, hrt := by decide, hc1 := Block51968.hc1642953, hpExp := Block51968.hpExp642953, ht := by decide },
  { original := ⟨52148, by norm_num⟩, p := 642997, hp := Block51968.hp642997, r := 249868, t := 196899, hrt := by decide, hc1 := Block51968.hc1642997, hpExp := Block51968.hpExp642997, ht := by decide },
  { original := ⟨52149, by norm_num⟩, p := 642997, hp := Block51968.hp642997, r := 291348, t := 2134, hrt := by decide, hc1 := Block51968.hc1642997, hpExp := Block51968.hpExp642997, ht := by decide },
  { original := ⟨52150, by norm_num⟩, p := 642997, hp := Block51968.hp642997, r := 388549, t := 443964, hrt := by decide, hc1 := Block51968.hc1642997, hpExp := Block51968.hpExp642997, ht := by decide },
  { original := ⟨52151, by norm_num⟩, p := 643021, hp := Block51968.hp643021, r := 106551, t := 524611, hrt := by decide, hc1 := Block51968.hc1643021, hpExp := Block51968.hpExp643021, ht := by decide },
  { original := ⟨52152, by norm_num⟩, p := 643031, hp := Block51968.hp643031, r := 313701, t := 489877, hrt := by decide, hc1 := Block51968.hc1643031, hpExp := Block51968.hpExp643031, ht := by decide },
  { original := ⟨52153, by norm_num⟩, p := 643039, hp := Block51968.hp643039, r := 316448, t := 536141, hrt := by decide, hc1 := Block51968.hc1643039, hpExp := Block51968.hpExp643039, ht := by decide },
  { original := ⟨52154, by norm_num⟩, p := 643061, hp := Block51968.hp643061, r := 94305, t := 238171, hrt := by decide, hc1 := Block51968.hc1643061, hpExp := Block51968.hpExp643061, ht := by decide },
  { original := ⟨52155, by norm_num⟩, p := 643073, hp := Block51968.hp643073, r := 246318, t := 105512, hrt := by decide, hc1 := Block51968.hc1643073, hpExp := Block51968.hpExp643073, ht := by decide },
  { original := ⟨52156, by norm_num⟩, p := 643129, hp := Block51968.hp643129, r := 12394, t := 344336, hrt := by decide, hc1 := Block51968.hc1643129, hpExp := Block51968.hpExp643129, ht := by decide },
  { original := ⟨52157, by norm_num⟩, p := 643183, hp := Block51968.hp643183, r := 280892, t := 539506, hrt := by decide, hc1 := Block51968.hc1643183, hpExp := Block51968.hpExp643183, ht := by decide },
  { original := ⟨52158, by norm_num⟩, p := 643187, hp := Block51968.hp643187, r := 48355, t := 482051, hrt := by decide, hc1 := Block51968.hc1643187, hpExp := Block51968.hpExp643187, ht := by decide },
  { original := ⟨52159, by norm_num⟩, p := 643199, hp := Block51968.hp643199, r := 265241, t := 234403, hrt := by decide, hc1 := Block51968.hc1643199, hpExp := Block51968.hpExp643199, ht := by decide },
  { original := ⟨52160, by norm_num⟩, p := 643217, hp := Block51968.hp643217, r := 168249, t := 237739, hrt := by decide, hc1 := Block51968.hc1643217, hpExp := Block51968.hpExp643217, ht := by decide },
  { original := ⟨52161, by norm_num⟩, p := 643217, hp := Block51968.hp643217, r := 508586, t := 638348, hrt := by decide, hc1 := Block51968.hc1643217, hpExp := Block51968.hpExp643217, ht := by decide },
  { original := ⟨52162, by norm_num⟩, p := 643217, hp := Block51968.hp643217, r := 631430, t := 410347, hrt := by decide, hc1 := Block51968.hc1643217, hpExp := Block51968.hpExp643217, ht := by decide },
  { original := ⟨52163, by norm_num⟩, p := 643231, hp := Block51968.hp643231, r := 495635, t := 20296, hrt := by decide, hc1 := Block51968.hc1643231, hpExp := Block51968.hpExp643231, ht := by decide },
  { original := ⟨52164, by norm_num⟩, p := 643243, hp := Block51968.hp643243, r := 89566, t := 284964, hrt := by decide, hc1 := Block51968.hc1643243, hpExp := Block51968.hpExp643243, ht := by decide },
  { original := ⟨52165, by norm_num⟩, p := 643243, hp := Block51968.hp643243, r := 454979, t := 347571, hrt := by decide, hc1 := Block51968.hc1643243, hpExp := Block51968.hpExp643243, ht := by decide },
  { original := ⟨52166, by norm_num⟩, p := 643243, hp := Block51968.hp643243, r := 616934, t := 10708, hrt := by decide, hc1 := Block51968.hc1643243, hpExp := Block51968.hpExp643243, ht := by decide },
  { original := ⟨52167, by norm_num⟩, p := 643301, hp := Block51968.hp643301, r := 180128, t := 556839, hrt := by decide, hc1 := Block51968.hc1643301, hpExp := Block51968.hpExp643301, ht := by decide },
  { original := ⟨52168, by norm_num⟩, p := 643403, hp := Block51968.hp643403, r := 284631, t := 295203, hrt := by decide, hc1 := Block51968.hc1643403, hpExp := Block51968.hpExp643403, ht := by decide },
  { original := ⟨52169, by norm_num⟩, p := 643421, hp := Block51968.hp643421, r := 296641, t := 11248, hrt := by decide, hc1 := Block51968.hc1643421, hpExp := Block51968.hpExp643421, ht := by decide },
  { original := ⟨52170, by norm_num⟩, p := 643429, hp := Block51968.hp643429, r := 349648, t := 361401, hrt := by decide, hc1 := Block51968.hc1643429, hpExp := Block51968.hpExp643429, ht := by decide },
  { original := ⟨52171, by norm_num⟩, p := 643453, hp := Block51968.hp643453, r := 9982, t := 250795, hrt := by decide, hc1 := Block51968.hc1643453, hpExp := Block51968.hpExp643453, ht := by decide },
  { original := ⟨52172, by norm_num⟩, p := 643453, hp := Block51968.hp643453, r := 139494, t := 357050, hrt := by decide, hc1 := Block51968.hc1643453, hpExp := Block51968.hpExp643453, ht := by decide },
  { original := ⟨52173, by norm_num⟩, p := 643453, hp := Block51968.hp643453, r := 464471, t := 35608, hrt := by decide, hc1 := Block51968.hc1643453, hpExp := Block51968.hpExp643453, ht := by decide },
  { original := ⟨52174, by norm_num⟩, p := 643493, hp := Block51968.hp643493, r := 127927, t := 574537, hrt := by decide, hc1 := Block51968.hc1643493, hpExp := Block51968.hpExp643493, ht := by decide },
  { original := ⟨52175, by norm_num⟩, p := 643507, hp := Block51968.hp643507, r := 164731, t := 586265, hrt := by decide, hc1 := Block51968.hc1643507, hpExp := Block51968.hpExp643507, ht := by decide },
  { original := ⟨52176, by norm_num⟩, p := 643507, hp := Block51968.hp643507, r := 467327, t := 631637, hrt := by decide, hc1 := Block51968.hc1643507, hpExp := Block51968.hpExp643507, ht := by decide },
  { original := ⟨52177, by norm_num⟩, p := 643507, hp := Block51968.hp643507, r := 586522, t := 69112, hrt := by decide, hc1 := Block51968.hc1643507, hpExp := Block51968.hpExp643507, ht := by decide },
  { original := ⟨52178, by norm_num⟩, p := 643523, hp := Block51968.hp643523, r := 190229, t := 510300, hrt := by decide, hc1 := Block51968.hc1643523, hpExp := Block51968.hpExp643523, ht := by decide },
  { original := ⟨52179, by norm_num⟩, p := 643523, hp := Block51968.hp643523, r := 544919, t := 421044, hrt := by decide, hc1 := Block51968.hc1643523, hpExp := Block51968.hpExp643523, ht := by decide },
  { original := ⟨52180, by norm_num⟩, p := 643523, hp := Block51968.hp643523, r := 587677, t := 355702, hrt := by decide, hc1 := Block51968.hc1643523, hpExp := Block51968.hpExp643523, ht := by decide },
  { original := ⟨52181, by norm_num⟩, p := 643553, hp := Block51968.hp643553, r := 411398, t := 158595, hrt := by decide, hc1 := Block51968.hc1643553, hpExp := Block51968.hpExp643553, ht := by decide },
  { original := ⟨52182, by norm_num⟩, p := 643567, hp := Block51968.hp643567, r := 555577, t := 42964, hrt := by decide, hc1 := Block51968.hc1643567, hpExp := Block51968.hpExp643567, ht := by decide },
  { original := ⟨52183, by norm_num⟩, p := 643583, hp := Block51968.hp643583, r := 176338, t := 470934, hrt := by decide, hc1 := Block51968.hc1643583, hpExp := Block51968.hpExp643583, ht := by decide },
  { original := ⟨52184, by norm_num⟩, p := 643583, hp := Block51968.hp643583, r := 424669, t := 113519, hrt := by decide, hc1 := Block51968.hc1643583, hpExp := Block51968.hpExp643583, ht := by decide },
  { original := ⟨52185, by norm_num⟩, p := 643583, hp := Block51968.hp643583, r := 479001, t := 59130, hrt := by decide, hc1 := Block51968.hc1643583, hpExp := Block51968.hpExp643583, ht := by decide },
  { original := ⟨52186, by norm_num⟩, p := 643589, hp := Block51968.hp643589, r := 207198, t := 264347, hrt := by decide, hc1 := Block51968.hc1643589, hpExp := Block51968.hpExp643589, ht := by decide },
  { original := ⟨52187, by norm_num⟩, p := 643619, hp := Block51968.hp643619, r := 399715, t := 517565, hrt := by decide, hc1 := Block51968.hc1643619, hpExp := Block51968.hpExp643619, ht := by decide },
  { original := ⟨52188, by norm_num⟩, p := 643633, hp := Block51968.hp643633, r := 170367, t := 412589, hrt := by decide, hc1 := Block51968.hc1643633, hpExp := Block51968.hpExp643633, ht := by decide },
  { original := ⟨52189, by norm_num⟩, p := 643633, hp := Block51968.hp643633, r := 198310, t := 77768, hrt := by decide, hc1 := Block51968.hc1643633, hpExp := Block51968.hpExp643633, ht := by decide },
  { original := ⟨52190, by norm_num⟩, p := 643633, hp := Block51968.hp643633, r := 481552, t := 153276, hrt := by decide, hc1 := Block51968.hc1643633, hpExp := Block51968.hpExp643633, ht := by decide },
  { original := ⟨52191, by norm_num⟩, p := 643639, hp := Block51968.hp643639, r := 164897, t := 383546, hrt := by decide, hc1 := Block51968.hc1643639, hpExp := Block51968.hpExp643639, ht := by decide },
  { original := ⟨52192, by norm_num⟩, p := 643651, hp := Block51968.hp643651, r := 599666, t := 402069, hrt := by decide, hc1 := Block51968.hc1643651, hpExp := Block51968.hpExp643651, ht := by decide },
  { original := ⟨52193, by norm_num⟩, p := 643661, hp := Block51968.hp643661, r := 16010, t := 188145, hrt := by decide, hc1 := Block51968.hc1643661, hpExp := Block51968.hpExp643661, ht := by decide },
  { original := ⟨52194, by norm_num⟩, p := 643681, hp := Block51968.hp643681, r := 337396, t := 362173, hrt := by decide, hc1 := Block51968.hc1643681, hpExp := Block51968.hpExp643681, ht := by decide },
  { original := ⟨52195, by norm_num⟩, p := 643691, hp := Block51968.hp643691, r := 588757, t := 635836, hrt := by decide, hc1 := Block51968.hc1643691, hpExp := Block51968.hpExp643691, ht := by decide },
  { original := ⟨52196, by norm_num⟩, p := 643693, hp := Block51968.hp643693, r := 520503, t := 108810, hrt := by decide, hc1 := Block51968.hc1643693, hpExp := Block51968.hpExp643693, ht := by decide },
  { original := ⟨52197, by norm_num⟩, p := 643723, hp := Block51968.hp643723, r := 181447, t := 563195, hrt := by decide, hc1 := Block51968.hc1643723, hpExp := Block51968.hpExp643723, ht := by decide },
  { original := ⟨52198, by norm_num⟩, p := 643723, hp := Block51968.hp643723, r := 242110, t := 637393, hrt := by decide, hc1 := Block51968.hc1643723, hpExp := Block51968.hpExp643723, ht := by decide },
  { original := ⟨52199, by norm_num⟩, p := 643723, hp := Block51968.hp643723, r := 307888, t := 86858, hrt := by decide, hc1 := Block51968.hc1643723, hpExp := Block51968.hpExp643723, ht := by decide },
  { original := ⟨52200, by norm_num⟩, p := 643729, hp := Block51968.hp643729, r := 36444, t := 635493, hrt := by decide, hc1 := Block51968.hc1643729, hpExp := Block51968.hpExp643729, ht := by decide },
  { original := ⟨52201, by norm_num⟩, p := 643751, hp := Block51968.hp643751, r := 322026, t := 210964, hrt := by decide, hc1 := Block51968.hc1643751, hpExp := Block51968.hpExp643751, ht := by decide },
  { original := ⟨52202, by norm_num⟩, p := 643781, hp := Block51968.hp643781, r := 56807, t := 13576, hrt := by decide, hc1 := Block51968.hc1643781, hpExp := Block51968.hpExp643781, ht := by decide },
  { original := ⟨52203, by norm_num⟩, p := 643781, hp := Block51968.hp643781, r := 157628, t := 554483, hrt := by decide, hc1 := Block51968.hc1643781, hpExp := Block51968.hpExp643781, ht := by decide },
  { original := ⟨52204, by norm_num⟩, p := 643781, hp := Block51968.hp643781, r := 321753, t := 75722, hrt := by decide, hc1 := Block51968.hc1643781, hpExp := Block51968.hpExp643781, ht := by decide },
  { original := ⟨52205, by norm_num⟩, p := 643849, hp := Block51968.hp643849, r := 40745, t := 601640, hrt := by decide, hc1 := Block51968.hc1643849, hpExp := Block51968.hpExp643849, ht := by decide },
  { original := ⟨52206, by norm_num⟩, p := 643859, hp := Block51968.hp643859, r := 369915, t := 45844, hrt := by decide, hc1 := Block51968.hc1643859, hpExp := Block51968.hpExp643859, ht := by decide },
  { original := ⟨52207, by norm_num⟩, p := 643879, hp := Block51968.hp643879, r := 131707, t := 530738, hrt := by decide, hc1 := Block51968.hc1643879, hpExp := Block51968.hpExp643879, ht := by decide },
  { original := ⟨52208, by norm_num⟩, p := 643879, hp := Block51968.hp643879, r := 598801, t := 54920, hrt := by decide, hc1 := Block51968.hc1643879, hpExp := Block51968.hpExp643879, ht := by decide },
  { original := ⟨52209, by norm_num⟩, p := 643879, hp := Block51968.hp643879, r := 616159, t := 58221, hrt := by decide, hc1 := Block51968.hc1643879, hpExp := Block51968.hpExp643879, ht := by decide },
  { original := ⟨52210, by norm_num⟩, p := 643883, hp := Block51968.hp643883, r := 186280, t := 421325, hrt := by decide, hc1 := Block51968.hc1643883, hpExp := Block51968.hpExp643883, ht := by decide },
  { original := ⟨52211, by norm_num⟩, p := 643919, hp := Block51968.hp643919, r := 460795, t := 72760, hrt := by decide, hc1 := Block51968.hc1643919, hpExp := Block51968.hpExp643919, ht := by decide },
  { original := ⟨52212, by norm_num⟩, p := 643949, hp := Block51968.hp643949, r := 495366, t := 365839, hrt := by decide, hc1 := Block51968.hc1643949, hpExp := Block51968.hpExp643949, ht := by decide },
  { original := ⟨52213, by norm_num⟩, p := 643957, hp := Block51968.hp643957, r := 51718, t := 324981, hrt := by decide, hc1 := Block51968.hc1643957, hpExp := Block51968.hpExp643957, ht := by decide },
  { original := ⟨52214, by norm_num⟩, p := 643957, hp := Block51968.hp643957, r := 54909, t := 174593, hrt := by decide, hc1 := Block51968.hc1643957, hpExp := Block51968.hpExp643957, ht := by decide },
  { original := ⟨52215, by norm_num⟩, p := 643957, hp := Block51968.hp643957, r := 343307, t := 144383, hrt := by decide, hc1 := Block51968.hc1643957, hpExp := Block51968.hpExp643957, ht := by decide },
  { original := ⟨52216, by norm_num⟩, p := 643961, hp := Block51968.hp643961, r := 162611, t := 338292, hrt := by decide, hc1 := Block51968.hc1643961, hpExp := Block51968.hpExp643961, ht := by decide },
  { original := ⟨52217, by norm_num⟩, p := 643991, hp := Block51968.hp643991, r := 562039, t := 607958, hrt := by decide, hc1 := Block51968.hc1643991, hpExp := Block51968.hpExp643991, ht := by decide },
  { original := ⟨52218, by norm_num⟩, p := 644029, hp := Block51968.hp644029, r := 205866, t := 252998, hrt := by decide, hc1 := Block51968.hc1644029, hpExp := Block51968.hpExp644029, ht := by decide },
  { original := ⟨52219, by norm_num⟩, p := 644051, hp := Block51968.hp644051, r := 428152, t := 289815, hrt := by decide, hc1 := Block51968.hc1644051, hpExp := Block51968.hpExp644051, ht := by decide },
  { original := ⟨52220, by norm_num⟩, p := 644053, hp := Block51968.hp644053, r := 607307, t := 65981, hrt := by decide, hc1 := Block51968.hc1644053, hpExp := Block51968.hpExp644053, ht := by decide },
  { original := ⟨52221, by norm_num⟩, p := 644057, hp := Block51968.hp644057, r := 211470, t := 535941, hrt := by decide, hc1 := Block51968.hc1644057, hpExp := Block51968.hpExp644057, ht := by decide },
  { original := ⟨52222, by norm_num⟩, p := 644057, hp := Block51968.hp644057, r := 344271, t := 144230, hrt := by decide, hc1 := Block51968.hc1644057, hpExp := Block51968.hpExp644057, ht := by decide },
  { original := ⟨52223, by norm_num⟩, p := 644057, hp := Block51968.hp644057, r := 566549, t := 607943, hrt := by decide, hc1 := Block51968.hc1644057, hpExp := Block51968.hpExp644057, ht := by decide },
  { original := ⟨52224, by norm_num⟩, p := 644101, hp := Block51968.hp644101, r := 241676, t := 431055, hrt := by decide, hc1 := Block51968.hc1644101, hpExp := Block51968.hpExp644101, ht := by decide },
  { original := ⟨52225, by norm_num⟩, p := 644107, hp := Block51968.hp644107, r := 515233, t := 480723, hrt := by decide, hc1 := Block51968.hc1644107, hpExp := Block51968.hpExp644107, ht := by decide },
  { original := ⟨52226, by norm_num⟩, p := 644117, hp := Block51968.hp644117, r := 353760, t := 139821, hrt := by decide, hc1 := Block51968.hc1644117, hpExp := Block51968.hpExp644117, ht := by decide },
  { original := ⟨52227, by norm_num⟩, p := 644117, hp := Block51968.hp644117, r := 355243, t := 148854, hrt := by decide, hc1 := Block51968.hc1644117, hpExp := Block51968.hpExp644117, ht := by decide },
  { original := ⟨52228, by norm_num⟩, p := 644117, hp := Block51968.hp644117, r := 607716, t := 355442, hrt := by decide, hc1 := Block51968.hc1644117, hpExp := Block51968.hpExp644117, ht := by decide },
  { original := ⟨52229, by norm_num⟩, p := 644129, hp := Block51968.hp644129, r := 261727, t := 392284, hrt := by decide, hc1 := Block51968.hc1644129, hpExp := Block51968.hpExp644129, ht := by decide },
  { original := ⟨52230, by norm_num⟩, p := 644129, hp := Block51968.hp644129, r := 368081, t := 147842, hrt := by decide, hc1 := Block51968.hc1644129, hpExp := Block51968.hpExp644129, ht := by decide },
  { original := ⟨52231, by norm_num⟩, p := 644129, hp := Block51968.hp644129, r := 370949, t := 104003, hrt := by decide, hc1 := Block51968.hc1644129, hpExp := Block51968.hpExp644129, ht := by decide },
  { original := ⟨52232, by norm_num⟩, p := 644131, hp := Block51968.hp644131, r := 333539, t := 545465, hrt := by decide, hc1 := Block51968.hc1644131, hpExp := Block51968.hpExp644131, ht := by decide },
  { original := ⟨52233, by norm_num⟩, p := 644131, hp := Block51968.hp644131, r := 545799, t := 134983, hrt := by decide, hc1 := Block51968.hc1644131, hpExp := Block51968.hpExp644131, ht := by decide },
  { original := ⟨52234, by norm_num⟩, p := 644131, hp := Block51968.hp644131, r := 633763, t := 607814, hrt := by decide, hc1 := Block51968.hc1644131, hpExp := Block51968.hpExp644131, ht := by decide },
  { original := ⟨52235, by norm_num⟩, p := 644143, hp := Block51968.hp644143, r := 230638, t := 419297, hrt := by decide, hc1 := Block51968.hc1644143, hpExp := Block51968.hpExp644143, ht := by decide },
  { original := ⟨52236, by norm_num⟩, p := 644153, hp := Block51968.hp644153, r := 294302, t := 15434, hrt := by decide, hc1 := Block51968.hc1644153, hpExp := Block51968.hpExp644153, ht := by decide },
  { original := ⟨52237, by norm_num⟩, p := 644173, hp := Block51968.hp644173, r := 590853, t := 906, hrt := by decide, hc1 := Block51968.hc1644173, hpExp := Block51968.hpExp644173, ht := by decide },
  { original := ⟨52238, by norm_num⟩, p := 644191, hp := Block51968.hp644191, r := 178238, t := 81592, hrt := by decide, hc1 := Block51968.hc1644191, hpExp := Block51968.hpExp644191, ht := by decide },
  { original := ⟨52239, by norm_num⟩, p := 644197, hp := Block51968.hp644197, r := 503026, t := 38944, hrt := by decide, hc1 := Block51968.hc1644197, hpExp := Block51968.hpExp644197, ht := by decide },
  { original := ⟨52240, by norm_num⟩, p := 644227, hp := Block51968.hp644227, r := 347730, t := 113708, hrt := by decide, hc1 := Block51968.hc1644227, hpExp := Block51968.hpExp644227, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime51968 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert51968 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert51968_original : CertSeq 51968 cert51968 := by intro i; fin_cases i <;> rfl

theorem cert51968_rawRoot (i : Fin 256) : rawEval (cert51968 i).p (cert51968 i).r = 0 := by
  exact cert_rawRoot (cert51968 i)

@[simp] theorem prime51968_absNorm (i : Fin 256) :
    (prime51968 i).asIdeal.absNorm = (cert51968 i).p := by
  simp [prime51968]

@[simp] theorem prime51968_inertiaDeg (i : Fin 256) :
    (prime51968 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime51968]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert51968_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert51968_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime51968_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime51968_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
