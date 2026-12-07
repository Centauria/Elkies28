import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block35072
theorem hp417037 : Nat.Prime 417037 := by norm_num
theorem hc1417037 : (K28Cubic.c1 : ZMod 417037) ≠ 0 := by decide
theorem hpExp417037 : ¬ 417037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 417037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp417097 : Nat.Prime 417097 := by norm_num
theorem hc1417097 : (K28Cubic.c1 : ZMod 417097) ≠ 0 := by decide
theorem hpExp417097 : ¬ 417097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 417097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp417113 : Nat.Prime 417113 := by norm_num
theorem hc1417113 : (K28Cubic.c1 : ZMod 417113) ≠ 0 := by decide
theorem hpExp417113 : ¬ 417113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 417113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp417119 : Nat.Prime 417119 := by norm_num
theorem hc1417119 : (K28Cubic.c1 : ZMod 417119) ≠ 0 := by decide
theorem hpExp417119 : ¬ 417119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 417119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp417127 : Nat.Prime 417127 := by norm_num
theorem hc1417127 : (K28Cubic.c1 : ZMod 417127) ≠ 0 := by decide
theorem hpExp417127 : ¬ 417127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 417127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp417169 : Nat.Prime 417169 := by norm_num
theorem hc1417169 : (K28Cubic.c1 : ZMod 417169) ≠ 0 := by decide
theorem hpExp417169 : ¬ 417169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 417169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp417173 : Nat.Prime 417173 := by norm_num
theorem hc1417173 : (K28Cubic.c1 : ZMod 417173) ≠ 0 := by decide
theorem hpExp417173 : ¬ 417173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 417173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp417181 : Nat.Prime 417181 := by norm_num
theorem hc1417181 : (K28Cubic.c1 : ZMod 417181) ≠ 0 := by decide
theorem hpExp417181 : ¬ 417181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 417181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp417187 : Nat.Prime 417187 := by norm_num
theorem hc1417187 : (K28Cubic.c1 : ZMod 417187) ≠ 0 := by decide
theorem hpExp417187 : ¬ 417187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 417187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp417203 : Nat.Prime 417203 := by norm_num
theorem hc1417203 : (K28Cubic.c1 : ZMod 417203) ≠ 0 := by decide
theorem hpExp417203 : ¬ 417203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 417203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp417217 : Nat.Prime 417217 := by norm_num
theorem hc1417217 : (K28Cubic.c1 : ZMod 417217) ≠ 0 := by decide
theorem hpExp417217 : ¬ 417217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 417217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp417271 : Nat.Prime 417271 := by norm_num
theorem hc1417271 : (K28Cubic.c1 : ZMod 417271) ≠ 0 := by decide
theorem hpExp417271 : ¬ 417271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 417271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp417283 : Nat.Prime 417283 := by norm_num
theorem hc1417283 : (K28Cubic.c1 : ZMod 417283) ≠ 0 := by decide
theorem hpExp417283 : ¬ 417283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 417283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp417293 : Nat.Prime 417293 := by norm_num
theorem hc1417293 : (K28Cubic.c1 : ZMod 417293) ≠ 0 := by decide
theorem hpExp417293 : ¬ 417293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 417293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp417311 : Nat.Prime 417311 := by norm_num
theorem hc1417311 : (K28Cubic.c1 : ZMod 417311) ≠ 0 := by decide
theorem hpExp417311 : ¬ 417311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 417311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp417317 : Nat.Prime 417317 := by norm_num
theorem hc1417317 : (K28Cubic.c1 : ZMod 417317) ≠ 0 := by decide
theorem hpExp417317 : ¬ 417317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 417317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp417331 : Nat.Prime 417331 := by norm_num
theorem hc1417331 : (K28Cubic.c1 : ZMod 417331) ≠ 0 := by decide
theorem hpExp417331 : ¬ 417331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 417331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp417371 : Nat.Prime 417371 := by norm_num
theorem hc1417371 : (K28Cubic.c1 : ZMod 417371) ≠ 0 := by decide
theorem hpExp417371 : ¬ 417371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 417371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp417377 : Nat.Prime 417377 := by norm_num
theorem hc1417377 : (K28Cubic.c1 : ZMod 417377) ≠ 0 := by decide
theorem hpExp417377 : ¬ 417377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 417377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp417379 : Nat.Prime 417379 := by norm_num
theorem hc1417379 : (K28Cubic.c1 : ZMod 417379) ≠ 0 := by decide
theorem hpExp417379 : ¬ 417379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 417379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp417383 : Nat.Prime 417383 := by norm_num
theorem hc1417383 : (K28Cubic.c1 : ZMod 417383) ≠ 0 := by decide
theorem hpExp417383 : ¬ 417383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 417383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp417419 : Nat.Prime 417419 := by norm_num
theorem hc1417419 : (K28Cubic.c1 : ZMod 417419) ≠ 0 := by decide
theorem hpExp417419 : ¬ 417419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 417419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp417437 : Nat.Prime 417437 := by norm_num
theorem hc1417437 : (K28Cubic.c1 : ZMod 417437) ≠ 0 := by decide
theorem hpExp417437 : ¬ 417437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 417437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp417451 : Nat.Prime 417451 := by norm_num
theorem hc1417451 : (K28Cubic.c1 : ZMod 417451) ≠ 0 := by decide
theorem hpExp417451 : ¬ 417451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 417451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp417457 : Nat.Prime 417457 := by norm_num
theorem hc1417457 : (K28Cubic.c1 : ZMod 417457) ≠ 0 := by decide
theorem hpExp417457 : ¬ 417457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 417457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp417493 : Nat.Prime 417493 := by norm_num
theorem hc1417493 : (K28Cubic.c1 : ZMod 417493) ≠ 0 := by decide
theorem hpExp417493 : ¬ 417493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 417493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp417509 : Nat.Prime 417509 := by norm_num
theorem hc1417509 : (K28Cubic.c1 : ZMod 417509) ≠ 0 := by decide
theorem hpExp417509 : ¬ 417509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 417509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp417511 : Nat.Prime 417511 := by norm_num
theorem hc1417511 : (K28Cubic.c1 : ZMod 417511) ≠ 0 := by decide
theorem hpExp417511 : ¬ 417511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 417511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp417553 : Nat.Prime 417553 := by norm_num
theorem hc1417553 : (K28Cubic.c1 : ZMod 417553) ≠ 0 := by decide
theorem hpExp417553 : ¬ 417553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 417553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp417577 : Nat.Prime 417577 := by norm_num
theorem hc1417577 : (K28Cubic.c1 : ZMod 417577) ≠ 0 := by decide
theorem hpExp417577 : ¬ 417577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 417577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp417581 : Nat.Prime 417581 := by norm_num
theorem hc1417581 : (K28Cubic.c1 : ZMod 417581) ≠ 0 := by decide
theorem hpExp417581 : ¬ 417581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 417581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp417617 : Nat.Prime 417617 := by norm_num
theorem hc1417617 : (K28Cubic.c1 : ZMod 417617) ≠ 0 := by decide
theorem hpExp417617 : ¬ 417617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 417617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp417623 : Nat.Prime 417623 := by norm_num
theorem hc1417623 : (K28Cubic.c1 : ZMod 417623) ≠ 0 := by decide
theorem hpExp417623 : ¬ 417623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 417623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp417631 : Nat.Prime 417631 := by norm_num
theorem hc1417631 : (K28Cubic.c1 : ZMod 417631) ≠ 0 := by decide
theorem hpExp417631 : ¬ 417631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 417631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp417643 : Nat.Prime 417643 := by norm_num
theorem hc1417643 : (K28Cubic.c1 : ZMod 417643) ≠ 0 := by decide
theorem hpExp417643 : ¬ 417643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 417643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp417649 : Nat.Prime 417649 := by norm_num
theorem hc1417649 : (K28Cubic.c1 : ZMod 417649) ≠ 0 := by decide
theorem hpExp417649 : ¬ 417649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 417649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp417671 : Nat.Prime 417671 := by norm_num
theorem hc1417671 : (K28Cubic.c1 : ZMod 417671) ≠ 0 := by decide
theorem hpExp417671 : ¬ 417671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 417671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp417691 : Nat.Prime 417691 := by norm_num
theorem hc1417691 : (K28Cubic.c1 : ZMod 417691) ≠ 0 := by decide
theorem hpExp417691 : ¬ 417691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 417691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp417721 : Nat.Prime 417721 := by norm_num
theorem hc1417721 : (K28Cubic.c1 : ZMod 417721) ≠ 0 := by decide
theorem hpExp417721 : ¬ 417721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 417721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp417731 : Nat.Prime 417731 := by norm_num
theorem hc1417731 : (K28Cubic.c1 : ZMod 417731) ≠ 0 := by decide
theorem hpExp417731 : ¬ 417731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 417731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp417737 : Nat.Prime 417737 := by norm_num
theorem hc1417737 : (K28Cubic.c1 : ZMod 417737) ≠ 0 := by decide
theorem hpExp417737 : ¬ 417737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 417737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp417751 : Nat.Prime 417751 := by norm_num
theorem hc1417751 : (K28Cubic.c1 : ZMod 417751) ≠ 0 := by decide
theorem hpExp417751 : ¬ 417751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 417751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp417763 : Nat.Prime 417763 := by norm_num
theorem hc1417763 : (K28Cubic.c1 : ZMod 417763) ≠ 0 := by decide
theorem hpExp417763 : ¬ 417763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 417763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp417793 : Nat.Prime 417793 := by norm_num
theorem hc1417793 : (K28Cubic.c1 : ZMod 417793) ≠ 0 := by decide
theorem hpExp417793 : ¬ 417793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 417793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp417821 : Nat.Prime 417821 := by norm_num
theorem hc1417821 : (K28Cubic.c1 : ZMod 417821) ≠ 0 := by decide
theorem hpExp417821 : ¬ 417821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 417821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp417839 : Nat.Prime 417839 := by norm_num
theorem hc1417839 : (K28Cubic.c1 : ZMod 417839) ≠ 0 := by decide
theorem hpExp417839 : ¬ 417839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 417839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp417863 : Nat.Prime 417863 := by norm_num
theorem hc1417863 : (K28Cubic.c1 : ZMod 417863) ≠ 0 := by decide
theorem hpExp417863 : ¬ 417863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 417863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp417869 : Nat.Prime 417869 := by norm_num
theorem hc1417869 : (K28Cubic.c1 : ZMod 417869) ≠ 0 := by decide
theorem hpExp417869 : ¬ 417869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 417869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp417881 : Nat.Prime 417881 := by norm_num
theorem hc1417881 : (K28Cubic.c1 : ZMod 417881) ≠ 0 := by decide
theorem hpExp417881 : ¬ 417881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 417881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp417883 : Nat.Prime 417883 := by norm_num
theorem hc1417883 : (K28Cubic.c1 : ZMod 417883) ≠ 0 := by decide
theorem hpExp417883 : ¬ 417883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 417883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp417899 : Nat.Prime 417899 := by norm_num
theorem hc1417899 : (K28Cubic.c1 : ZMod 417899) ≠ 0 := by decide
theorem hpExp417899 : ¬ 417899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 417899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp417941 : Nat.Prime 417941 := by norm_num
theorem hc1417941 : (K28Cubic.c1 : ZMod 417941) ≠ 0 := by decide
theorem hpExp417941 : ¬ 417941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 417941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp417953 : Nat.Prime 417953 := by norm_num
theorem hc1417953 : (K28Cubic.c1 : ZMod 417953) ≠ 0 := by decide
theorem hpExp417953 : ¬ 417953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 417953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp417959 : Nat.Prime 417959 := by norm_num
theorem hc1417959 : (K28Cubic.c1 : ZMod 417959) ≠ 0 := by decide
theorem hpExp417959 : ¬ 417959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 417959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp417983 : Nat.Prime 417983 := by norm_num
theorem hc1417983 : (K28Cubic.c1 : ZMod 417983) ≠ 0 := by decide
theorem hpExp417983 : ¬ 417983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 417983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp418007 : Nat.Prime 418007 := by norm_num
theorem hc1418007 : (K28Cubic.c1 : ZMod 418007) ≠ 0 := by decide
theorem hpExp418007 : ¬ 418007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 418007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp418051 : Nat.Prime 418051 := by norm_num
theorem hc1418051 : (K28Cubic.c1 : ZMod 418051) ≠ 0 := by decide
theorem hpExp418051 : ¬ 418051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 418051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp418069 : Nat.Prime 418069 := by norm_num
theorem hc1418069 : (K28Cubic.c1 : ZMod 418069) ≠ 0 := by decide
theorem hpExp418069 : ¬ 418069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 418069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp418073 : Nat.Prime 418073 := by norm_num
theorem hc1418073 : (K28Cubic.c1 : ZMod 418073) ≠ 0 := by decide
theorem hpExp418073 : ¬ 418073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 418073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp418079 : Nat.Prime 418079 := by norm_num
theorem hc1418079 : (K28Cubic.c1 : ZMod 418079) ≠ 0 := by decide
theorem hpExp418079 : ¬ 418079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 418079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp418087 : Nat.Prime 418087 := by norm_num
theorem hc1418087 : (K28Cubic.c1 : ZMod 418087) ≠ 0 := by decide
theorem hpExp418087 : ¬ 418087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 418087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp418129 : Nat.Prime 418129 := by norm_num
theorem hc1418129 : (K28Cubic.c1 : ZMod 418129) ≠ 0 := by decide
theorem hpExp418129 : ¬ 418129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 418129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp418177 : Nat.Prime 418177 := by norm_num
theorem hc1418177 : (K28Cubic.c1 : ZMod 418177) ≠ 0 := by decide
theorem hpExp418177 : ¬ 418177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 418177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp418189 : Nat.Prime 418189 := by norm_num
theorem hc1418189 : (K28Cubic.c1 : ZMod 418189) ≠ 0 := by decide
theorem hpExp418189 : ¬ 418189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 418189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp418199 : Nat.Prime 418199 := by norm_num
theorem hc1418199 : (K28Cubic.c1 : ZMod 418199) ≠ 0 := by decide
theorem hpExp418199 : ¬ 418199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 418199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp418273 : Nat.Prime 418273 := by norm_num
theorem hc1418273 : (K28Cubic.c1 : ZMod 418273) ≠ 0 := by decide
theorem hpExp418273 : ¬ 418273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 418273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp418279 : Nat.Prime 418279 := by norm_num
theorem hc1418279 : (K28Cubic.c1 : ZMod 418279) ≠ 0 := by decide
theorem hpExp418279 : ¬ 418279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 418279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp418303 : Nat.Prime 418303 := by norm_num
theorem hc1418303 : (K28Cubic.c1 : ZMod 418303) ≠ 0 := by decide
theorem hpExp418303 : ¬ 418303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 418303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp418321 : Nat.Prime 418321 := by norm_num
theorem hc1418321 : (K28Cubic.c1 : ZMod 418321) ≠ 0 := by decide
theorem hpExp418321 : ¬ 418321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 418321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp418331 : Nat.Prime 418331 := by norm_num
theorem hc1418331 : (K28Cubic.c1 : ZMod 418331) ≠ 0 := by decide
theorem hpExp418331 : ¬ 418331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 418331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp418339 : Nat.Prime 418339 := by norm_num
theorem hc1418339 : (K28Cubic.c1 : ZMod 418339) ≠ 0 := by decide
theorem hpExp418339 : ¬ 418339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 418339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp418343 : Nat.Prime 418343 := by norm_num
theorem hc1418343 : (K28Cubic.c1 : ZMod 418343) ≠ 0 := by decide
theorem hpExp418343 : ¬ 418343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 418343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp418349 : Nat.Prime 418349 := by norm_num
theorem hc1418349 : (K28Cubic.c1 : ZMod 418349) ≠ 0 := by decide
theorem hpExp418349 : ¬ 418349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 418349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp418373 : Nat.Prime 418373 := by norm_num
theorem hc1418373 : (K28Cubic.c1 : ZMod 418373) ≠ 0 := by decide
theorem hpExp418373 : ¬ 418373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 418373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp418391 : Nat.Prime 418391 := by norm_num
theorem hc1418391 : (K28Cubic.c1 : ZMod 418391) ≠ 0 := by decide
theorem hpExp418391 : ¬ 418391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 418391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp418423 : Nat.Prime 418423 := by norm_num
theorem hc1418423 : (K28Cubic.c1 : ZMod 418423) ≠ 0 := by decide
theorem hpExp418423 : ¬ 418423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 418423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp418427 : Nat.Prime 418427 := by norm_num
theorem hc1418427 : (K28Cubic.c1 : ZMod 418427) ≠ 0 := by decide
theorem hpExp418427 : ¬ 418427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 418427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp418471 : Nat.Prime 418471 := by norm_num
theorem hc1418471 : (K28Cubic.c1 : ZMod 418471) ≠ 0 := by decide
theorem hpExp418471 : ¬ 418471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 418471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp418493 : Nat.Prime 418493 := by norm_num
theorem hc1418493 : (K28Cubic.c1 : ZMod 418493) ≠ 0 := by decide
theorem hpExp418493 : ¬ 418493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 418493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp418511 : Nat.Prime 418511 := by norm_num
theorem hc1418511 : (K28Cubic.c1 : ZMod 418511) ≠ 0 := by decide
theorem hpExp418511 : ¬ 418511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 418511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp418559 : Nat.Prime 418559 := by norm_num
theorem hc1418559 : (K28Cubic.c1 : ZMod 418559) ≠ 0 := by decide
theorem hpExp418559 : ¬ 418559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 418559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp418597 : Nat.Prime 418597 := by norm_num
theorem hc1418597 : (K28Cubic.c1 : ZMod 418597) ≠ 0 := by decide
theorem hpExp418597 : ¬ 418597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 418597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp418601 : Nat.Prime 418601 := by norm_num
theorem hc1418601 : (K28Cubic.c1 : ZMod 418601) ≠ 0 := by decide
theorem hpExp418601 : ¬ 418601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 418601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp418603 : Nat.Prime 418603 := by norm_num
theorem hc1418603 : (K28Cubic.c1 : ZMod 418603) ≠ 0 := by decide
theorem hpExp418603 : ¬ 418603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 418603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp418631 : Nat.Prime 418631 := by norm_num
theorem hc1418631 : (K28Cubic.c1 : ZMod 418631) ≠ 0 := by decide
theorem hpExp418631 : ¬ 418631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 418631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp418633 : Nat.Prime 418633 := by norm_num
theorem hc1418633 : (K28Cubic.c1 : ZMod 418633) ≠ 0 := by decide
theorem hpExp418633 : ¬ 418633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 418633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp418657 : Nat.Prime 418657 := by norm_num
theorem hc1418657 : (K28Cubic.c1 : ZMod 418657) ≠ 0 := by decide
theorem hpExp418657 : ¬ 418657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 418657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp418667 : Nat.Prime 418667 := by norm_num
theorem hc1418667 : (K28Cubic.c1 : ZMod 418667) ≠ 0 := by decide
theorem hpExp418667 : ¬ 418667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 418667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp418699 : Nat.Prime 418699 := by norm_num
theorem hc1418699 : (K28Cubic.c1 : ZMod 418699) ≠ 0 := by decide
theorem hpExp418699 : ¬ 418699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 418699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp418751 : Nat.Prime 418751 := by norm_num
theorem hc1418751 : (K28Cubic.c1 : ZMod 418751) ≠ 0 := by decide
theorem hpExp418751 : ¬ 418751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 418751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp418787 : Nat.Prime 418787 := by norm_num
theorem hc1418787 : (K28Cubic.c1 : ZMod 418787) ≠ 0 := by decide
theorem hpExp418787 : ¬ 418787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 418787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp418799 : Nat.Prime 418799 := by norm_num
theorem hc1418799 : (K28Cubic.c1 : ZMod 418799) ≠ 0 := by decide
theorem hpExp418799 : ¬ 418799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 418799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp418813 : Nat.Prime 418813 := by norm_num
theorem hc1418813 : (K28Cubic.c1 : ZMod 418813) ≠ 0 := by decide
theorem hpExp418813 : ¬ 418813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 418813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp418843 : Nat.Prime 418843 := by norm_num
theorem hc1418843 : (K28Cubic.c1 : ZMod 418843) ≠ 0 := by decide
theorem hpExp418843 : ¬ 418843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 418843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp418849 : Nat.Prime 418849 := by norm_num
theorem hc1418849 : (K28Cubic.c1 : ZMod 418849) ≠ 0 := by decide
theorem hpExp418849 : ¬ 418849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 418849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp418861 : Nat.Prime 418861 := by norm_num
theorem hc1418861 : (K28Cubic.c1 : ZMod 418861) ≠ 0 := by decide
theorem hpExp418861 : ¬ 418861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 418861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp418867 : Nat.Prime 418867 := by norm_num
theorem hc1418867 : (K28Cubic.c1 : ZMod 418867) ≠ 0 := by decide
theorem hpExp418867 : ¬ 418867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 418867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp418871 : Nat.Prime 418871 := by norm_num
theorem hc1418871 : (K28Cubic.c1 : ZMod 418871) ≠ 0 := by decide
theorem hpExp418871 : ¬ 418871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 418871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp418883 : Nat.Prime 418883 := by norm_num
theorem hc1418883 : (K28Cubic.c1 : ZMod 418883) ≠ 0 := by decide
theorem hpExp418883 : ¬ 418883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 418883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp418921 : Nat.Prime 418921 := by norm_num
theorem hc1418921 : (K28Cubic.c1 : ZMod 418921) ≠ 0 := by decide
theorem hpExp418921 : ¬ 418921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 418921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp418927 : Nat.Prime 418927 := by norm_num
theorem hc1418927 : (K28Cubic.c1 : ZMod 418927) ≠ 0 := by decide
theorem hpExp418927 : ¬ 418927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 418927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp418933 : Nat.Prime 418933 := by norm_num
theorem hc1418933 : (K28Cubic.c1 : ZMod 418933) ≠ 0 := by decide
theorem hpExp418933 : ¬ 418933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 418933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp418939 : Nat.Prime 418939 := by norm_num
theorem hc1418939 : (K28Cubic.c1 : ZMod 418939) ≠ 0 := by decide
theorem hpExp418939 : ¬ 418939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 418939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp418961 : Nat.Prime 418961 := by norm_num
theorem hc1418961 : (K28Cubic.c1 : ZMod 418961) ≠ 0 := by decide
theorem hpExp418961 : ¬ 418961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 418961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp418981 : Nat.Prime 418981 := by norm_num
theorem hc1418981 : (K28Cubic.c1 : ZMod 418981) ≠ 0 := by decide
theorem hpExp418981 : ¬ 418981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 418981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp418987 : Nat.Prime 418987 := by norm_num
theorem hc1418987 : (K28Cubic.c1 : ZMod 418987) ≠ 0 := by decide
theorem hpExp418987 : ¬ 418987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 418987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp418993 : Nat.Prime 418993 := by norm_num
theorem hc1418993 : (K28Cubic.c1 : ZMod 418993) ≠ 0 := by decide
theorem hpExp418993 : ¬ 418993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 418993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp418997 : Nat.Prime 418997 := by norm_num
theorem hc1418997 : (K28Cubic.c1 : ZMod 418997) ≠ 0 := by decide
theorem hpExp418997 : ¬ 418997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 418997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp419047 : Nat.Prime 419047 := by norm_num
theorem hc1419047 : (K28Cubic.c1 : ZMod 419047) ≠ 0 := by decide
theorem hpExp419047 : ¬ 419047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 419047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp419057 : Nat.Prime 419057 := by norm_num
theorem hc1419057 : (K28Cubic.c1 : ZMod 419057) ≠ 0 := by decide
theorem hpExp419057 : ¬ 419057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 419057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp419087 : Nat.Prime 419087 := by norm_num
theorem hc1419087 : (K28Cubic.c1 : ZMod 419087) ≠ 0 := by decide
theorem hpExp419087 : ¬ 419087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 419087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp419141 : Nat.Prime 419141 := by norm_num
theorem hc1419141 : (K28Cubic.c1 : ZMod 419141) ≠ 0 := by decide
theorem hpExp419141 : ¬ 419141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 419141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp419147 : Nat.Prime 419147 := by norm_num
theorem hc1419147 : (K28Cubic.c1 : ZMod 419147) ≠ 0 := by decide
theorem hpExp419147 : ¬ 419147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 419147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp419161 : Nat.Prime 419161 := by norm_num
theorem hc1419161 : (K28Cubic.c1 : ZMod 419161) ≠ 0 := by decide
theorem hpExp419161 : ¬ 419161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 419161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp419183 : Nat.Prime 419183 := by norm_num
theorem hc1419183 : (K28Cubic.c1 : ZMod 419183) ≠ 0 := by decide
theorem hpExp419183 : ¬ 419183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 419183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp419189 : Nat.Prime 419189 := by norm_num
theorem hc1419189 : (K28Cubic.c1 : ZMod 419189) ≠ 0 := by decide
theorem hpExp419189 : ¬ 419189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 419189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp419191 : Nat.Prime 419191 := by norm_num
theorem hc1419191 : (K28Cubic.c1 : ZMod 419191) ≠ 0 := by decide
theorem hpExp419191 : ¬ 419191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 419191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp419201 : Nat.Prime 419201 := by norm_num
theorem hc1419201 : (K28Cubic.c1 : ZMod 419201) ≠ 0 := by decide
theorem hpExp419201 : ¬ 419201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 419201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp419249 : Nat.Prime 419249 := by norm_num
theorem hc1419249 : (K28Cubic.c1 : ZMod 419249) ≠ 0 := by decide
theorem hpExp419249 : ¬ 419249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 419249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp419261 : Nat.Prime 419261 := by norm_num
theorem hc1419261 : (K28Cubic.c1 : ZMod 419261) ≠ 0 := by decide
theorem hpExp419261 : ¬ 419261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 419261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp419281 : Nat.Prime 419281 := by norm_num
theorem hc1419281 : (K28Cubic.c1 : ZMod 419281) ≠ 0 := by decide
theorem hpExp419281 : ¬ 419281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 419281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp419291 : Nat.Prime 419291 := by norm_num
theorem hc1419291 : (K28Cubic.c1 : ZMod 419291) ≠ 0 := by decide
theorem hpExp419291 : ¬ 419291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 419291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp419297 : Nat.Prime 419297 := by norm_num
theorem hc1419297 : (K28Cubic.c1 : ZMod 419297) ≠ 0 := by decide
theorem hpExp419297 : ¬ 419297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 419297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp419303 : Nat.Prime 419303 := by norm_num
theorem hc1419303 : (K28Cubic.c1 : ZMod 419303) ≠ 0 := by decide
theorem hpExp419303 : ¬ 419303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 419303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp419317 : Nat.Prime 419317 := by norm_num
theorem hc1419317 : (K28Cubic.c1 : ZMod 419317) ≠ 0 := by decide
theorem hpExp419317 : ¬ 419317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 419317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp419351 : Nat.Prime 419351 := by norm_num
theorem hc1419351 : (K28Cubic.c1 : ZMod 419351) ≠ 0 := by decide
theorem hpExp419351 : ¬ 419351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 419351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp419383 : Nat.Prime 419383 := by norm_num
theorem hc1419383 : (K28Cubic.c1 : ZMod 419383) ≠ 0 := by decide
theorem hpExp419383 : ¬ 419383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 419383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp419417 : Nat.Prime 419417 := by norm_num
theorem hc1419417 : (K28Cubic.c1 : ZMod 419417) ≠ 0 := by decide
theorem hpExp419417 : ¬ 419417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 419417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp419429 : Nat.Prime 419429 := by norm_num
theorem hc1419429 : (K28Cubic.c1 : ZMod 419429) ≠ 0 := by decide
theorem hpExp419429 : ¬ 419429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 419429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp419443 : Nat.Prime 419443 := by norm_num
theorem hc1419443 : (K28Cubic.c1 : ZMod 419443) ≠ 0 := by decide
theorem hpExp419443 : ¬ 419443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 419443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp419459 : Nat.Prime 419459 := by norm_num
theorem hc1419459 : (K28Cubic.c1 : ZMod 419459) ≠ 0 := by decide
theorem hpExp419459 : ¬ 419459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 419459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp419467 : Nat.Prime 419467 := by norm_num
theorem hc1419467 : (K28Cubic.c1 : ZMod 419467) ≠ 0 := by decide
theorem hpExp419467 : ¬ 419467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 419467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp419477 : Nat.Prime 419477 := by norm_num
theorem hc1419477 : (K28Cubic.c1 : ZMod 419477) ≠ 0 := by decide
theorem hpExp419477 : ¬ 419477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 419477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp419513 : Nat.Prime 419513 := by norm_num
theorem hc1419513 : (K28Cubic.c1 : ZMod 419513) ≠ 0 := by decide
theorem hpExp419513 : ¬ 419513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 419513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp419527 : Nat.Prime 419527 := by norm_num
theorem hc1419527 : (K28Cubic.c1 : ZMod 419527) ≠ 0 := by decide
theorem hpExp419527 : ¬ 419527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 419527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp419537 : Nat.Prime 419537 := by norm_num
theorem hc1419537 : (K28Cubic.c1 : ZMod 419537) ≠ 0 := by decide
theorem hpExp419537 : ¬ 419537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 419537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp419563 : Nat.Prime 419563 := by norm_num
theorem hc1419563 : (K28Cubic.c1 : ZMod 419563) ≠ 0 := by decide
theorem hpExp419563 : ¬ 419563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 419563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp419567 : Nat.Prime 419567 := by norm_num
theorem hc1419567 : (K28Cubic.c1 : ZMod 419567) ≠ 0 := by decide
theorem hpExp419567 : ¬ 419567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 419567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp419579 : Nat.Prime 419579 := by norm_num
theorem hc1419579 : (K28Cubic.c1 : ZMod 419579) ≠ 0 := by decide
theorem hpExp419579 : ¬ 419579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 419579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp419591 : Nat.Prime 419591 := by norm_num
theorem hc1419591 : (K28Cubic.c1 : ZMod 419591) ≠ 0 := by decide
theorem hpExp419591 : ¬ 419591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 419591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp419599 : Nat.Prime 419599 := by norm_num
theorem hc1419599 : (K28Cubic.c1 : ZMod 419599) ≠ 0 := by decide
theorem hpExp419599 : ¬ 419599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 419599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp419603 : Nat.Prime 419603 := by norm_num
theorem hc1419603 : (K28Cubic.c1 : ZMod 419603) ≠ 0 := by decide
theorem hpExp419603 : ¬ 419603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 419603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp419609 : Nat.Prime 419609 := by norm_num
theorem hc1419609 : (K28Cubic.c1 : ZMod 419609) ≠ 0 := by decide
theorem hpExp419609 : ¬ 419609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 419609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp419623 : Nat.Prime 419623 := by norm_num
theorem hc1419623 : (K28Cubic.c1 : ZMod 419623) ≠ 0 := by decide
theorem hpExp419623 : ¬ 419623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 419623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp419651 : Nat.Prime 419651 := by norm_num
theorem hc1419651 : (K28Cubic.c1 : ZMod 419651) ≠ 0 := by decide
theorem hpExp419651 : ¬ 419651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 419651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp419693 : Nat.Prime 419693 := by norm_num
theorem hc1419693 : (K28Cubic.c1 : ZMod 419693) ≠ 0 := by decide
theorem hpExp419693 : ¬ 419693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 419693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp419701 : Nat.Prime 419701 := by norm_num
theorem hc1419701 : (K28Cubic.c1 : ZMod 419701) ≠ 0 := by decide
theorem hpExp419701 : ¬ 419701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 419701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp419743 : Nat.Prime 419743 := by norm_num
theorem hc1419743 : (K28Cubic.c1 : ZMod 419743) ≠ 0 := by decide
theorem hpExp419743 : ¬ 419743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 419743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp419777 : Nat.Prime 419777 := by norm_num
theorem hc1419777 : (K28Cubic.c1 : ZMod 419777) ≠ 0 := by decide
theorem hpExp419777 : ¬ 419777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 419777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp419789 : Nat.Prime 419789 := by norm_num
theorem hc1419789 : (K28Cubic.c1 : ZMod 419789) ≠ 0 := by decide
theorem hpExp419789 : ¬ 419789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 419789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp419803 : Nat.Prime 419803 := by norm_num
theorem hc1419803 : (K28Cubic.c1 : ZMod 419803) ≠ 0 := by decide
theorem hpExp419803 : ¬ 419803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 419803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp419827 : Nat.Prime 419827 := by norm_num
theorem hc1419827 : (K28Cubic.c1 : ZMod 419827) ≠ 0 := by decide
theorem hpExp419827 : ¬ 419827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 419827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp419831 : Nat.Prime 419831 := by norm_num
theorem hc1419831 : (K28Cubic.c1 : ZMod 419831) ≠ 0 := by decide
theorem hpExp419831 : ¬ 419831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 419831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp419873 : Nat.Prime 419873 := by norm_num
theorem hc1419873 : (K28Cubic.c1 : ZMod 419873) ≠ 0 := by decide
theorem hpExp419873 : ¬ 419873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 419873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp419893 : Nat.Prime 419893 := by norm_num
theorem hc1419893 : (K28Cubic.c1 : ZMod 419893) ≠ 0 := by decide
theorem hpExp419893 : ¬ 419893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 419893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp419921 : Nat.Prime 419921 := by norm_num
theorem hc1419921 : (K28Cubic.c1 : ZMod 419921) ≠ 0 := by decide
theorem hpExp419921 : ¬ 419921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 419921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp419927 : Nat.Prime 419927 := by norm_num
theorem hc1419927 : (K28Cubic.c1 : ZMod 419927) ≠ 0 := by decide
theorem hpExp419927 : ¬ 419927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 419927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp419929 : Nat.Prime 419929 := by norm_num
theorem hc1419929 : (K28Cubic.c1 : ZMod 419929) ≠ 0 := by decide
theorem hpExp419929 : ¬ 419929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 419929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp419953 : Nat.Prime 419953 := by norm_num
theorem hc1419953 : (K28Cubic.c1 : ZMod 419953) ≠ 0 := by decide
theorem hpExp419953 : ¬ 419953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 419953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp419999 : Nat.Prime 419999 := by norm_num
theorem hc1419999 : (K28Cubic.c1 : ZMod 419999) ≠ 0 := by decide
theorem hpExp419999 : ¬ 419999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 419999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp420029 : Nat.Prime 420029 := by norm_num
theorem hc1420029 : (K28Cubic.c1 : ZMod 420029) ≠ 0 := by decide
theorem hpExp420029 : ¬ 420029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 420029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp420037 : Nat.Prime 420037 := by norm_num
theorem hc1420037 : (K28Cubic.c1 : ZMod 420037) ≠ 0 := by decide
theorem hpExp420037 : ¬ 420037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 420037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp420041 : Nat.Prime 420041 := by norm_num
theorem hc1420041 : (K28Cubic.c1 : ZMod 420041) ≠ 0 := by decide
theorem hpExp420041 : ¬ 420041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 420041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp420097 : Nat.Prime 420097 := by norm_num
theorem hc1420097 : (K28Cubic.c1 : ZMod 420097) ≠ 0 := by decide
theorem hpExp420097 : ¬ 420097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 420097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp420103 : Nat.Prime 420103 := by norm_num
theorem hc1420103 : (K28Cubic.c1 : ZMod 420103) ≠ 0 := by decide
theorem hpExp420103 : ¬ 420103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 420103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp420149 : Nat.Prime 420149 := by norm_num
theorem hc1420149 : (K28Cubic.c1 : ZMod 420149) ≠ 0 := by decide
theorem hpExp420149 : ¬ 420149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 420149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp420193 : Nat.Prime 420193 := by norm_num
theorem hc1420193 : (K28Cubic.c1 : ZMod 420193) ≠ 0 := by decide
theorem hpExp420193 : ¬ 420193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 420193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp420221 : Nat.Prime 420221 := by norm_num
theorem hc1420221 : (K28Cubic.c1 : ZMod 420221) ≠ 0 := by decide
theorem hpExp420221 : ¬ 420221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 420221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp420241 : Nat.Prime 420241 := by norm_num
theorem hc1420241 : (K28Cubic.c1 : ZMod 420241) ≠ 0 := by decide
theorem hpExp420241 : ¬ 420241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 420241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp420269 : Nat.Prime 420269 := by norm_num
theorem hc1420269 : (K28Cubic.c1 : ZMod 420269) ≠ 0 := by decide
theorem hpExp420269 : ¬ 420269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 420269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp420271 : Nat.Prime 420271 := by norm_num
theorem hc1420271 : (K28Cubic.c1 : ZMod 420271) ≠ 0 := by decide
theorem hpExp420271 : ¬ 420271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 420271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp420293 : Nat.Prime 420293 := by norm_num
theorem hc1420293 : (K28Cubic.c1 : ZMod 420293) ≠ 0 := by decide
theorem hpExp420293 : ¬ 420293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 420293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp420307 : Nat.Prime 420307 := by norm_num
theorem hc1420307 : (K28Cubic.c1 : ZMod 420307) ≠ 0 := by decide
theorem hpExp420307 : ¬ 420307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 420307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp420313 : Nat.Prime 420313 := by norm_num
theorem hc1420313 : (K28Cubic.c1 : ZMod 420313) ≠ 0 := by decide
theorem hpExp420313 : ¬ 420313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 420313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp420323 : Nat.Prime 420323 := by norm_num
theorem hc1420323 : (K28Cubic.c1 : ZMod 420323) ≠ 0 := by decide
theorem hpExp420323 : ¬ 420323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 420323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp420331 : Nat.Prime 420331 := by norm_num
theorem hc1420331 : (K28Cubic.c1 : ZMod 420331) ≠ 0 := by decide
theorem hpExp420331 : ¬ 420331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 420331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp420349 : Nat.Prime 420349 := by norm_num
theorem hc1420349 : (K28Cubic.c1 : ZMod 420349) ≠ 0 := by decide
theorem hpExp420349 : ¬ 420349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 420349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp420353 : Nat.Prime 420353 := by norm_num
theorem hc1420353 : (K28Cubic.c1 : ZMod 420353) ≠ 0 := by decide
theorem hpExp420353 : ¬ 420353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 420353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp420367 : Nat.Prime 420367 := by norm_num
theorem hc1420367 : (K28Cubic.c1 : ZMod 420367) ≠ 0 := by decide
theorem hpExp420367 : ¬ 420367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 420367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp420383 : Nat.Prime 420383 := by norm_num
theorem hc1420383 : (K28Cubic.c1 : ZMod 420383) ≠ 0 := by decide
theorem hpExp420383 : ¬ 420383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 420383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp420467 : Nat.Prime 420467 := by norm_num
theorem hc1420467 : (K28Cubic.c1 : ZMod 420467) ≠ 0 := by decide
theorem hpExp420467 : ¬ 420467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 420467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp420479 : Nat.Prime 420479 := by norm_num
theorem hc1420479 : (K28Cubic.c1 : ZMod 420479) ≠ 0 := by decide
theorem hpExp420479 : ¬ 420479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 420479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp420499 : Nat.Prime 420499 := by norm_num
theorem hc1420499 : (K28Cubic.c1 : ZMod 420499) ≠ 0 := by decide
theorem hpExp420499 : ¬ 420499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 420499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp420503 : Nat.Prime 420503 := by norm_num
theorem hc1420503 : (K28Cubic.c1 : ZMod 420503) ≠ 0 := by decide
theorem hpExp420503 : ¬ 420503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 420503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp420557 : Nat.Prime 420557 := by norm_num
theorem hc1420557 : (K28Cubic.c1 : ZMod 420557) ≠ 0 := by decide
theorem hpExp420557 : ¬ 420557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 420557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp420569 : Nat.Prime 420569 := by norm_num
theorem hc1420569 : (K28Cubic.c1 : ZMod 420569) ≠ 0 := by decide
theorem hpExp420569 : ¬ 420569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 420569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp420571 : Nat.Prime 420571 := by norm_num
theorem hc1420571 : (K28Cubic.c1 : ZMod 420571) ≠ 0 := by decide
theorem hpExp420571 : ¬ 420571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 420571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp420599 : Nat.Prime 420599 := by norm_num
theorem hc1420599 : (K28Cubic.c1 : ZMod 420599) ≠ 0 := by decide
theorem hpExp420599 : ¬ 420599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 420599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp420613 : Nat.Prime 420613 := by norm_num
theorem hc1420613 : (K28Cubic.c1 : ZMod 420613) ≠ 0 := by decide
theorem hpExp420613 : ¬ 420613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 420613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block35072

/-- Raw-root certificates 35072 through 35327; original columns are stored explicitly. -/
def cert35072 : Fin 256 → RootCert := ![
  { original := ⟨35089, by norm_num⟩, p := 417037, hp := Block35072.hp417037, r := 241747, t := 176875, hrt := by decide, hc1 := Block35072.hc1417037, hpExp := Block35072.hpExp417037, ht := by decide },
  { original := ⟨35090, by norm_num⟩, p := 417097, hp := Block35072.hp417097, r := 286307, t := 347732, hrt := by decide, hc1 := Block35072.hc1417097, hpExp := Block35072.hpExp417097, ht := by decide },
  { original := ⟨35091, by norm_num⟩, p := 417113, hp := Block35072.hp417113, r := 153436, t := 259547, hrt := by decide, hc1 := Block35072.hc1417113, hpExp := Block35072.hpExp417113, ht := by decide },
  { original := ⟨35092, by norm_num⟩, p := 417119, hp := Block35072.hp417119, r := 351969, t := 289797, hrt := by decide, hc1 := Block35072.hc1417119, hpExp := Block35072.hpExp417119, ht := by decide },
  { original := ⟨35093, by norm_num⟩, p := 417127, hp := Block35072.hp417127, r := 6327, t := 411337, hrt := by decide, hc1 := Block35072.hc1417127, hpExp := Block35072.hpExp417127, ht := by decide },
  { original := ⟨35094, by norm_num⟩, p := 417127, hp := Block35072.hp417127, r := 88903, t := 205453, hrt := by decide, hc1 := Block35072.hc1417127, hpExp := Block35072.hpExp417127, ht := by decide },
  { original := ⟨35095, by norm_num⟩, p := 417127, hp := Block35072.hp417127, r := 372422, t := 217464, hrt := by decide, hc1 := Block35072.hc1417127, hpExp := Block35072.hpExp417127, ht := by decide },
  { original := ⟨35096, by norm_num⟩, p := 417169, hp := Block35072.hp417169, r := 112101, t := 304818, hrt := by decide, hc1 := Block35072.hc1417169, hpExp := Block35072.hpExp417169, ht := by decide },
  { original := ⟨35097, by norm_num⟩, p := 417169, hp := Block35072.hp417169, r := 145666, t := 109900, hrt := by decide, hc1 := Block35072.hc1417169, hpExp := Block35072.hpExp417169, ht := by decide },
  { original := ⟨35098, by norm_num⟩, p := 417169, hp := Block35072.hp417169, r := 359959, t := 2451, hrt := by decide, hc1 := Block35072.hc1417169, hpExp := Block35072.hpExp417169, ht := by decide },
  { original := ⟨35099, by norm_num⟩, p := 417173, hp := Block35072.hp417173, r := 30945, t := 413839, hrt := by decide, hc1 := Block35072.hc1417173, hpExp := Block35072.hpExp417173, ht := by decide },
  { original := ⟨35100, by norm_num⟩, p := 417181, hp := Block35072.hp417181, r := 186056, t := 354356, hrt := by decide, hc1 := Block35072.hc1417181, hpExp := Block35072.hpExp417181, ht := by decide },
  { original := ⟨35101, by norm_num⟩, p := 417187, hp := Block35072.hp417187, r := 272574, t := 338806, hrt := by decide, hc1 := Block35072.hc1417187, hpExp := Block35072.hpExp417187, ht := by decide },
  { original := ⟨35102, by norm_num⟩, p := 417203, hp := Block35072.hp417203, r := 47845, t := 96874, hrt := by decide, hc1 := Block35072.hc1417203, hpExp := Block35072.hpExp417203, ht := by decide },
  { original := ⟨35103, by norm_num⟩, p := 417217, hp := Block35072.hp417217, r := 151277, t := 248034, hrt := by decide, hc1 := Block35072.hc1417217, hpExp := Block35072.hpExp417217, ht := by decide },
  { original := ⟨35104, by norm_num⟩, p := 417271, hp := Block35072.hp417271, r := 44435, t := 200616, hrt := by decide, hc1 := Block35072.hc1417271, hpExp := Block35072.hpExp417271, ht := by decide },
  { original := ⟨35105, by norm_num⟩, p := 417283, hp := Block35072.hp417283, r := 86226, t := 303702, hrt := by decide, hc1 := Block35072.hc1417283, hpExp := Block35072.hpExp417283, ht := by decide },
  { original := ⟨35106, by norm_num⟩, p := 417283, hp := Block35072.hp417283, r := 123932, t := 119300, hrt := by decide, hc1 := Block35072.hc1417283, hpExp := Block35072.hpExp417283, ht := by decide },
  { original := ⟨35107, by norm_num⟩, p := 417283, hp := Block35072.hp417283, r := 378614, t := 411564, hrt := by decide, hc1 := Block35072.hc1417283, hpExp := Block35072.hpExp417283, ht := by decide },
  { original := ⟨35108, by norm_num⟩, p := 417293, hp := Block35072.hp417293, r := 40644, t := 257981, hrt := by decide, hc1 := Block35072.hc1417293, hpExp := Block35072.hpExp417293, ht := by decide },
  { original := ⟨35109, by norm_num⟩, p := 417293, hp := Block35072.hp417293, r := 255317, t := 338725, hrt := by decide, hc1 := Block35072.hc1417293, hpExp := Block35072.hpExp417293, ht := by decide },
  { original := ⟨35110, by norm_num⟩, p := 417293, hp := Block35072.hp417293, r := 374773, t := 237880, hrt := by decide, hc1 := Block35072.hc1417293, hpExp := Block35072.hpExp417293, ht := by decide },
  { original := ⟨35111, by norm_num⟩, p := 417311, hp := Block35072.hp417311, r := 13517, t := 181912, hrt := by decide, hc1 := Block35072.hc1417311, hpExp := Block35072.hpExp417311, ht := by decide },
  { original := ⟨35112, by norm_num⟩, p := 417317, hp := Block35072.hp417317, r := 56215, t := 221164, hrt := by decide, hc1 := Block35072.hc1417317, hpExp := Block35072.hpExp417317, ht := by decide },
  { original := ⟨35113, by norm_num⟩, p := 417331, hp := Block35072.hp417331, r := 198705, t := 3405, hrt := by decide, hc1 := Block35072.hc1417331, hpExp := Block35072.hpExp417331, ht := by decide },
  { original := ⟨35114, by norm_num⟩, p := 417331, hp := Block35072.hp417331, r := 222964, t := 202910, hrt := by decide, hc1 := Block35072.hc1417331, hpExp := Block35072.hpExp417331, ht := by decide },
  { original := ⟨35115, by norm_num⟩, p := 417331, hp := Block35072.hp417331, r := 297647, t := 211016, hrt := by decide, hc1 := Block35072.hc1417331, hpExp := Block35072.hpExp417331, ht := by decide },
  { original := ⟨35116, by norm_num⟩, p := 417371, hp := Block35072.hp417371, r := 290095, t := 397532, hrt := by decide, hc1 := Block35072.hc1417371, hpExp := Block35072.hpExp417371, ht := by decide },
  { original := ⟨35117, by norm_num⟩, p := 417377, hp := Block35072.hp417377, r := 115679, t := 23735, hrt := by decide, hc1 := Block35072.hc1417377, hpExp := Block35072.hpExp417377, ht := by decide },
  { original := ⟨35118, by norm_num⟩, p := 417379, hp := Block35072.hp417379, r := 1498, t := 125088, hrt := by decide, hc1 := Block35072.hc1417379, hpExp := Block35072.hpExp417379, ht := by decide },
  { original := ⟨35119, by norm_num⟩, p := 417383, hp := Block35072.hp417383, r := 98168, t := 76175, hrt := by decide, hc1 := Block35072.hc1417383, hpExp := Block35072.hpExp417383, ht := by decide },
  { original := ⟨35120, by norm_num⟩, p := 417419, hp := Block35072.hp417419, r := 382610, t := 225961, hrt := by decide, hc1 := Block35072.hc1417419, hpExp := Block35072.hpExp417419, ht := by decide },
  { original := ⟨35121, by norm_num⟩, p := 417437, hp := Block35072.hp417437, r := 43769, t := 191510, hrt := by decide, hc1 := Block35072.hc1417437, hpExp := Block35072.hpExp417437, ht := by decide },
  { original := ⟨35122, by norm_num⟩, p := 417451, hp := Block35072.hp417451, r := 172001, t := 388287, hrt := by decide, hc1 := Block35072.hc1417451, hpExp := Block35072.hpExp417451, ht := by decide },
  { original := ⟨35123, by norm_num⟩, p := 417457, hp := Block35072.hp417457, r := 59604, t := 68180, hrt := by decide, hc1 := Block35072.hc1417457, hpExp := Block35072.hpExp417457, ht := by decide },
  { original := ⟨35124, by norm_num⟩, p := 417493, hp := Block35072.hp417493, r := 123923, t := 108708, hrt := by decide, hc1 := Block35072.hc1417493, hpExp := Block35072.hpExp417493, ht := by decide },
  { original := ⟨35125, by norm_num⟩, p := 417509, hp := Block35072.hp417509, r := 68315, t := 211656, hrt := by decide, hc1 := Block35072.hc1417509, hpExp := Block35072.hpExp417509, ht := by decide },
  { original := ⟨35126, by norm_num⟩, p := 417511, hp := Block35072.hp417511, r := 308158, t := 217576, hrt := by decide, hc1 := Block35072.hc1417511, hpExp := Block35072.hpExp417511, ht := by decide },
  { original := ⟨35127, by norm_num⟩, p := 417553, hp := Block35072.hp417553, r := 362464, t := 193684, hrt := by decide, hc1 := Block35072.hc1417553, hpExp := Block35072.hpExp417553, ht := by decide },
  { original := ⟨35128, by norm_num⟩, p := 417577, hp := Block35072.hp417577, r := 58675, t := 37504, hrt := by decide, hc1 := Block35072.hc1417577, hpExp := Block35072.hpExp417577, ht := by decide },
  { original := ⟨35129, by norm_num⟩, p := 417581, hp := Block35072.hp417581, r := 321671, t := 381473, hrt := by decide, hc1 := Block35072.hc1417581, hpExp := Block35072.hpExp417581, ht := by decide },
  { original := ⟨35130, by norm_num⟩, p := 417617, hp := Block35072.hp417617, r := 36560, t := 255880, hrt := by decide, hc1 := Block35072.hc1417617, hpExp := Block35072.hpExp417617, ht := by decide },
  { original := ⟨35131, by norm_num⟩, p := 417623, hp := Block35072.hp417623, r := 345058, t := 55702, hrt := by decide, hc1 := Block35072.hc1417623, hpExp := Block35072.hpExp417623, ht := by decide },
  { original := ⟨35132, by norm_num⟩, p := 417631, hp := Block35072.hp417631, r := 238065, t := 252451, hrt := by decide, hc1 := Block35072.hc1417631, hpExp := Block35072.hpExp417631, ht := by decide },
  { original := ⟨35133, by norm_num⟩, p := 417643, hp := Block35072.hp417643, r := 362747, t := 124403, hrt := by decide, hc1 := Block35072.hc1417643, hpExp := Block35072.hpExp417643, ht := by decide },
  { original := ⟨35134, by norm_num⟩, p := 417649, hp := Block35072.hp417649, r := 180719, t := 108762, hrt := by decide, hc1 := Block35072.hc1417649, hpExp := Block35072.hpExp417649, ht := by decide },
  { original := ⟨35135, by norm_num⟩, p := 417671, hp := Block35072.hp417671, r := 265170, t := 41432, hrt := by decide, hc1 := Block35072.hc1417671, hpExp := Block35072.hpExp417671, ht := by decide },
  { original := ⟨35136, by norm_num⟩, p := 417691, hp := Block35072.hp417691, r := 410923, t := 171930, hrt := by decide, hc1 := Block35072.hc1417691, hpExp := Block35072.hpExp417691, ht := by decide },
  { original := ⟨35137, by norm_num⟩, p := 417721, hp := Block35072.hp417721, r := 345376, t := 397394, hrt := by decide, hc1 := Block35072.hc1417721, hpExp := Block35072.hpExp417721, ht := by decide },
  { original := ⟨35138, by norm_num⟩, p := 417731, hp := Block35072.hp417731, r := 200104, t := 377820, hrt := by decide, hc1 := Block35072.hc1417731, hpExp := Block35072.hpExp417731, ht := by decide },
  { original := ⟨35139, by norm_num⟩, p := 417737, hp := Block35072.hp417737, r := 65416, t := 255794, hrt := by decide, hc1 := Block35072.hc1417737, hpExp := Block35072.hpExp417737, ht := by decide },
  { original := ⟨35140, by norm_num⟩, p := 417751, hp := Block35072.hp417751, r := 230921, t := 110036, hrt := by decide, hc1 := Block35072.hc1417751, hpExp := Block35072.hpExp417751, ht := by decide },
  { original := ⟨35141, by norm_num⟩, p := 417751, hp := Block35072.hp417751, r := 281090, t := 380528, hrt := by decide, hc1 := Block35072.hc1417751, hpExp := Block35072.hpExp417751, ht := by decide },
  { original := ⟨35142, by norm_num⟩, p := 417751, hp := Block35072.hp417751, r := 362956, t := 344938, hrt := by decide, hc1 := Block35072.hc1417751, hpExp := Block35072.hpExp417751, ht := by decide },
  { original := ⟨35143, by norm_num⟩, p := 417763, hp := Block35072.hp417763, r := 343571, t := 192031, hrt := by decide, hc1 := Block35072.hc1417763, hpExp := Block35072.hpExp417763, ht := by decide },
  { original := ⟨35144, by norm_num⟩, p := 417793, hp := Block35072.hp417793, r := 65421, t := 380229, hrt := by decide, hc1 := Block35072.hc1417793, hpExp := Block35072.hpExp417793, ht := by decide },
  { original := ⟨35145, by norm_num⟩, p := 417793, hp := Block35072.hp417793, r := 157433, t := 388871, hrt := by decide, hc1 := Block35072.hc1417793, hpExp := Block35072.hpExp417793, ht := by decide },
  { original := ⟨35146, by norm_num⟩, p := 417793, hp := Block35072.hp417793, r := 369957, t := 66486, hrt := by decide, hc1 := Block35072.hc1417793, hpExp := Block35072.hpExp417793, ht := by decide },
  { original := ⟨35147, by norm_num⟩, p := 417821, hp := Block35072.hp417821, r := 236025, t := 65983, hrt := by decide, hc1 := Block35072.hc1417821, hpExp := Block35072.hpExp417821, ht := by decide },
  { original := ⟨35148, by norm_num⟩, p := 417839, hp := Block35072.hp417839, r := 10899, t := 295943, hrt := by decide, hc1 := Block35072.hc1417839, hpExp := Block35072.hpExp417839, ht := by decide },
  { original := ⟨35149, by norm_num⟩, p := 417863, hp := Block35072.hp417863, r := 113760, t := 243628, hrt := by decide, hc1 := Block35072.hc1417863, hpExp := Block35072.hpExp417863, ht := by decide },
  { original := ⟨35150, by norm_num⟩, p := 417869, hp := Block35072.hp417869, r := 318968, t := 223644, hrt := by decide, hc1 := Block35072.hc1417869, hpExp := Block35072.hpExp417869, ht := by decide },
  { original := ⟨35151, by norm_num⟩, p := 417881, hp := Block35072.hp417881, r := 23784, t := 36438, hrt := by decide, hc1 := Block35072.hc1417881, hpExp := Block35072.hpExp417881, ht := by decide },
  { original := ⟨35152, by norm_num⟩, p := 417883, hp := Block35072.hp417883, r := 331536, t := 89722, hrt := by decide, hc1 := Block35072.hc1417883, hpExp := Block35072.hpExp417883, ht := by decide },
  { original := ⟨35153, by norm_num⟩, p := 417899, hp := Block35072.hp417899, r := 289629, t := 167054, hrt := by decide, hc1 := Block35072.hc1417899, hpExp := Block35072.hpExp417899, ht := by decide },
  { original := ⟨35154, by norm_num⟩, p := 417941, hp := Block35072.hp417941, r := 36570, t := 266360, hrt := by decide, hc1 := Block35072.hc1417941, hpExp := Block35072.hpExp417941, ht := by decide },
  { original := ⟨35155, by norm_num⟩, p := 417953, hp := Block35072.hp417953, r := 174793, t := 23981, hrt := by decide, hc1 := Block35072.hc1417953, hpExp := Block35072.hpExp417953, ht := by decide },
  { original := ⟨35156, by norm_num⟩, p := 417953, hp := Block35072.hp417953, r := 323971, t := 391759, hrt := by decide, hc1 := Block35072.hc1417953, hpExp := Block35072.hpExp417953, ht := by decide },
  { original := ⟨35157, by norm_num⟩, p := 417953, hp := Block35072.hp417953, r := 364936, t := 2213, hrt := by decide, hc1 := Block35072.hc1417953, hpExp := Block35072.hpExp417953, ht := by decide },
  { original := ⟨35158, by norm_num⟩, p := 417959, hp := Block35072.hp417959, r := 71241, t := 111443, hrt := by decide, hc1 := Block35072.hc1417959, hpExp := Block35072.hpExp417959, ht := by decide },
  { original := ⟨35159, by norm_num⟩, p := 417983, hp := Block35072.hp417983, r := 271100, t := 293727, hrt := by decide, hc1 := Block35072.hc1417983, hpExp := Block35072.hpExp417983, ht := by decide },
  { original := ⟨35160, by norm_num⟩, p := 418007, hp := Block35072.hp418007, r := 25331, t := 3051, hrt := by decide, hc1 := Block35072.hc1418007, hpExp := Block35072.hpExp418007, ht := by decide },
  { original := ⟨35161, by norm_num⟩, p := 418007, hp := Block35072.hp418007, r := 48462, t := 17484, hrt := by decide, hc1 := Block35072.hc1418007, hpExp := Block35072.hpExp418007, ht := by decide },
  { original := ⟨35162, by norm_num⟩, p := 418007, hp := Block35072.hp418007, r := 65033, t := 397472, hrt := by decide, hc1 := Block35072.hc1418007, hpExp := Block35072.hpExp418007, ht := by decide },
  { original := ⟨35163, by norm_num⟩, p := 418051, hp := Block35072.hp418051, r := 89658, t := 83096, hrt := by decide, hc1 := Block35072.hc1418051, hpExp := Block35072.hpExp418051, ht := by decide },
  { original := ⟨35164, by norm_num⟩, p := 418051, hp := Block35072.hp418051, r := 264510, t := 222321, hrt := by decide, hc1 := Block35072.hc1418051, hpExp := Block35072.hpExp418051, ht := by decide },
  { original := ⟨35165, by norm_num⟩, p := 418051, hp := Block35072.hp418051, r := 295053, t := 112634, hrt := by decide, hc1 := Block35072.hc1418051, hpExp := Block35072.hpExp418051, ht := by decide },
  { original := ⟨35166, by norm_num⟩, p := 418069, hp := Block35072.hp418069, r := 291092, t := 350913, hrt := by decide, hc1 := Block35072.hc1418069, hpExp := Block35072.hpExp418069, ht := by decide },
  { original := ⟨35167, by norm_num⟩, p := 418073, hp := Block35072.hp418073, r := 109265, t := 230563, hrt := by decide, hc1 := Block35072.hc1418073, hpExp := Block35072.hpExp418073, ht := by decide },
  { original := ⟨35168, by norm_num⟩, p := 418079, hp := Block35072.hp418079, r := 59274, t := 92059, hrt := by decide, hc1 := Block35072.hc1418079, hpExp := Block35072.hpExp418079, ht := by decide },
  { original := ⟨35169, by norm_num⟩, p := 418087, hp := Block35072.hp418087, r := 154313, t := 102355, hrt := by decide, hc1 := Block35072.hc1418087, hpExp := Block35072.hpExp418087, ht := by decide },
  { original := ⟨35170, by norm_num⟩, p := 418087, hp := Block35072.hp418087, r := 247974, t := 376595, hrt := by decide, hc1 := Block35072.hc1418087, hpExp := Block35072.hpExp418087, ht := by decide },
  { original := ⟨35171, by norm_num⟩, p := 418087, hp := Block35072.hp418087, r := 265862, t := 357224, hrt := by decide, hc1 := Block35072.hc1418087, hpExp := Block35072.hpExp418087, ht := by decide },
  { original := ⟨35172, by norm_num⟩, p := 418129, hp := Block35072.hp418129, r := 365858, t := 78556, hrt := by decide, hc1 := Block35072.hc1418129, hpExp := Block35072.hpExp418129, ht := by decide },
  { original := ⟨35173, by norm_num⟩, p := 418177, hp := Block35072.hp418177, r := 24053, t := 7565, hrt := by decide, hc1 := Block35072.hc1418177, hpExp := Block35072.hpExp418177, ht := by decide },
  { original := ⟨35174, by norm_num⟩, p := 418189, hp := Block35072.hp418189, r := 66181, t := 325618, hrt := by decide, hc1 := Block35072.hc1418189, hpExp := Block35072.hpExp418189, ht := by decide },
  { original := ⟨35175, by norm_num⟩, p := 418199, hp := Block35072.hp418199, r := 123771, t := 347857, hrt := by decide, hc1 := Block35072.hc1418199, hpExp := Block35072.hpExp418199, ht := by decide },
  { original := ⟨35176, by norm_num⟩, p := 418273, hp := Block35072.hp418273, r := 300396, t := 285476, hrt := by decide, hc1 := Block35072.hc1418273, hpExp := Block35072.hpExp418273, ht := by decide },
  { original := ⟨35177, by norm_num⟩, p := 418279, hp := Block35072.hp418279, r := 203096, t := 45844, hrt := by decide, hc1 := Block35072.hc1418279, hpExp := Block35072.hpExp418279, ht := by decide },
  { original := ⟨35178, by norm_num⟩, p := 418303, hp := Block35072.hp418303, r := 174496, t := 398251, hrt := by decide, hc1 := Block35072.hc1418303, hpExp := Block35072.hpExp418303, ht := by decide },
  { original := ⟨35179, by norm_num⟩, p := 418321, hp := Block35072.hp418321, r := 118689, t := 61354, hrt := by decide, hc1 := Block35072.hc1418321, hpExp := Block35072.hpExp418321, ht := by decide },
  { original := ⟨35180, by norm_num⟩, p := 418331, hp := Block35072.hp418331, r := 237274, t := 30156, hrt := by decide, hc1 := Block35072.hc1418331, hpExp := Block35072.hpExp418331, ht := by decide },
  { original := ⟨35181, by norm_num⟩, p := 418339, hp := Block35072.hp418339, r := 287758, t := 36698, hrt := by decide, hc1 := Block35072.hc1418339, hpExp := Block35072.hpExp418339, ht := by decide },
  { original := ⟨35182, by norm_num⟩, p := 418343, hp := Block35072.hp418343, r := 404016, t := 400302, hrt := by decide, hc1 := Block35072.hc1418343, hpExp := Block35072.hpExp418343, ht := by decide },
  { original := ⟨35183, by norm_num⟩, p := 418349, hp := Block35072.hp418349, r := 23373, t := 248361, hrt := by decide, hc1 := Block35072.hc1418349, hpExp := Block35072.hpExp418349, ht := by decide },
  { original := ⟨35184, by norm_num⟩, p := 418349, hp := Block35072.hp418349, r := 64277, t := 40498, hrt := by decide, hc1 := Block35072.hc1418349, hpExp := Block35072.hpExp418349, ht := by decide },
  { original := ⟨35185, by norm_num⟩, p := 418349, hp := Block35072.hp418349, r := 107556, t := 129490, hrt := by decide, hc1 := Block35072.hc1418349, hpExp := Block35072.hpExp418349, ht := by decide },
  { original := ⟨35186, by norm_num⟩, p := 418373, hp := Block35072.hp418373, r := 19179, t := 232903, hrt := by decide, hc1 := Block35072.hc1418373, hpExp := Block35072.hpExp418373, ht := by decide },
  { original := ⟨35187, by norm_num⟩, p := 418391, hp := Block35072.hp418391, r := 194662, t := 255815, hrt := by decide, hc1 := Block35072.hc1418391, hpExp := Block35072.hpExp418391, ht := by decide },
  { original := ⟨35188, by norm_num⟩, p := 418423, hp := Block35072.hp418423, r := 151582, t := 34226, hrt := by decide, hc1 := Block35072.hc1418423, hpExp := Block35072.hpExp418423, ht := by decide },
  { original := ⟨35189, by norm_num⟩, p := 418427, hp := Block35072.hp418427, r := 33365, t := 381038, hrt := by decide, hc1 := Block35072.hc1418427, hpExp := Block35072.hpExp418427, ht := by decide },
  { original := ⟨35190, by norm_num⟩, p := 418471, hp := Block35072.hp418471, r := 191293, t := 68566, hrt := by decide, hc1 := Block35072.hc1418471, hpExp := Block35072.hpExp418471, ht := by decide },
  { original := ⟨35191, by norm_num⟩, p := 418493, hp := Block35072.hp418493, r := 171148, t := 367904, hrt := by decide, hc1 := Block35072.hc1418493, hpExp := Block35072.hpExp418493, ht := by decide },
  { original := ⟨35192, by norm_num⟩, p := 418511, hp := Block35072.hp418511, r := 109332, t := 147912, hrt := by decide, hc1 := Block35072.hc1418511, hpExp := Block35072.hpExp418511, ht := by decide },
  { original := ⟨35193, by norm_num⟩, p := 418559, hp := Block35072.hp418559, r := 411024, t := 160099, hrt := by decide, hc1 := Block35072.hc1418559, hpExp := Block35072.hpExp418559, ht := by decide },
  { original := ⟨35194, by norm_num⟩, p := 418597, hp := Block35072.hp418597, r := 232794, t := 197829, hrt := by decide, hc1 := Block35072.hc1418597, hpExp := Block35072.hpExp418597, ht := by decide },
  { original := ⟨35195, by norm_num⟩, p := 418601, hp := Block35072.hp418601, r := 233519, t := 99609, hrt := by decide, hc1 := Block35072.hc1418601, hpExp := Block35072.hpExp418601, ht := by decide },
  { original := ⟨35196, by norm_num⟩, p := 418601, hp := Block35072.hp418601, r := 268329, t := 146269, hrt := by decide, hc1 := Block35072.hc1418601, hpExp := Block35072.hpExp418601, ht := by decide },
  { original := ⟨35197, by norm_num⟩, p := 418601, hp := Block35072.hp418601, r := 382981, t := 172723, hrt := by decide, hc1 := Block35072.hc1418601, hpExp := Block35072.hpExp418601, ht := by decide },
  { original := ⟨35198, by norm_num⟩, p := 418603, hp := Block35072.hp418603, r := 200548, t := 362643, hrt := by decide, hc1 := Block35072.hc1418603, hpExp := Block35072.hpExp418603, ht := by decide },
  { original := ⟨35199, by norm_num⟩, p := 418631, hp := Block35072.hp418631, r := 337570, t := 356745, hrt := by decide, hc1 := Block35072.hc1418631, hpExp := Block35072.hpExp418631, ht := by decide },
  { original := ⟨35200, by norm_num⟩, p := 418633, hp := Block35072.hp418633, r := 65307, t := 221411, hrt := by decide, hc1 := Block35072.hc1418633, hpExp := Block35072.hpExp418633, ht := by decide },
  { original := ⟨35201, by norm_num⟩, p := 418657, hp := Block35072.hp418657, r := 145621, t := 203437, hrt := by decide, hc1 := Block35072.hc1418657, hpExp := Block35072.hpExp418657, ht := by decide },
  { original := ⟨35202, by norm_num⟩, p := 418667, hp := Block35072.hp418667, r := 392121, t := 40334, hrt := by decide, hc1 := Block35072.hc1418667, hpExp := Block35072.hpExp418667, ht := by decide },
  { original := ⟨35203, by norm_num⟩, p := 418699, hp := Block35072.hp418699, r := 334457, t := 375026, hrt := by decide, hc1 := Block35072.hc1418699, hpExp := Block35072.hpExp418699, ht := by decide },
  { original := ⟨35204, by norm_num⟩, p := 418751, hp := Block35072.hp418751, r := 215737, t := 46738, hrt := by decide, hc1 := Block35072.hc1418751, hpExp := Block35072.hpExp418751, ht := by decide },
  { original := ⟨35205, by norm_num⟩, p := 418751, hp := Block35072.hp418751, r := 240195, t := 160088, hrt := by decide, hc1 := Block35072.hc1418751, hpExp := Block35072.hpExp418751, ht := by decide },
  { original := ⟨35206, by norm_num⟩, p := 418751, hp := Block35072.hp418751, r := 411913, t := 211925, hrt := by decide, hc1 := Block35072.hc1418751, hpExp := Block35072.hpExp418751, ht := by decide },
  { original := ⟨35207, by norm_num⟩, p := 418787, hp := Block35072.hp418787, r := 299601, t := 166958, hrt := by decide, hc1 := Block35072.hc1418787, hpExp := Block35072.hpExp418787, ht := by decide },
  { original := ⟨35208, by norm_num⟩, p := 418799, hp := Block35072.hp418799, r := 107980, t := 267931, hrt := by decide, hc1 := Block35072.hc1418799, hpExp := Block35072.hpExp418799, ht := by decide },
  { original := ⟨35209, by norm_num⟩, p := 418813, hp := Block35072.hp418813, r := 59566, t := 178231, hrt := by decide, hc1 := Block35072.hc1418813, hpExp := Block35072.hpExp418813, ht := by decide },
  { original := ⟨35210, by norm_num⟩, p := 418813, hp := Block35072.hp418813, r := 136482, t := 381275, hrt := by decide, hc1 := Block35072.hc1418813, hpExp := Block35072.hpExp418813, ht := by decide },
  { original := ⟨35211, by norm_num⟩, p := 418813, hp := Block35072.hp418813, r := 261363, t := 278120, hrt := by decide, hc1 := Block35072.hc1418813, hpExp := Block35072.hpExp418813, ht := by decide },
  { original := ⟨35212, by norm_num⟩, p := 418843, hp := Block35072.hp418843, r := 331276, t := 290372, hrt := by decide, hc1 := Block35072.hc1418843, hpExp := Block35072.hpExp418843, ht := by decide },
  { original := ⟨35213, by norm_num⟩, p := 418849, hp := Block35072.hp418849, r := 125716, t := 98990, hrt := by decide, hc1 := Block35072.hc1418849, hpExp := Block35072.hpExp418849, ht := by decide },
  { original := ⟨35214, by norm_num⟩, p := 418861, hp := Block35072.hp418861, r := 329172, t := 300554, hrt := by decide, hc1 := Block35072.hc1418861, hpExp := Block35072.hpExp418861, ht := by decide },
  { original := ⟨35215, by norm_num⟩, p := 418861, hp := Block35072.hp418861, r := 380613, t := 116160, hrt := by decide, hc1 := Block35072.hc1418861, hpExp := Block35072.hpExp418861, ht := by decide },
  { original := ⟨35216, by norm_num⟩, p := 418861, hp := Block35072.hp418861, r := 413017, t := 2147, hrt := by decide, hc1 := Block35072.hc1418861, hpExp := Block35072.hpExp418861, ht := by decide },
  { original := ⟨35217, by norm_num⟩, p := 418867, hp := Block35072.hp418867, r := 324008, t := 345651, hrt := by decide, hc1 := Block35072.hc1418867, hpExp := Block35072.hpExp418867, ht := by decide },
  { original := ⟨35218, by norm_num⟩, p := 418871, hp := Block35072.hp418871, r := 124186, t := 233116, hrt := by decide, hc1 := Block35072.hc1418871, hpExp := Block35072.hpExp418871, ht := by decide },
  { original := ⟨35219, by norm_num⟩, p := 418883, hp := Block35072.hp418883, r := 140827, t := 257070, hrt := by decide, hc1 := Block35072.hc1418883, hpExp := Block35072.hpExp418883, ht := by decide },
  { original := ⟨35220, by norm_num⟩, p := 418921, hp := Block35072.hp418921, r := 335157, t := 376027, hrt := by decide, hc1 := Block35072.hc1418921, hpExp := Block35072.hpExp418921, ht := by decide },
  { original := ⟨35221, by norm_num⟩, p := 418927, hp := Block35072.hp418927, r := 321707, t := 344717, hrt := by decide, hc1 := Block35072.hc1418927, hpExp := Block35072.hpExp418927, ht := by decide },
  { original := ⟨35222, by norm_num⟩, p := 418933, hp := Block35072.hp418933, r := 400107, t := 307323, hrt := by decide, hc1 := Block35072.hc1418933, hpExp := Block35072.hpExp418933, ht := by decide },
  { original := ⟨35223, by norm_num⟩, p := 418939, hp := Block35072.hp418939, r := 109696, t := 240929, hrt := by decide, hc1 := Block35072.hc1418939, hpExp := Block35072.hpExp418939, ht := by decide },
  { original := ⟨35224, by norm_num⟩, p := 418961, hp := Block35072.hp418961, r := 132606, t := 107871, hrt := by decide, hc1 := Block35072.hc1418961, hpExp := Block35072.hpExp418961, ht := by decide },
  { original := ⟨35225, by norm_num⟩, p := 418961, hp := Block35072.hp418961, r := 192625, t := 63063, hrt := by decide, hc1 := Block35072.hc1418961, hpExp := Block35072.hpExp418961, ht := by decide },
  { original := ⟨35226, by norm_num⟩, p := 418961, hp := Block35072.hp418961, r := 272313, t := 248027, hrt := by decide, hc1 := Block35072.hc1418961, hpExp := Block35072.hpExp418961, ht := by decide },
  { original := ⟨35227, by norm_num⟩, p := 418981, hp := Block35072.hp418981, r := 304790, t := 248227, hrt := by decide, hc1 := Block35072.hc1418981, hpExp := Block35072.hpExp418981, ht := by decide },
  { original := ⟨35228, by norm_num⟩, p := 418987, hp := Block35072.hp418987, r := 93867, t := 21025, hrt := by decide, hc1 := Block35072.hc1418987, hpExp := Block35072.hpExp418987, ht := by decide },
  { original := ⟨35229, by norm_num⟩, p := 418993, hp := Block35072.hp418993, r := 100348, t := 308123, hrt := by decide, hc1 := Block35072.hc1418993, hpExp := Block35072.hpExp418993, ht := by decide },
  { original := ⟨35230, by norm_num⟩, p := 418993, hp := Block35072.hp418993, r := 116275, t := 53146, hrt := by decide, hc1 := Block35072.hc1418993, hpExp := Block35072.hpExp418993, ht := by decide },
  { original := ⟨35231, by norm_num⟩, p := 418993, hp := Block35072.hp418993, r := 120812, t := 57724, hrt := by decide, hc1 := Block35072.hc1418993, hpExp := Block35072.hpExp418993, ht := by decide },
  { original := ⟨35232, by norm_num⟩, p := 418997, hp := Block35072.hp418997, r := 253030, t := 85672, hrt := by decide, hc1 := Block35072.hc1418997, hpExp := Block35072.hpExp418997, ht := by decide },
  { original := ⟨35233, by norm_num⟩, p := 419047, hp := Block35072.hp419047, r := 404165, t := 302313, hrt := by decide, hc1 := Block35072.hc1419047, hpExp := Block35072.hpExp419047, ht := by decide },
  { original := ⟨35234, by norm_num⟩, p := 419057, hp := Block35072.hp419057, r := 394379, t := 236226, hrt := by decide, hc1 := Block35072.hc1419057, hpExp := Block35072.hpExp419057, ht := by decide },
  { original := ⟨35235, by norm_num⟩, p := 419087, hp := Block35072.hp419087, r := 161715, t := 160447, hrt := by decide, hc1 := Block35072.hc1419087, hpExp := Block35072.hpExp419087, ht := by decide },
  { original := ⟨35236, by norm_num⟩, p := 419141, hp := Block35072.hp419141, r := 7557, t := 359847, hrt := by decide, hc1 := Block35072.hc1419141, hpExp := Block35072.hpExp419141, ht := by decide },
  { original := ⟨35237, by norm_num⟩, p := 419147, hp := Block35072.hp419147, r := 209515, t := 282641, hrt := by decide, hc1 := Block35072.hc1419147, hpExp := Block35072.hpExp419147, ht := by decide },
  { original := ⟨35238, by norm_num⟩, p := 419161, hp := Block35072.hp419161, r := 391985, t := 334175, hrt := by decide, hc1 := Block35072.hc1419161, hpExp := Block35072.hpExp419161, ht := by decide },
  { original := ⟨35239, by norm_num⟩, p := 419183, hp := Block35072.hp419183, r := 64645, t := 276807, hrt := by decide, hc1 := Block35072.hc1419183, hpExp := Block35072.hpExp419183, ht := by decide },
  { original := ⟨35240, by norm_num⟩, p := 419189, hp := Block35072.hp419189, r := 225609, t := 357200, hrt := by decide, hc1 := Block35072.hc1419189, hpExp := Block35072.hpExp419189, ht := by decide },
  { original := ⟨35241, by norm_num⟩, p := 419191, hp := Block35072.hp419191, r := 138278, t := 341384, hrt := by decide, hc1 := Block35072.hc1419191, hpExp := Block35072.hpExp419191, ht := by decide },
  { original := ⟨35242, by norm_num⟩, p := 419201, hp := Block35072.hp419201, r := 300355, t := 121402, hrt := by decide, hc1 := Block35072.hc1419201, hpExp := Block35072.hpExp419201, ht := by decide },
  { original := ⟨35243, by norm_num⟩, p := 419249, hp := Block35072.hp419249, r := 153102, t := 278857, hrt := by decide, hc1 := Block35072.hc1419249, hpExp := Block35072.hpExp419249, ht := by decide },
  { original := ⟨35244, by norm_num⟩, p := 419249, hp := Block35072.hp419249, r := 173774, t := 176168, hrt := by decide, hc1 := Block35072.hc1419249, hpExp := Block35072.hpExp419249, ht := by decide },
  { original := ⟨35245, by norm_num⟩, p := 419249, hp := Block35072.hp419249, r := 335961, t := 383473, hrt := by decide, hc1 := Block35072.hc1419249, hpExp := Block35072.hpExp419249, ht := by decide },
  { original := ⟨35246, by norm_num⟩, p := 419261, hp := Block35072.hp419261, r := 180841, t := 248597, hrt := by decide, hc1 := Block35072.hc1419261, hpExp := Block35072.hpExp419261, ht := by decide },
  { original := ⟨35247, by norm_num⟩, p := 419281, hp := Block35072.hp419281, r := 273399, t := 277084, hrt := by decide, hc1 := Block35072.hc1419281, hpExp := Block35072.hpExp419281, ht := by decide },
  { original := ⟨35248, by norm_num⟩, p := 419291, hp := Block35072.hp419291, r := 339674, t := 234333, hrt := by decide, hc1 := Block35072.hc1419291, hpExp := Block35072.hpExp419291, ht := by decide },
  { original := ⟨35249, by norm_num⟩, p := 419297, hp := Block35072.hp419297, r := 87635, t := 142033, hrt := by decide, hc1 := Block35072.hc1419297, hpExp := Block35072.hpExp419297, ht := by decide },
  { original := ⟨35250, by norm_num⟩, p := 419303, hp := Block35072.hp419303, r := 26132, t := 383455, hrt := by decide, hc1 := Block35072.hc1419303, hpExp := Block35072.hpExp419303, ht := by decide },
  { original := ⟨35251, by norm_num⟩, p := 419303, hp := Block35072.hp419303, r := 194485, t := 101647, hrt := by decide, hc1 := Block35072.hc1419303, hpExp := Block35072.hpExp419303, ht := by decide },
  { original := ⟨35252, by norm_num⟩, p := 419303, hp := Block35072.hp419303, r := 208514, t := 353504, hrt := by decide, hc1 := Block35072.hc1419303, hpExp := Block35072.hpExp419303, ht := by decide },
  { original := ⟨35253, by norm_num⟩, p := 419317, hp := Block35072.hp419317, r := 55466, t := 56486, hrt := by decide, hc1 := Block35072.hc1419317, hpExp := Block35072.hpExp419317, ht := by decide },
  { original := ⟨35254, by norm_num⟩, p := 419351, hp := Block35072.hp419351, r := 243355, t := 297477, hrt := by decide, hc1 := Block35072.hc1419351, hpExp := Block35072.hpExp419351, ht := by decide },
  { original := ⟨35255, by norm_num⟩, p := 419383, hp := Block35072.hp419383, r := 110425, t := 120798, hrt := by decide, hc1 := Block35072.hc1419383, hpExp := Block35072.hpExp419383, ht := by decide },
  { original := ⟨35256, by norm_num⟩, p := 419417, hp := Block35072.hp419417, r := 75766, t := 268771, hrt := by decide, hc1 := Block35072.hc1419417, hpExp := Block35072.hpExp419417, ht := by decide },
  { original := ⟨35257, by norm_num⟩, p := 419417, hp := Block35072.hp419417, r := 152964, t := 201626, hrt := by decide, hc1 := Block35072.hc1419417, hpExp := Block35072.hpExp419417, ht := by decide },
  { original := ⟨35258, by norm_num⟩, p := 419417, hp := Block35072.hp419417, r := 402826, t := 368437, hrt := by decide, hc1 := Block35072.hc1419417, hpExp := Block35072.hpExp419417, ht := by decide },
  { original := ⟨35259, by norm_num⟩, p := 419429, hp := Block35072.hp419429, r := 138919, t := 206388, hrt := by decide, hc1 := Block35072.hc1419429, hpExp := Block35072.hpExp419429, ht := by decide },
  { original := ⟨35260, by norm_num⟩, p := 419429, hp := Block35072.hp419429, r := 301344, t := 13707, hrt := by decide, hc1 := Block35072.hc1419429, hpExp := Block35072.hpExp419429, ht := by decide },
  { original := ⟨35261, by norm_num⟩, p := 419429, hp := Block35072.hp419429, r := 355456, t := 199334, hrt := by decide, hc1 := Block35072.hc1419429, hpExp := Block35072.hpExp419429, ht := by decide },
  { original := ⟨35262, by norm_num⟩, p := 419443, hp := Block35072.hp419443, r := 257258, t := 64217, hrt := by decide, hc1 := Block35072.hc1419443, hpExp := Block35072.hpExp419443, ht := by decide },
  { original := ⟨35263, by norm_num⟩, p := 419459, hp := Block35072.hp419459, r := 418706, t := 395715, hrt := by decide, hc1 := Block35072.hc1419459, hpExp := Block35072.hpExp419459, ht := by decide },
  { original := ⟨35264, by norm_num⟩, p := 419467, hp := Block35072.hp419467, r := 296250, t := 82113, hrt := by decide, hc1 := Block35072.hc1419467, hpExp := Block35072.hpExp419467, ht := by decide },
  { original := ⟨35265, by norm_num⟩, p := 419477, hp := Block35072.hp419477, r := 111634, t := 220261, hrt := by decide, hc1 := Block35072.hc1419477, hpExp := Block35072.hpExp419477, ht := by decide },
  { original := ⟨35266, by norm_num⟩, p := 419513, hp := Block35072.hp419513, r := 346606, t := 178284, hrt := by decide, hc1 := Block35072.hc1419513, hpExp := Block35072.hpExp419513, ht := by decide },
  { original := ⟨35267, by norm_num⟩, p := 419527, hp := Block35072.hp419527, r := 64214, t := 330314, hrt := by decide, hc1 := Block35072.hc1419527, hpExp := Block35072.hpExp419527, ht := by decide },
  { original := ⟨35268, by norm_num⟩, p := 419537, hp := Block35072.hp419537, r := 189981, t := 140887, hrt := by decide, hc1 := Block35072.hc1419537, hpExp := Block35072.hpExp419537, ht := by decide },
  { original := ⟨35269, by norm_num⟩, p := 419537, hp := Block35072.hp419537, r := 220554, t := 344301, hrt := by decide, hc1 := Block35072.hc1419537, hpExp := Block35072.hpExp419537, ht := by decide },
  { original := ⟨35270, by norm_num⟩, p := 419537, hp := Block35072.hp419537, r := 371316, t := 353886, hrt := by decide, hc1 := Block35072.hc1419537, hpExp := Block35072.hpExp419537, ht := by decide },
  { original := ⟨35271, by norm_num⟩, p := 419563, hp := Block35072.hp419563, r := 364025, t := 75822, hrt := by decide, hc1 := Block35072.hc1419563, hpExp := Block35072.hpExp419563, ht := by decide },
  { original := ⟨35272, by norm_num⟩, p := 419567, hp := Block35072.hp419567, r := 80274, t := 184656, hrt := by decide, hc1 := Block35072.hc1419567, hpExp := Block35072.hpExp419567, ht := by decide },
  { original := ⟨35273, by norm_num⟩, p := 419579, hp := Block35072.hp419579, r := 386118, t := 67286, hrt := by decide, hc1 := Block35072.hc1419579, hpExp := Block35072.hpExp419579, ht := by decide },
  { original := ⟨35274, by norm_num⟩, p := 419591, hp := Block35072.hp419591, r := 342166, t := 148412, hrt := by decide, hc1 := Block35072.hc1419591, hpExp := Block35072.hpExp419591, ht := by decide },
  { original := ⟨35275, by norm_num⟩, p := 419599, hp := Block35072.hp419599, r := 164807, t := 110301, hrt := by decide, hc1 := Block35072.hc1419599, hpExp := Block35072.hpExp419599, ht := by decide },
  { original := ⟨35276, by norm_num⟩, p := 419603, hp := Block35072.hp419603, r := 224042, t := 77975, hrt := by decide, hc1 := Block35072.hc1419603, hpExp := Block35072.hpExp419603, ht := by decide },
  { original := ⟨35277, by norm_num⟩, p := 419603, hp := Block35072.hp419603, r := 297334, t := 404823, hrt := by decide, hc1 := Block35072.hc1419603, hpExp := Block35072.hpExp419603, ht := by decide },
  { original := ⟨35278, by norm_num⟩, p := 419603, hp := Block35072.hp419603, r := 330840, t := 356408, hrt := by decide, hc1 := Block35072.hc1419603, hpExp := Block35072.hpExp419603, ht := by decide },
  { original := ⟨35279, by norm_num⟩, p := 419609, hp := Block35072.hp419609, r := 363629, t := 11614, hrt := by decide, hc1 := Block35072.hc1419609, hpExp := Block35072.hpExp419609, ht := by decide },
  { original := ⟨35280, by norm_num⟩, p := 419623, hp := Block35072.hp419623, r := 344167, t := 257052, hrt := by decide, hc1 := Block35072.hc1419623, hpExp := Block35072.hpExp419623, ht := by decide },
  { original := ⟨35281, by norm_num⟩, p := 419651, hp := Block35072.hp419651, r := 89257, t := 32666, hrt := by decide, hc1 := Block35072.hc1419651, hpExp := Block35072.hpExp419651, ht := by decide },
  { original := ⟨35282, by norm_num⟩, p := 419651, hp := Block35072.hp419651, r := 132347, t := 91252, hrt := by decide, hc1 := Block35072.hc1419651, hpExp := Block35072.hpExp419651, ht := by decide },
  { original := ⟨35283, by norm_num⟩, p := 419651, hp := Block35072.hp419651, r := 280336, t := 295733, hrt := by decide, hc1 := Block35072.hc1419651, hpExp := Block35072.hpExp419651, ht := by decide },
  { original := ⟨35284, by norm_num⟩, p := 419693, hp := Block35072.hp419693, r := 234719, t := 26158, hrt := by decide, hc1 := Block35072.hc1419693, hpExp := Block35072.hpExp419693, ht := by decide },
  { original := ⟨35285, by norm_num⟩, p := 419701, hp := Block35072.hp419701, r := 160383, t := 22181, hrt := by decide, hc1 := Block35072.hc1419701, hpExp := Block35072.hpExp419701, ht := by decide },
  { original := ⟨35286, by norm_num⟩, p := 419743, hp := Block35072.hp419743, r := 286087, t := 201639, hrt := by decide, hc1 := Block35072.hc1419743, hpExp := Block35072.hpExp419743, ht := by decide },
  { original := ⟨35287, by norm_num⟩, p := 419777, hp := Block35072.hp419777, r := 320698, t := 59711, hrt := by decide, hc1 := Block35072.hc1419777, hpExp := Block35072.hpExp419777, ht := by decide },
  { original := ⟨35288, by norm_num⟩, p := 419789, hp := Block35072.hp419789, r := 410812, t := 228240, hrt := by decide, hc1 := Block35072.hc1419789, hpExp := Block35072.hpExp419789, ht := by decide },
  { original := ⟨35289, by norm_num⟩, p := 419803, hp := Block35072.hp419803, r := 44444, t := 310175, hrt := by decide, hc1 := Block35072.hc1419803, hpExp := Block35072.hpExp419803, ht := by decide },
  { original := ⟨35290, by norm_num⟩, p := 419827, hp := Block35072.hp419827, r := 352759, t := 82611, hrt := by decide, hc1 := Block35072.hc1419827, hpExp := Block35072.hpExp419827, ht := by decide },
  { original := ⟨35291, by norm_num⟩, p := 419831, hp := Block35072.hp419831, r := 43864, t := 309561, hrt := by decide, hc1 := Block35072.hc1419831, hpExp := Block35072.hpExp419831, ht := by decide },
  { original := ⟨35292, by norm_num⟩, p := 419873, hp := Block35072.hp419873, r := 155954, t := 268920, hrt := by decide, hc1 := Block35072.hc1419873, hpExp := Block35072.hpExp419873, ht := by decide },
  { original := ⟨35293, by norm_num⟩, p := 419893, hp := Block35072.hp419893, r := 213572, t := 70126, hrt := by decide, hc1 := Block35072.hc1419893, hpExp := Block35072.hpExp419893, ht := by decide },
  { original := ⟨35294, by norm_num⟩, p := 419921, hp := Block35072.hp419921, r := 227544, t := 10716, hrt := by decide, hc1 := Block35072.hc1419921, hpExp := Block35072.hpExp419921, ht := by decide },
  { original := ⟨35295, by norm_num⟩, p := 419927, hp := Block35072.hp419927, r := 362501, t := 188309, hrt := by decide, hc1 := Block35072.hc1419927, hpExp := Block35072.hpExp419927, ht := by decide },
  { original := ⟨35296, by norm_num⟩, p := 419929, hp := Block35072.hp419929, r := 150908, t := 47453, hrt := by decide, hc1 := Block35072.hc1419929, hpExp := Block35072.hpExp419929, ht := by decide },
  { original := ⟨35297, by norm_num⟩, p := 419953, hp := Block35072.hp419953, r := 359807, t := 242850, hrt := by decide, hc1 := Block35072.hc1419953, hpExp := Block35072.hpExp419953, ht := by decide },
  { original := ⟨35298, by norm_num⟩, p := 419999, hp := Block35072.hp419999, r := 172956, t := 23736, hrt := by decide, hc1 := Block35072.hc1419999, hpExp := Block35072.hpExp419999, ht := by decide },
  { original := ⟨35299, by norm_num⟩, p := 420029, hp := Block35072.hp420029, r := 401467, t := 171014, hrt := by decide, hc1 := Block35072.hc1420029, hpExp := Block35072.hpExp420029, ht := by decide },
  { original := ⟨35300, by norm_num⟩, p := 420037, hp := Block35072.hp420037, r := 225901, t := 54512, hrt := by decide, hc1 := Block35072.hc1420037, hpExp := Block35072.hpExp420037, ht := by decide },
  { original := ⟨35301, by norm_num⟩, p := 420041, hp := Block35072.hp420041, r := 293858, t := 112343, hrt := by decide, hc1 := Block35072.hc1420041, hpExp := Block35072.hpExp420041, ht := by decide },
  { original := ⟨35302, by norm_num⟩, p := 420097, hp := Block35072.hp420097, r := 153952, t := 151058, hrt := by decide, hc1 := Block35072.hc1420097, hpExp := Block35072.hpExp420097, ht := by decide },
  { original := ⟨35303, by norm_num⟩, p := 420103, hp := Block35072.hp420103, r := 161350, t := 89631, hrt := by decide, hc1 := Block35072.hc1420103, hpExp := Block35072.hpExp420103, ht := by decide },
  { original := ⟨35304, by norm_num⟩, p := 420149, hp := Block35072.hp420149, r := 402507, t := 204027, hrt := by decide, hc1 := Block35072.hc1420149, hpExp := Block35072.hpExp420149, ht := by decide },
  { original := ⟨35305, by norm_num⟩, p := 420193, hp := Block35072.hp420193, r := 47451, t := 153876, hrt := by decide, hc1 := Block35072.hc1420193, hpExp := Block35072.hpExp420193, ht := by decide },
  { original := ⟨35306, by norm_num⟩, p := 420221, hp := Block35072.hp420221, r := 146175, t := 244873, hrt := by decide, hc1 := Block35072.hc1420221, hpExp := Block35072.hpExp420221, ht := by decide },
  { original := ⟨35307, by norm_num⟩, p := 420241, hp := Block35072.hp420241, r := 159174, t := 25434, hrt := by decide, hc1 := Block35072.hc1420241, hpExp := Block35072.hpExp420241, ht := by decide },
  { original := ⟨35308, by norm_num⟩, p := 420269, hp := Block35072.hp420269, r := 318890, t := 166171, hrt := by decide, hc1 := Block35072.hc1420269, hpExp := Block35072.hpExp420269, ht := by decide },
  { original := ⟨35309, by norm_num⟩, p := 420269, hp := Block35072.hp420269, r := 363006, t := 62976, hrt := by decide, hc1 := Block35072.hc1420269, hpExp := Block35072.hpExp420269, ht := by decide },
  { original := ⟨35310, by norm_num⟩, p := 420269, hp := Block35072.hp420269, r := 390750, t := 191122, hrt := by decide, hc1 := Block35072.hc1420269, hpExp := Block35072.hpExp420269, ht := by decide },
  { original := ⟨35311, by norm_num⟩, p := 420271, hp := Block35072.hp420271, r := 175523, t := 175211, hrt := by decide, hc1 := Block35072.hc1420271, hpExp := Block35072.hpExp420271, ht := by decide },
  { original := ⟨35312, by norm_num⟩, p := 420293, hp := Block35072.hp420293, r := 309958, t := 361688, hrt := by decide, hc1 := Block35072.hc1420293, hpExp := Block35072.hpExp420293, ht := by decide },
  { original := ⟨35313, by norm_num⟩, p := 420307, hp := Block35072.hp420307, r := 139211, t := 4375, hrt := by decide, hc1 := Block35072.hc1420307, hpExp := Block35072.hpExp420307, ht := by decide },
  { original := ⟨35314, by norm_num⟩, p := 420313, hp := Block35072.hp420313, r := 121441, t := 345769, hrt := by decide, hc1 := Block35072.hc1420313, hpExp := Block35072.hpExp420313, ht := by decide },
  { original := ⟨35315, by norm_num⟩, p := 420313, hp := Block35072.hp420313, r := 257073, t := 245840, hrt := by decide, hc1 := Block35072.hc1420313, hpExp := Block35072.hpExp420313, ht := by decide },
  { original := ⟨35316, by norm_num⟩, p := 420313, hp := Block35072.hp420313, r := 319941, t := 249017, hrt := by decide, hc1 := Block35072.hc1420313, hpExp := Block35072.hpExp420313, ht := by decide },
  { original := ⟨35317, by norm_num⟩, p := 420323, hp := Block35072.hp420323, r := 124018, t := 348458, hrt := by decide, hc1 := Block35072.hc1420323, hpExp := Block35072.hpExp420323, ht := by decide },
  { original := ⟨35318, by norm_num⟩, p := 420331, hp := Block35072.hp420331, r := 23688, t := 351775, hrt := by decide, hc1 := Block35072.hc1420331, hpExp := Block35072.hpExp420331, ht := by decide },
  { original := ⟨35319, by norm_num⟩, p := 420331, hp := Block35072.hp420331, r := 68754, t := 255707, hrt := by decide, hc1 := Block35072.hc1420331, hpExp := Block35072.hpExp420331, ht := by decide },
  { original := ⟨35320, by norm_num⟩, p := 420331, hp := Block35072.hp420331, r := 151051, t := 233180, hrt := by decide, hc1 := Block35072.hc1420331, hpExp := Block35072.hpExp420331, ht := by decide },
  { original := ⟨35321, by norm_num⟩, p := 420349, hp := Block35072.hp420349, r := 347203, t := 45243, hrt := by decide, hc1 := Block35072.hc1420349, hpExp := Block35072.hpExp420349, ht := by decide },
  { original := ⟨35322, by norm_num⟩, p := 420349, hp := Block35072.hp420349, r := 391723, t := 159819, hrt := by decide, hc1 := Block35072.hc1420349, hpExp := Block35072.hpExp420349, ht := by decide },
  { original := ⟨35323, by norm_num⟩, p := 420349, hp := Block35072.hp420349, r := 392320, t := 215287, hrt := by decide, hc1 := Block35072.hc1420349, hpExp := Block35072.hpExp420349, ht := by decide },
  { original := ⟨35324, by norm_num⟩, p := 420353, hp := Block35072.hp420353, r := 19688, t := 324532, hrt := by decide, hc1 := Block35072.hc1420353, hpExp := Block35072.hpExp420353, ht := by decide },
  { original := ⟨35325, by norm_num⟩, p := 420367, hp := Block35072.hp420367, r := 246918, t := 28591, hrt := by decide, hc1 := Block35072.hc1420367, hpExp := Block35072.hpExp420367, ht := by decide },
  { original := ⟨35326, by norm_num⟩, p := 420383, hp := Block35072.hp420383, r := 396659, t := 249387, hrt := by decide, hc1 := Block35072.hc1420383, hpExp := Block35072.hpExp420383, ht := by decide },
  { original := ⟨35327, by norm_num⟩, p := 420467, hp := Block35072.hp420467, r := 489, t := 392826, hrt := by decide, hc1 := Block35072.hc1420467, hpExp := Block35072.hpExp420467, ht := by decide },
  { original := ⟨35328, by norm_num⟩, p := 420467, hp := Block35072.hp420467, r := 147870, t := 3284, hrt := by decide, hc1 := Block35072.hc1420467, hpExp := Block35072.hpExp420467, ht := by decide },
  { original := ⟨35329, by norm_num⟩, p := 420467, hp := Block35072.hp420467, r := 365037, t := 24357, hrt := by decide, hc1 := Block35072.hc1420467, hpExp := Block35072.hpExp420467, ht := by decide },
  { original := ⟨35330, by norm_num⟩, p := 420479, hp := Block35072.hp420479, r := 152199, t := 327851, hrt := by decide, hc1 := Block35072.hc1420479, hpExp := Block35072.hpExp420479, ht := by decide },
  { original := ⟨35331, by norm_num⟩, p := 420479, hp := Block35072.hp420479, r := 242611, t := 50627, hrt := by decide, hc1 := Block35072.hc1420479, hpExp := Block35072.hpExp420479, ht := by decide },
  { original := ⟨35332, by norm_num⟩, p := 420479, hp := Block35072.hp420479, r := 366485, t := 42001, hrt := by decide, hc1 := Block35072.hc1420479, hpExp := Block35072.hpExp420479, ht := by decide },
  { original := ⟨35333, by norm_num⟩, p := 420499, hp := Block35072.hp420499, r := 150465, t := 274580, hrt := by decide, hc1 := Block35072.hc1420499, hpExp := Block35072.hpExp420499, ht := by decide },
  { original := ⟨35334, by norm_num⟩, p := 420503, hp := Block35072.hp420503, r := 128920, t := 165122, hrt := by decide, hc1 := Block35072.hc1420503, hpExp := Block35072.hpExp420503, ht := by decide },
  { original := ⟨35335, by norm_num⟩, p := 420503, hp := Block35072.hp420503, r := 325189, t := 27128, hrt := by decide, hc1 := Block35072.hc1420503, hpExp := Block35072.hpExp420503, ht := by decide },
  { original := ⟨35336, by norm_num⟩, p := 420503, hp := Block35072.hp420503, r := 411738, t := 228253, hrt := by decide, hc1 := Block35072.hc1420503, hpExp := Block35072.hpExp420503, ht := by decide },
  { original := ⟨35337, by norm_num⟩, p := 420557, hp := Block35072.hp420557, r := 253382, t := 262265, hrt := by decide, hc1 := Block35072.hc1420557, hpExp := Block35072.hpExp420557, ht := by decide },
  { original := ⟨35338, by norm_num⟩, p := 420569, hp := Block35072.hp420569, r := 229889, t := 131365, hrt := by decide, hc1 := Block35072.hc1420569, hpExp := Block35072.hpExp420569, ht := by decide },
  { original := ⟨35339, by norm_num⟩, p := 420569, hp := Block35072.hp420569, r := 353927, t := 272345, hrt := by decide, hc1 := Block35072.hc1420569, hpExp := Block35072.hpExp420569, ht := by decide },
  { original := ⟨35340, by norm_num⟩, p := 420569, hp := Block35072.hp420569, r := 411806, t := 16859, hrt := by decide, hc1 := Block35072.hc1420569, hpExp := Block35072.hpExp420569, ht := by decide },
  { original := ⟨35341, by norm_num⟩, p := 420571, hp := Block35072.hp420571, r := 82882, t := 159401, hrt := by decide, hc1 := Block35072.hc1420571, hpExp := Block35072.hpExp420571, ht := by decide },
  { original := ⟨35342, by norm_num⟩, p := 420599, hp := Block35072.hp420599, r := 67943, t := 281157, hrt := by decide, hc1 := Block35072.hc1420599, hpExp := Block35072.hpExp420599, ht := by decide },
  { original := ⟨35343, by norm_num⟩, p := 420613, hp := Block35072.hp420613, r := 86222, t := 337650, hrt := by decide, hc1 := Block35072.hc1420613, hpExp := Block35072.hpExp420613, ht := by decide },
  { original := ⟨35344, by norm_num⟩, p := 420613, hp := Block35072.hp420613, r := 144671, t := 148008, hrt := by decide, hc1 := Block35072.hc1420613, hpExp := Block35072.hpExp420613, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime35072 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert35072 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert35072_original : CertSeq 35072 cert35072 := by intro i; fin_cases i <;> rfl

theorem cert35072_rawRoot (i : Fin 256) : rawEval (cert35072 i).p (cert35072 i).r = 0 := by
  exact cert_rawRoot (cert35072 i)

@[simp] theorem prime35072_absNorm (i : Fin 256) :
    (prime35072 i).asIdeal.absNorm = (cert35072 i).p := by
  simp [prime35072]

@[simp] theorem prime35072_inertiaDeg (i : Fin 256) :
    (prime35072 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime35072]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert35072_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert35072_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime35072_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime35072_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
