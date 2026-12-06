import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block73984
theorem hp938537 : Nat.Prime 938537 := by norm_num
theorem hc1938537 : (K28Cubic.c1 : ZMod 938537) ≠ 0 := by decide
theorem hpExp938537 : ¬ 938537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 938537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp938563 : Nat.Prime 938563 := by norm_num
theorem hc1938563 : (K28Cubic.c1 : ZMod 938563) ≠ 0 := by decide
theorem hpExp938563 : ¬ 938563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 938563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp938569 : Nat.Prime 938569 := by norm_num
theorem hc1938569 : (K28Cubic.c1 : ZMod 938569) ≠ 0 := by decide
theorem hpExp938569 : ¬ 938569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 938569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp938573 : Nat.Prime 938573 := by norm_num
theorem hc1938573 : (K28Cubic.c1 : ZMod 938573) ≠ 0 := by decide
theorem hpExp938573 : ¬ 938573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 938573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp938591 : Nat.Prime 938591 := by norm_num
theorem hc1938591 : (K28Cubic.c1 : ZMod 938591) ≠ 0 := by decide
theorem hpExp938591 : ¬ 938591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 938591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp938611 : Nat.Prime 938611 := by norm_num
theorem hc1938611 : (K28Cubic.c1 : ZMod 938611) ≠ 0 := by decide
theorem hpExp938611 : ¬ 938611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 938611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp938617 : Nat.Prime 938617 := by norm_num
theorem hc1938617 : (K28Cubic.c1 : ZMod 938617) ≠ 0 := by decide
theorem hpExp938617 : ¬ 938617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 938617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp938659 : Nat.Prime 938659 := by norm_num
theorem hc1938659 : (K28Cubic.c1 : ZMod 938659) ≠ 0 := by decide
theorem hpExp938659 : ¬ 938659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 938659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp938677 : Nat.Prime 938677 := by norm_num
theorem hc1938677 : (K28Cubic.c1 : ZMod 938677) ≠ 0 := by decide
theorem hpExp938677 : ¬ 938677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 938677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp938681 : Nat.Prime 938681 := by norm_num
theorem hc1938681 : (K28Cubic.c1 : ZMod 938681) ≠ 0 := by decide
theorem hpExp938681 : ¬ 938681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 938681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp938713 : Nat.Prime 938713 := by norm_num
theorem hc1938713 : (K28Cubic.c1 : ZMod 938713) ≠ 0 := by decide
theorem hpExp938713 : ¬ 938713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 938713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp938747 : Nat.Prime 938747 := by norm_num
theorem hc1938747 : (K28Cubic.c1 : ZMod 938747) ≠ 0 := by decide
theorem hpExp938747 : ¬ 938747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 938747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp938761 : Nat.Prime 938761 := by norm_num
theorem hc1938761 : (K28Cubic.c1 : ZMod 938761) ≠ 0 := by decide
theorem hpExp938761 : ¬ 938761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 938761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp938831 : Nat.Prime 938831 := by norm_num
theorem hc1938831 : (K28Cubic.c1 : ZMod 938831) ≠ 0 := by decide
theorem hpExp938831 : ¬ 938831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 938831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp938857 : Nat.Prime 938857 := by norm_num
theorem hc1938857 : (K28Cubic.c1 : ZMod 938857) ≠ 0 := by decide
theorem hpExp938857 : ¬ 938857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 938857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp938879 : Nat.Prime 938879 := by norm_num
theorem hc1938879 : (K28Cubic.c1 : ZMod 938879) ≠ 0 := by decide
theorem hpExp938879 : ¬ 938879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 938879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp938921 : Nat.Prime 938921 := by norm_num
theorem hc1938921 : (K28Cubic.c1 : ZMod 938921) ≠ 0 := by decide
theorem hpExp938921 : ¬ 938921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 938921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp938939 : Nat.Prime 938939 := by norm_num
theorem hc1938939 : (K28Cubic.c1 : ZMod 938939) ≠ 0 := by decide
theorem hpExp938939 : ¬ 938939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 938939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp938947 : Nat.Prime 938947 := by norm_num
theorem hc1938947 : (K28Cubic.c1 : ZMod 938947) ≠ 0 := by decide
theorem hpExp938947 : ¬ 938947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 938947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp938953 : Nat.Prime 938953 := by norm_num
theorem hc1938953 : (K28Cubic.c1 : ZMod 938953) ≠ 0 := by decide
theorem hpExp938953 : ¬ 938953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 938953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp938963 : Nat.Prime 938963 := by norm_num
theorem hc1938963 : (K28Cubic.c1 : ZMod 938963) ≠ 0 := by decide
theorem hpExp938963 : ¬ 938963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 938963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp938969 : Nat.Prime 938969 := by norm_num
theorem hc1938969 : (K28Cubic.c1 : ZMod 938969) ≠ 0 := by decide
theorem hpExp938969 : ¬ 938969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 938969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp938981 : Nat.Prime 938981 := by norm_num
theorem hc1938981 : (K28Cubic.c1 : ZMod 938981) ≠ 0 := by decide
theorem hpExp938981 : ¬ 938981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 938981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp938983 : Nat.Prime 938983 := by norm_num
theorem hc1938983 : (K28Cubic.c1 : ZMod 938983) ≠ 0 := by decide
theorem hpExp938983 : ¬ 938983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 938983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp938989 : Nat.Prime 938989 := by norm_num
theorem hc1938989 : (K28Cubic.c1 : ZMod 938989) ≠ 0 := by decide
theorem hpExp938989 : ¬ 938989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 938989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp939007 : Nat.Prime 939007 := by norm_num
theorem hc1939007 : (K28Cubic.c1 : ZMod 939007) ≠ 0 := by decide
theorem hpExp939007 : ¬ 939007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 939007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp939011 : Nat.Prime 939011 := by norm_num
theorem hc1939011 : (K28Cubic.c1 : ZMod 939011) ≠ 0 := by decide
theorem hpExp939011 : ¬ 939011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 939011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp939019 : Nat.Prime 939019 := by norm_num
theorem hc1939019 : (K28Cubic.c1 : ZMod 939019) ≠ 0 := by decide
theorem hpExp939019 : ¬ 939019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 939019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp939061 : Nat.Prime 939061 := by norm_num
theorem hc1939061 : (K28Cubic.c1 : ZMod 939061) ≠ 0 := by decide
theorem hpExp939061 : ¬ 939061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 939061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp939089 : Nat.Prime 939089 := by norm_num
theorem hc1939089 : (K28Cubic.c1 : ZMod 939089) ≠ 0 := by decide
theorem hpExp939089 : ¬ 939089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 939089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp939109 : Nat.Prime 939109 := by norm_num
theorem hc1939109 : (K28Cubic.c1 : ZMod 939109) ≠ 0 := by decide
theorem hpExp939109 : ¬ 939109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 939109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp939119 : Nat.Prime 939119 := by norm_num
theorem hc1939119 : (K28Cubic.c1 : ZMod 939119) ≠ 0 := by decide
theorem hpExp939119 : ¬ 939119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 939119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp939121 : Nat.Prime 939121 := by norm_num
theorem hc1939121 : (K28Cubic.c1 : ZMod 939121) ≠ 0 := by decide
theorem hpExp939121 : ¬ 939121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 939121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp939157 : Nat.Prime 939157 := by norm_num
theorem hc1939157 : (K28Cubic.c1 : ZMod 939157) ≠ 0 := by decide
theorem hpExp939157 : ¬ 939157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 939157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp939167 : Nat.Prime 939167 := by norm_num
theorem hc1939167 : (K28Cubic.c1 : ZMod 939167) ≠ 0 := by decide
theorem hpExp939167 : ¬ 939167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 939167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp939181 : Nat.Prime 939181 := by norm_num
theorem hc1939181 : (K28Cubic.c1 : ZMod 939181) ≠ 0 := by decide
theorem hpExp939181 : ¬ 939181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 939181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp939203 : Nat.Prime 939203 := by norm_num
theorem hc1939203 : (K28Cubic.c1 : ZMod 939203) ≠ 0 := by decide
theorem hpExp939203 : ¬ 939203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 939203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp939247 : Nat.Prime 939247 := by norm_num
theorem hc1939247 : (K28Cubic.c1 : ZMod 939247) ≠ 0 := by decide
theorem hpExp939247 : ¬ 939247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 939247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp939287 : Nat.Prime 939287 := by norm_num
theorem hc1939287 : (K28Cubic.c1 : ZMod 939287) ≠ 0 := by decide
theorem hpExp939287 : ¬ 939287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 939287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp939317 : Nat.Prime 939317 := by norm_num
theorem hc1939317 : (K28Cubic.c1 : ZMod 939317) ≠ 0 := by decide
theorem hpExp939317 : ¬ 939317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 939317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp939347 : Nat.Prime 939347 := by norm_num
theorem hc1939347 : (K28Cubic.c1 : ZMod 939347) ≠ 0 := by decide
theorem hpExp939347 : ¬ 939347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 939347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp939359 : Nat.Prime 939359 := by norm_num
theorem hc1939359 : (K28Cubic.c1 : ZMod 939359) ≠ 0 := by decide
theorem hpExp939359 : ¬ 939359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 939359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp939361 : Nat.Prime 939361 := by norm_num
theorem hc1939361 : (K28Cubic.c1 : ZMod 939361) ≠ 0 := by decide
theorem hpExp939361 : ¬ 939361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 939361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp939377 : Nat.Prime 939377 := by norm_num
theorem hc1939377 : (K28Cubic.c1 : ZMod 939377) ≠ 0 := by decide
theorem hpExp939377 : ¬ 939377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 939377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp939391 : Nat.Prime 939391 := by norm_num
theorem hc1939391 : (K28Cubic.c1 : ZMod 939391) ≠ 0 := by decide
theorem hpExp939391 : ¬ 939391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 939391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp939431 : Nat.Prime 939431 := by norm_num
theorem hc1939431 : (K28Cubic.c1 : ZMod 939431) ≠ 0 := by decide
theorem hpExp939431 : ¬ 939431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 939431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp939439 : Nat.Prime 939439 := by norm_num
theorem hc1939439 : (K28Cubic.c1 : ZMod 939439) ≠ 0 := by decide
theorem hpExp939439 : ¬ 939439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 939439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp939443 : Nat.Prime 939443 := by norm_num
theorem hc1939443 : (K28Cubic.c1 : ZMod 939443) ≠ 0 := by decide
theorem hpExp939443 : ¬ 939443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 939443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp939469 : Nat.Prime 939469 := by norm_num
theorem hc1939469 : (K28Cubic.c1 : ZMod 939469) ≠ 0 := by decide
theorem hpExp939469 : ¬ 939469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 939469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp939487 : Nat.Prime 939487 := by norm_num
theorem hc1939487 : (K28Cubic.c1 : ZMod 939487) ≠ 0 := by decide
theorem hpExp939487 : ¬ 939487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 939487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp939511 : Nat.Prime 939511 := by norm_num
theorem hc1939511 : (K28Cubic.c1 : ZMod 939511) ≠ 0 := by decide
theorem hpExp939511 : ¬ 939511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 939511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp939551 : Nat.Prime 939551 := by norm_num
theorem hc1939551 : (K28Cubic.c1 : ZMod 939551) ≠ 0 := by decide
theorem hpExp939551 : ¬ 939551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 939551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp939581 : Nat.Prime 939581 := by norm_num
theorem hc1939581 : (K28Cubic.c1 : ZMod 939581) ≠ 0 := by decide
theorem hpExp939581 : ¬ 939581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 939581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp939599 : Nat.Prime 939599 := by norm_num
theorem hc1939599 : (K28Cubic.c1 : ZMod 939599) ≠ 0 := by decide
theorem hpExp939599 : ¬ 939599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 939599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp939611 : Nat.Prime 939611 := by norm_num
theorem hc1939611 : (K28Cubic.c1 : ZMod 939611) ≠ 0 := by decide
theorem hpExp939611 : ¬ 939611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 939611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp939613 : Nat.Prime 939613 := by norm_num
theorem hc1939613 : (K28Cubic.c1 : ZMod 939613) ≠ 0 := by decide
theorem hpExp939613 : ¬ 939613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 939613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp939623 : Nat.Prime 939623 := by norm_num
theorem hc1939623 : (K28Cubic.c1 : ZMod 939623) ≠ 0 := by decide
theorem hpExp939623 : ¬ 939623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 939623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp939649 : Nat.Prime 939649 := by norm_num
theorem hc1939649 : (K28Cubic.c1 : ZMod 939649) ≠ 0 := by decide
theorem hpExp939649 : ¬ 939649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 939649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp939661 : Nat.Prime 939661 := by norm_num
theorem hc1939661 : (K28Cubic.c1 : ZMod 939661) ≠ 0 := by decide
theorem hpExp939661 : ¬ 939661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 939661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp939707 : Nat.Prime 939707 := by norm_num
theorem hc1939707 : (K28Cubic.c1 : ZMod 939707) ≠ 0 := by decide
theorem hpExp939707 : ¬ 939707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 939707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp939713 : Nat.Prime 939713 := by norm_num
theorem hc1939713 : (K28Cubic.c1 : ZMod 939713) ≠ 0 := by decide
theorem hpExp939713 : ¬ 939713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 939713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp939737 : Nat.Prime 939737 := by norm_num
theorem hc1939737 : (K28Cubic.c1 : ZMod 939737) ≠ 0 := by decide
theorem hpExp939737 : ¬ 939737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 939737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp939749 : Nat.Prime 939749 := by norm_num
theorem hc1939749 : (K28Cubic.c1 : ZMod 939749) ≠ 0 := by decide
theorem hpExp939749 : ¬ 939749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 939749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp939767 : Nat.Prime 939767 := by norm_num
theorem hc1939767 : (K28Cubic.c1 : ZMod 939767) ≠ 0 := by decide
theorem hpExp939767 : ¬ 939767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 939767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp939769 : Nat.Prime 939769 := by norm_num
theorem hc1939769 : (K28Cubic.c1 : ZMod 939769) ≠ 0 := by decide
theorem hpExp939769 : ¬ 939769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 939769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp939773 : Nat.Prime 939773 := by norm_num
theorem hc1939773 : (K28Cubic.c1 : ZMod 939773) ≠ 0 := by decide
theorem hpExp939773 : ¬ 939773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 939773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp939791 : Nat.Prime 939791 := by norm_num
theorem hc1939791 : (K28Cubic.c1 : ZMod 939791) ≠ 0 := by decide
theorem hpExp939791 : ¬ 939791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 939791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp939793 : Nat.Prime 939793 := by norm_num
theorem hc1939793 : (K28Cubic.c1 : ZMod 939793) ≠ 0 := by decide
theorem hpExp939793 : ¬ 939793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 939793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp939823 : Nat.Prime 939823 := by norm_num
theorem hc1939823 : (K28Cubic.c1 : ZMod 939823) ≠ 0 := by decide
theorem hpExp939823 : ¬ 939823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 939823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp939847 : Nat.Prime 939847 := by norm_num
theorem hc1939847 : (K28Cubic.c1 : ZMod 939847) ≠ 0 := by decide
theorem hpExp939847 : ¬ 939847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 939847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp939853 : Nat.Prime 939853 := by norm_num
theorem hc1939853 : (K28Cubic.c1 : ZMod 939853) ≠ 0 := by decide
theorem hpExp939853 : ¬ 939853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 939853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp939871 : Nat.Prime 939871 := by norm_num
theorem hc1939871 : (K28Cubic.c1 : ZMod 939871) ≠ 0 := by decide
theorem hpExp939871 : ¬ 939871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 939871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp939881 : Nat.Prime 939881 := by norm_num
theorem hc1939881 : (K28Cubic.c1 : ZMod 939881) ≠ 0 := by decide
theorem hpExp939881 : ¬ 939881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 939881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp939901 : Nat.Prime 939901 := by norm_num
theorem hc1939901 : (K28Cubic.c1 : ZMod 939901) ≠ 0 := by decide
theorem hpExp939901 : ¬ 939901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 939901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp939923 : Nat.Prime 939923 := by norm_num
theorem hc1939923 : (K28Cubic.c1 : ZMod 939923) ≠ 0 := by decide
theorem hpExp939923 : ¬ 939923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 939923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp939931 : Nat.Prime 939931 := by norm_num
theorem hc1939931 : (K28Cubic.c1 : ZMod 939931) ≠ 0 := by decide
theorem hpExp939931 : ¬ 939931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 939931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp939971 : Nat.Prime 939971 := by norm_num
theorem hc1939971 : (K28Cubic.c1 : ZMod 939971) ≠ 0 := by decide
theorem hpExp939971 : ¬ 939971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 939971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp939973 : Nat.Prime 939973 := by norm_num
theorem hc1939973 : (K28Cubic.c1 : ZMod 939973) ≠ 0 := by decide
theorem hpExp939973 : ¬ 939973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 939973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp939997 : Nat.Prime 939997 := by norm_num
theorem hc1939997 : (K28Cubic.c1 : ZMod 939997) ≠ 0 := by decide
theorem hpExp939997 : ¬ 939997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 939997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp940001 : Nat.Prime 940001 := by norm_num
theorem hc1940001 : (K28Cubic.c1 : ZMod 940001) ≠ 0 := by decide
theorem hpExp940001 : ¬ 940001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 940001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp940031 : Nat.Prime 940031 := by norm_num
theorem hc1940031 : (K28Cubic.c1 : ZMod 940031) ≠ 0 := by decide
theorem hpExp940031 : ¬ 940031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 940031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp940067 : Nat.Prime 940067 := by norm_num
theorem hc1940067 : (K28Cubic.c1 : ZMod 940067) ≠ 0 := by decide
theorem hpExp940067 : ¬ 940067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 940067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp940073 : Nat.Prime 940073 := by norm_num
theorem hc1940073 : (K28Cubic.c1 : ZMod 940073) ≠ 0 := by decide
theorem hpExp940073 : ¬ 940073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 940073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp940087 : Nat.Prime 940087 := by norm_num
theorem hc1940087 : (K28Cubic.c1 : ZMod 940087) ≠ 0 := by decide
theorem hpExp940087 : ¬ 940087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 940087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp940097 : Nat.Prime 940097 := by norm_num
theorem hc1940097 : (K28Cubic.c1 : ZMod 940097) ≠ 0 := by decide
theorem hpExp940097 : ¬ 940097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 940097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp940157 : Nat.Prime 940157 := by norm_num
theorem hc1940157 : (K28Cubic.c1 : ZMod 940157) ≠ 0 := by decide
theorem hpExp940157 : ¬ 940157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 940157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp940201 : Nat.Prime 940201 := by norm_num
theorem hc1940201 : (K28Cubic.c1 : ZMod 940201) ≠ 0 := by decide
theorem hpExp940201 : ¬ 940201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 940201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp940223 : Nat.Prime 940223 := by norm_num
theorem hc1940223 : (K28Cubic.c1 : ZMod 940223) ≠ 0 := by decide
theorem hpExp940223 : ¬ 940223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 940223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp940249 : Nat.Prime 940249 := by norm_num
theorem hc1940249 : (K28Cubic.c1 : ZMod 940249) ≠ 0 := by decide
theorem hpExp940249 : ¬ 940249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 940249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp940259 : Nat.Prime 940259 := by norm_num
theorem hc1940259 : (K28Cubic.c1 : ZMod 940259) ≠ 0 := by decide
theorem hpExp940259 : ¬ 940259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 940259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp940297 : Nat.Prime 940297 := by norm_num
theorem hc1940297 : (K28Cubic.c1 : ZMod 940297) ≠ 0 := by decide
theorem hpExp940297 : ¬ 940297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 940297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp940301 : Nat.Prime 940301 := by norm_num
theorem hc1940301 : (K28Cubic.c1 : ZMod 940301) ≠ 0 := by decide
theorem hpExp940301 : ¬ 940301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 940301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp940319 : Nat.Prime 940319 := by norm_num
theorem hc1940319 : (K28Cubic.c1 : ZMod 940319) ≠ 0 := by decide
theorem hpExp940319 : ¬ 940319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 940319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp940327 : Nat.Prime 940327 := by norm_num
theorem hc1940327 : (K28Cubic.c1 : ZMod 940327) ≠ 0 := by decide
theorem hpExp940327 : ¬ 940327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 940327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp940361 : Nat.Prime 940361 := by norm_num
theorem hc1940361 : (K28Cubic.c1 : ZMod 940361) ≠ 0 := by decide
theorem hpExp940361 : ¬ 940361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 940361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp940399 : Nat.Prime 940399 := by norm_num
theorem hc1940399 : (K28Cubic.c1 : ZMod 940399) ≠ 0 := by decide
theorem hpExp940399 : ¬ 940399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 940399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp940469 : Nat.Prime 940469 := by norm_num
theorem hc1940469 : (K28Cubic.c1 : ZMod 940469) ≠ 0 := by decide
theorem hpExp940469 : ¬ 940469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 940469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp940477 : Nat.Prime 940477 := by norm_num
theorem hc1940477 : (K28Cubic.c1 : ZMod 940477) ≠ 0 := by decide
theorem hpExp940477 : ¬ 940477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 940477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp940483 : Nat.Prime 940483 := by norm_num
theorem hc1940483 : (K28Cubic.c1 : ZMod 940483) ≠ 0 := by decide
theorem hpExp940483 : ¬ 940483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 940483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp940501 : Nat.Prime 940501 := by norm_num
theorem hc1940501 : (K28Cubic.c1 : ZMod 940501) ≠ 0 := by decide
theorem hpExp940501 : ¬ 940501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 940501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp940523 : Nat.Prime 940523 := by norm_num
theorem hc1940523 : (K28Cubic.c1 : ZMod 940523) ≠ 0 := by decide
theorem hpExp940523 : ¬ 940523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 940523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp940529 : Nat.Prime 940529 := by norm_num
theorem hc1940529 : (K28Cubic.c1 : ZMod 940529) ≠ 0 := by decide
theorem hpExp940529 : ¬ 940529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 940529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp940531 : Nat.Prime 940531 := by norm_num
theorem hc1940531 : (K28Cubic.c1 : ZMod 940531) ≠ 0 := by decide
theorem hpExp940531 : ¬ 940531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 940531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp940543 : Nat.Prime 940543 := by norm_num
theorem hc1940543 : (K28Cubic.c1 : ZMod 940543) ≠ 0 := by decide
theorem hpExp940543 : ¬ 940543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 940543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp940547 : Nat.Prime 940547 := by norm_num
theorem hc1940547 : (K28Cubic.c1 : ZMod 940547) ≠ 0 := by decide
theorem hpExp940547 : ¬ 940547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 940547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp940553 : Nat.Prime 940553 := by norm_num
theorem hc1940553 : (K28Cubic.c1 : ZMod 940553) ≠ 0 := by decide
theorem hpExp940553 : ¬ 940553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 940553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp940607 : Nat.Prime 940607 := by norm_num
theorem hc1940607 : (K28Cubic.c1 : ZMod 940607) ≠ 0 := by decide
theorem hpExp940607 : ¬ 940607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 940607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp940619 : Nat.Prime 940619 := by norm_num
theorem hc1940619 : (K28Cubic.c1 : ZMod 940619) ≠ 0 := by decide
theorem hpExp940619 : ¬ 940619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 940619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp940649 : Nat.Prime 940649 := by norm_num
theorem hc1940649 : (K28Cubic.c1 : ZMod 940649) ≠ 0 := by decide
theorem hpExp940649 : ¬ 940649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 940649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp940669 : Nat.Prime 940669 := by norm_num
theorem hc1940669 : (K28Cubic.c1 : ZMod 940669) ≠ 0 := by decide
theorem hpExp940669 : ¬ 940669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 940669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp940691 : Nat.Prime 940691 := by norm_num
theorem hc1940691 : (K28Cubic.c1 : ZMod 940691) ≠ 0 := by decide
theorem hpExp940691 : ¬ 940691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 940691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp940703 : Nat.Prime 940703 := by norm_num
theorem hc1940703 : (K28Cubic.c1 : ZMod 940703) ≠ 0 := by decide
theorem hpExp940703 : ¬ 940703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 940703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp940721 : Nat.Prime 940721 := by norm_num
theorem hc1940721 : (K28Cubic.c1 : ZMod 940721) ≠ 0 := by decide
theorem hpExp940721 : ¬ 940721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 940721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp940759 : Nat.Prime 940759 := by norm_num
theorem hc1940759 : (K28Cubic.c1 : ZMod 940759) ≠ 0 := by decide
theorem hpExp940759 : ¬ 940759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 940759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp940783 : Nat.Prime 940783 := by norm_num
theorem hc1940783 : (K28Cubic.c1 : ZMod 940783) ≠ 0 := by decide
theorem hpExp940783 : ¬ 940783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 940783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp940801 : Nat.Prime 940801 := by norm_num
theorem hc1940801 : (K28Cubic.c1 : ZMod 940801) ≠ 0 := by decide
theorem hpExp940801 : ¬ 940801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 940801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp940813 : Nat.Prime 940813 := by norm_num
theorem hc1940813 : (K28Cubic.c1 : ZMod 940813) ≠ 0 := by decide
theorem hpExp940813 : ¬ 940813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 940813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp940817 : Nat.Prime 940817 := by norm_num
theorem hc1940817 : (K28Cubic.c1 : ZMod 940817) ≠ 0 := by decide
theorem hpExp940817 : ¬ 940817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 940817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp940903 : Nat.Prime 940903 := by norm_num
theorem hc1940903 : (K28Cubic.c1 : ZMod 940903) ≠ 0 := by decide
theorem hpExp940903 : ¬ 940903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 940903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp940913 : Nat.Prime 940913 := by norm_num
theorem hc1940913 : (K28Cubic.c1 : ZMod 940913) ≠ 0 := by decide
theorem hpExp940913 : ¬ 940913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 940913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp940921 : Nat.Prime 940921 := by norm_num
theorem hc1940921 : (K28Cubic.c1 : ZMod 940921) ≠ 0 := by decide
theorem hpExp940921 : ¬ 940921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 940921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp940931 : Nat.Prime 940931 := by norm_num
theorem hc1940931 : (K28Cubic.c1 : ZMod 940931) ≠ 0 := by decide
theorem hpExp940931 : ¬ 940931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 940931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp940993 : Nat.Prime 940993 := by norm_num
theorem hc1940993 : (K28Cubic.c1 : ZMod 940993) ≠ 0 := by decide
theorem hpExp940993 : ¬ 940993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 940993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp941009 : Nat.Prime 941009 := by norm_num
theorem hc1941009 : (K28Cubic.c1 : ZMod 941009) ≠ 0 := by decide
theorem hpExp941009 : ¬ 941009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 941009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp941011 : Nat.Prime 941011 := by norm_num
theorem hc1941011 : (K28Cubic.c1 : ZMod 941011) ≠ 0 := by decide
theorem hpExp941011 : ¬ 941011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 941011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp941027 : Nat.Prime 941027 := by norm_num
theorem hc1941027 : (K28Cubic.c1 : ZMod 941027) ≠ 0 := by decide
theorem hpExp941027 : ¬ 941027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 941027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp941041 : Nat.Prime 941041 := by norm_num
theorem hc1941041 : (K28Cubic.c1 : ZMod 941041) ≠ 0 := by decide
theorem hpExp941041 : ¬ 941041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 941041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp941093 : Nat.Prime 941093 := by norm_num
theorem hc1941093 : (K28Cubic.c1 : ZMod 941093) ≠ 0 := by decide
theorem hpExp941093 : ¬ 941093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 941093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp941119 : Nat.Prime 941119 := by norm_num
theorem hc1941119 : (K28Cubic.c1 : ZMod 941119) ≠ 0 := by decide
theorem hpExp941119 : ¬ 941119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 941119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp941123 : Nat.Prime 941123 := by norm_num
theorem hc1941123 : (K28Cubic.c1 : ZMod 941123) ≠ 0 := by decide
theorem hpExp941123 : ¬ 941123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 941123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp941179 : Nat.Prime 941179 := by norm_num
theorem hc1941179 : (K28Cubic.c1 : ZMod 941179) ≠ 0 := by decide
theorem hpExp941179 : ¬ 941179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 941179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp941201 : Nat.Prime 941201 := by norm_num
theorem hc1941201 : (K28Cubic.c1 : ZMod 941201) ≠ 0 := by decide
theorem hpExp941201 : ¬ 941201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 941201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp941207 : Nat.Prime 941207 := by norm_num
theorem hc1941207 : (K28Cubic.c1 : ZMod 941207) ≠ 0 := by decide
theorem hpExp941207 : ¬ 941207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 941207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp941209 : Nat.Prime 941209 := by norm_num
theorem hc1941209 : (K28Cubic.c1 : ZMod 941209) ≠ 0 := by decide
theorem hpExp941209 : ¬ 941209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 941209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp941251 : Nat.Prime 941251 := by norm_num
theorem hc1941251 : (K28Cubic.c1 : ZMod 941251) ≠ 0 := by decide
theorem hpExp941251 : ¬ 941251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 941251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp941263 : Nat.Prime 941263 := by norm_num
theorem hc1941263 : (K28Cubic.c1 : ZMod 941263) ≠ 0 := by decide
theorem hpExp941263 : ¬ 941263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 941263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp941267 : Nat.Prime 941267 := by norm_num
theorem hc1941267 : (K28Cubic.c1 : ZMod 941267) ≠ 0 := by decide
theorem hpExp941267 : ¬ 941267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 941267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp941323 : Nat.Prime 941323 := by norm_num
theorem hc1941323 : (K28Cubic.c1 : ZMod 941323) ≠ 0 := by decide
theorem hpExp941323 : ¬ 941323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 941323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp941351 : Nat.Prime 941351 := by norm_num
theorem hc1941351 : (K28Cubic.c1 : ZMod 941351) ≠ 0 := by decide
theorem hpExp941351 : ¬ 941351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 941351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp941429 : Nat.Prime 941429 := by norm_num
theorem hc1941429 : (K28Cubic.c1 : ZMod 941429) ≠ 0 := by decide
theorem hpExp941429 : ¬ 941429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 941429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp941441 : Nat.Prime 941441 := by norm_num
theorem hc1941441 : (K28Cubic.c1 : ZMod 941441) ≠ 0 := by decide
theorem hpExp941441 : ¬ 941441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 941441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp941453 : Nat.Prime 941453 := by norm_num
theorem hc1941453 : (K28Cubic.c1 : ZMod 941453) ≠ 0 := by decide
theorem hpExp941453 : ¬ 941453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 941453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp941461 : Nat.Prime 941461 := by norm_num
theorem hc1941461 : (K28Cubic.c1 : ZMod 941461) ≠ 0 := by decide
theorem hpExp941461 : ¬ 941461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 941461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp941467 : Nat.Prime 941467 := by norm_num
theorem hc1941467 : (K28Cubic.c1 : ZMod 941467) ≠ 0 := by decide
theorem hpExp941467 : ¬ 941467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 941467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp941471 : Nat.Prime 941471 := by norm_num
theorem hc1941471 : (K28Cubic.c1 : ZMod 941471) ≠ 0 := by decide
theorem hpExp941471 : ¬ 941471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 941471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp941489 : Nat.Prime 941489 := by norm_num
theorem hc1941489 : (K28Cubic.c1 : ZMod 941489) ≠ 0 := by decide
theorem hpExp941489 : ¬ 941489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 941489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp941503 : Nat.Prime 941503 := by norm_num
theorem hc1941503 : (K28Cubic.c1 : ZMod 941503) ≠ 0 := by decide
theorem hpExp941503 : ¬ 941503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 941503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp941509 : Nat.Prime 941509 := by norm_num
theorem hc1941509 : (K28Cubic.c1 : ZMod 941509) ≠ 0 := by decide
theorem hpExp941509 : ¬ 941509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 941509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp941513 : Nat.Prime 941513 := by norm_num
theorem hc1941513 : (K28Cubic.c1 : ZMod 941513) ≠ 0 := by decide
theorem hpExp941513 : ¬ 941513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 941513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp941519 : Nat.Prime 941519 := by norm_num
theorem hc1941519 : (K28Cubic.c1 : ZMod 941519) ≠ 0 := by decide
theorem hpExp941519 : ¬ 941519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 941519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp941537 : Nat.Prime 941537 := by norm_num
theorem hc1941537 : (K28Cubic.c1 : ZMod 941537) ≠ 0 := by decide
theorem hpExp941537 : ¬ 941537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 941537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp941557 : Nat.Prime 941557 := by norm_num
theorem hc1941557 : (K28Cubic.c1 : ZMod 941557) ≠ 0 := by decide
theorem hpExp941557 : ¬ 941557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 941557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp941561 : Nat.Prime 941561 := by norm_num
theorem hc1941561 : (K28Cubic.c1 : ZMod 941561) ≠ 0 := by decide
theorem hpExp941561 : ¬ 941561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 941561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp941573 : Nat.Prime 941573 := by norm_num
theorem hc1941573 : (K28Cubic.c1 : ZMod 941573) ≠ 0 := by decide
theorem hpExp941573 : ¬ 941573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 941573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp941593 : Nat.Prime 941593 := by norm_num
theorem hc1941593 : (K28Cubic.c1 : ZMod 941593) ≠ 0 := by decide
theorem hpExp941593 : ¬ 941593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 941593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp941599 : Nat.Prime 941599 := by norm_num
theorem hc1941599 : (K28Cubic.c1 : ZMod 941599) ≠ 0 := by decide
theorem hpExp941599 : ¬ 941599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 941599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp941653 : Nat.Prime 941653 := by norm_num
theorem hc1941653 : (K28Cubic.c1 : ZMod 941653) ≠ 0 := by decide
theorem hpExp941653 : ¬ 941653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 941653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp941671 : Nat.Prime 941671 := by norm_num
theorem hc1941671 : (K28Cubic.c1 : ZMod 941671) ≠ 0 := by decide
theorem hpExp941671 : ¬ 941671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 941671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp941683 : Nat.Prime 941683 := by norm_num
theorem hc1941683 : (K28Cubic.c1 : ZMod 941683) ≠ 0 := by decide
theorem hpExp941683 : ¬ 941683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 941683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp941701 : Nat.Prime 941701 := by norm_num
theorem hc1941701 : (K28Cubic.c1 : ZMod 941701) ≠ 0 := by decide
theorem hpExp941701 : ¬ 941701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 941701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp941737 : Nat.Prime 941737 := by norm_num
theorem hc1941737 : (K28Cubic.c1 : ZMod 941737) ≠ 0 := by decide
theorem hpExp941737 : ¬ 941737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 941737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp941753 : Nat.Prime 941753 := by norm_num
theorem hc1941753 : (K28Cubic.c1 : ZMod 941753) ≠ 0 := by decide
theorem hpExp941753 : ¬ 941753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 941753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp941771 : Nat.Prime 941771 := by norm_num
theorem hc1941771 : (K28Cubic.c1 : ZMod 941771) ≠ 0 := by decide
theorem hpExp941771 : ¬ 941771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 941771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block73984

/-- Raw-root certificates 73984 through 74239; original columns are stored explicitly. -/
def cert73984 : Fin 256 → RootCert := ![
  { original := ⟨74001, by norm_num⟩, p := 938537, hp := Block73984.hp938537, r := 248097, t := 624505, hrt := by decide, hc1 := Block73984.hc1938537, hpExp := Block73984.hpExp938537, ht := by decide },
  { original := ⟨74002, by norm_num⟩, p := 938563, hp := Block73984.hp938563, r := 377237, t := 748418, hrt := by decide, hc1 := Block73984.hc1938563, hpExp := Block73984.hpExp938563, ht := by decide },
  { original := ⟨74003, by norm_num⟩, p := 938569, hp := Block73984.hp938569, r := 869742, t := 660787, hrt := by decide, hc1 := Block73984.hc1938569, hpExp := Block73984.hpExp938569, ht := by decide },
  { original := ⟨74004, by norm_num⟩, p := 938573, hp := Block73984.hp938573, r := 663556, t := 67122, hrt := by decide, hc1 := Block73984.hc1938573, hpExp := Block73984.hpExp938573, ht := by decide },
  { original := ⟨74005, by norm_num⟩, p := 938591, hp := Block73984.hp938591, r := 819466, t := 361307, hrt := by decide, hc1 := Block73984.hc1938591, hpExp := Block73984.hpExp938591, ht := by decide },
  { original := ⟨74006, by norm_num⟩, p := 938611, hp := Block73984.hp938611, r := 45507, t := 526466, hrt := by decide, hc1 := Block73984.hc1938611, hpExp := Block73984.hpExp938611, ht := by decide },
  { original := ⟨74007, by norm_num⟩, p := 938617, hp := Block73984.hp938617, r := 553541, t := 901228, hrt := by decide, hc1 := Block73984.hc1938617, hpExp := Block73984.hpExp938617, ht := by decide },
  { original := ⟨74008, by norm_num⟩, p := 938659, hp := Block73984.hp938659, r := 44233, t := 241559, hrt := by decide, hc1 := Block73984.hc1938659, hpExp := Block73984.hpExp938659, ht := by decide },
  { original := ⟨74009, by norm_num⟩, p := 938659, hp := Block73984.hp938659, r := 438445, t := 921035, hrt := by decide, hc1 := Block73984.hc1938659, hpExp := Block73984.hpExp938659, ht := by decide },
  { original := ⟨74010, by norm_num⟩, p := 938659, hp := Block73984.hp938659, r := 608969, t := 714724, hrt := by decide, hc1 := Block73984.hc1938659, hpExp := Block73984.hpExp938659, ht := by decide },
  { original := ⟨74011, by norm_num⟩, p := 938677, hp := Block73984.hp938677, r := 660931, t := 324625, hrt := by decide, hc1 := Block73984.hc1938677, hpExp := Block73984.hpExp938677, ht := by decide },
  { original := ⟨74012, by norm_num⟩, p := 938681, hp := Block73984.hp938681, r := 710123, t := 99048, hrt := by decide, hc1 := Block73984.hc1938681, hpExp := Block73984.hpExp938681, ht := by decide },
  { original := ⟨74013, by norm_num⟩, p := 938713, hp := Block73984.hp938713, r := 401795, t := 28577, hrt := by decide, hc1 := Block73984.hc1938713, hpExp := Block73984.hpExp938713, ht := by decide },
  { original := ⟨74014, by norm_num⟩, p := 938747, hp := Block73984.hp938747, r := 384467, t := 203930, hrt := by decide, hc1 := Block73984.hc1938747, hpExp := Block73984.hpExp938747, ht := by decide },
  { original := ⟨74015, by norm_num⟩, p := 938761, hp := Block73984.hp938761, r := 621832, t := 341938, hrt := by decide, hc1 := Block73984.hc1938761, hpExp := Block73984.hpExp938761, ht := by decide },
  { original := ⟨74016, by norm_num⟩, p := 938831, hp := Block73984.hp938831, r := 30470, t := 514933, hrt := by decide, hc1 := Block73984.hc1938831, hpExp := Block73984.hpExp938831, ht := by decide },
  { original := ⟨74017, by norm_num⟩, p := 938831, hp := Block73984.hp938831, r := 41729, t := 345142, hrt := by decide, hc1 := Block73984.hc1938831, hpExp := Block73984.hpExp938831, ht := by decide },
  { original := ⟨74018, by norm_num⟩, p := 938831, hp := Block73984.hp938831, r := 184218, t := 78756, hrt := by decide, hc1 := Block73984.hc1938831, hpExp := Block73984.hpExp938831, ht := by decide },
  { original := ⟨74019, by norm_num⟩, p := 938857, hp := Block73984.hp938857, r := 185720, t := 264027, hrt := by decide, hc1 := Block73984.hc1938857, hpExp := Block73984.hpExp938857, ht := by decide },
  { original := ⟨74020, by norm_num⟩, p := 938879, hp := Block73984.hp938879, r := 532957, t := 263388, hrt := by decide, hc1 := Block73984.hc1938879, hpExp := Block73984.hpExp938879, ht := by decide },
  { original := ⟨74021, by norm_num⟩, p := 938921, hp := Block73984.hp938921, r := 838134, t := 790447, hrt := by decide, hc1 := Block73984.hc1938921, hpExp := Block73984.hpExp938921, ht := by decide },
  { original := ⟨74022, by norm_num⟩, p := 938939, hp := Block73984.hp938939, r := 171387, t := 191402, hrt := by decide, hc1 := Block73984.hc1938939, hpExp := Block73984.hpExp938939, ht := by decide },
  { original := ⟨74023, by norm_num⟩, p := 938939, hp := Block73984.hp938939, r := 191008, t := 681362, hrt := by decide, hc1 := Block73984.hc1938939, hpExp := Block73984.hpExp938939, ht := by decide },
  { original := ⟨74024, by norm_num⟩, p := 938939, hp := Block73984.hp938939, r := 606163, t := 66175, hrt := by decide, hc1 := Block73984.hc1938939, hpExp := Block73984.hpExp938939, ht := by decide },
  { original := ⟨74025, by norm_num⟩, p := 938947, hp := Block73984.hp938947, r := 139803, t := 462288, hrt := by decide, hc1 := Block73984.hc1938947, hpExp := Block73984.hpExp938947, ht := by decide },
  { original := ⟨74026, by norm_num⟩, p := 938953, hp := Block73984.hp938953, r := 189047, t := 547989, hrt := by decide, hc1 := Block73984.hc1938953, hpExp := Block73984.hpExp938953, ht := by decide },
  { original := ⟨74027, by norm_num⟩, p := 938963, hp := Block73984.hp938963, r := 174826, t := 721293, hrt := by decide, hc1 := Block73984.hc1938963, hpExp := Block73984.hpExp938963, ht := by decide },
  { original := ⟨74028, by norm_num⟩, p := 938963, hp := Block73984.hp938963, r := 723626, t := 890506, hrt := by decide, hc1 := Block73984.hc1938963, hpExp := Block73984.hpExp938963, ht := by decide },
  { original := ⟨74029, by norm_num⟩, p := 938963, hp := Block73984.hp938963, r := 830707, t := 266127, hrt := by decide, hc1 := Block73984.hc1938963, hpExp := Block73984.hpExp938963, ht := by decide },
  { original := ⟨74030, by norm_num⟩, p := 938969, hp := Block73984.hp938969, r := 85279, t := 362227, hrt := by decide, hc1 := Block73984.hc1938969, hpExp := Block73984.hpExp938969, ht := by decide },
  { original := ⟨74031, by norm_num⟩, p := 938981, hp := Block73984.hp938981, r := 65253, t := 620396, hrt := by decide, hc1 := Block73984.hc1938981, hpExp := Block73984.hpExp938981, ht := by decide },
  { original := ⟨74032, by norm_num⟩, p := 938981, hp := Block73984.hp938981, r := 140186, t := 38011, hrt := by decide, hc1 := Block73984.hc1938981, hpExp := Block73984.hpExp938981, ht := by decide },
  { original := ⟨74033, by norm_num⟩, p := 938981, hp := Block73984.hp938981, r := 291157, t := 280574, hrt := by decide, hc1 := Block73984.hc1938981, hpExp := Block73984.hpExp938981, ht := by decide },
  { original := ⟨74034, by norm_num⟩, p := 938983, hp := Block73984.hp938983, r := 479142, t := 443486, hrt := by decide, hc1 := Block73984.hc1938983, hpExp := Block73984.hpExp938983, ht := by decide },
  { original := ⟨74035, by norm_num⟩, p := 938989, hp := Block73984.hp938989, r := 760024, t := 726816, hrt := by decide, hc1 := Block73984.hc1938989, hpExp := Block73984.hpExp938989, ht := by decide },
  { original := ⟨74036, by norm_num⟩, p := 939007, hp := Block73984.hp939007, r := 55651, t := 746322, hrt := by decide, hc1 := Block73984.hc1939007, hpExp := Block73984.hpExp939007, ht := by decide },
  { original := ⟨74037, by norm_num⟩, p := 939007, hp := Block73984.hp939007, r := 599763, t := 418041, hrt := by decide, hc1 := Block73984.hc1939007, hpExp := Block73984.hpExp939007, ht := by decide },
  { original := ⟨74038, by norm_num⟩, p := 939007, hp := Block73984.hp939007, r := 704288, t := 713651, hrt := by decide, hc1 := Block73984.hc1939007, hpExp := Block73984.hpExp939007, ht := by decide },
  { original := ⟨74039, by norm_num⟩, p := 939011, hp := Block73984.hp939011, r := 665312, t := 884893, hrt := by decide, hc1 := Block73984.hc1939011, hpExp := Block73984.hpExp939011, ht := by decide },
  { original := ⟨74040, by norm_num⟩, p := 939019, hp := Block73984.hp939019, r := 188708, t := 266139, hrt := by decide, hc1 := Block73984.hc1939019, hpExp := Block73984.hpExp939019, ht := by decide },
  { original := ⟨74041, by norm_num⟩, p := 939061, hp := Block73984.hp939061, r := 258030, t := 8178, hrt := by decide, hc1 := Block73984.hc1939061, hpExp := Block73984.hpExp939061, ht := by decide },
  { original := ⟨74042, by norm_num⟩, p := 939089, hp := Block73984.hp939089, r := 870751, t := 145267, hrt := by decide, hc1 := Block73984.hc1939089, hpExp := Block73984.hpExp939089, ht := by decide },
  { original := ⟨74043, by norm_num⟩, p := 939109, hp := Block73984.hp939109, r := 1521, t := 631462, hrt := by decide, hc1 := Block73984.hc1939109, hpExp := Block73984.hpExp939109, ht := by decide },
  { original := ⟨74044, by norm_num⟩, p := 939109, hp := Block73984.hp939109, r := 449581, t := 245713, hrt := by decide, hc1 := Block73984.hc1939109, hpExp := Block73984.hpExp939109, ht := by decide },
  { original := ⟨74045, by norm_num⟩, p := 939109, hp := Block73984.hp939109, r := 504460, t := 61934, hrt := by decide, hc1 := Block73984.hc1939109, hpExp := Block73984.hpExp939109, ht := by decide },
  { original := ⟨74046, by norm_num⟩, p := 939119, hp := Block73984.hp939119, r := 493867, t := 229109, hrt := by decide, hc1 := Block73984.hc1939119, hpExp := Block73984.hpExp939119, ht := by decide },
  { original := ⟨74047, by norm_num⟩, p := 939121, hp := Block73984.hp939121, r := 790064, t := 195468, hrt := by decide, hc1 := Block73984.hc1939121, hpExp := Block73984.hpExp939121, ht := by decide },
  { original := ⟨74048, by norm_num⟩, p := 939157, hp := Block73984.hp939157, r := 12396, t := 146290, hrt := by decide, hc1 := Block73984.hc1939157, hpExp := Block73984.hpExp939157, ht := by decide },
  { original := ⟨74049, by norm_num⟩, p := 939167, hp := Block73984.hp939167, r := 218253, t := 784553, hrt := by decide, hc1 := Block73984.hc1939167, hpExp := Block73984.hpExp939167, ht := by decide },
  { original := ⟨74050, by norm_num⟩, p := 939167, hp := Block73984.hp939167, r := 344835, t := 279502, hrt := by decide, hc1 := Block73984.hc1939167, hpExp := Block73984.hpExp939167, ht := by decide },
  { original := ⟨74051, by norm_num⟩, p := 939167, hp := Block73984.hp939167, r := 388570, t := 814279, hrt := by decide, hc1 := Block73984.hc1939167, hpExp := Block73984.hpExp939167, ht := by decide },
  { original := ⟨74052, by norm_num⟩, p := 939181, hp := Block73984.hp939181, r := 329599, t := 89508, hrt := by decide, hc1 := Block73984.hc1939181, hpExp := Block73984.hpExp939181, ht := by decide },
  { original := ⟨74053, by norm_num⟩, p := 939181, hp := Block73984.hp939181, r := 440225, t := 179385, hrt := by decide, hc1 := Block73984.hc1939181, hpExp := Block73984.hpExp939181, ht := by decide },
  { original := ⟨74054, by norm_num⟩, p := 939181, hp := Block73984.hp939181, r := 769361, t := 670288, hrt := by decide, hc1 := Block73984.hc1939181, hpExp := Block73984.hpExp939181, ht := by decide },
  { original := ⟨74055, by norm_num⟩, p := 939203, hp := Block73984.hp939203, r := 197765, t := 590920, hrt := by decide, hc1 := Block73984.hc1939203, hpExp := Block73984.hpExp939203, ht := by decide },
  { original := ⟨74056, by norm_num⟩, p := 939203, hp := Block73984.hp939203, r := 250864, t := 343346, hrt := by decide, hc1 := Block73984.hc1939203, hpExp := Block73984.hpExp939203, ht := by decide },
  { original := ⟨74057, by norm_num⟩, p := 939203, hp := Block73984.hp939203, r := 855262, t := 4937, hrt := by decide, hc1 := Block73984.hc1939203, hpExp := Block73984.hpExp939203, ht := by decide },
  { original := ⟨74058, by norm_num⟩, p := 939247, hp := Block73984.hp939247, r := 85185, t := 324324, hrt := by decide, hc1 := Block73984.hc1939247, hpExp := Block73984.hpExp939247, ht := by decide },
  { original := ⟨74059, by norm_num⟩, p := 939247, hp := Block73984.hp939247, r := 393399, t := 873694, hrt := by decide, hc1 := Block73984.hc1939247, hpExp := Block73984.hpExp939247, ht := by decide },
  { original := ⟨74060, by norm_num⟩, p := 939247, hp := Block73984.hp939247, r := 550316, t := 680476, hrt := by decide, hc1 := Block73984.hc1939247, hpExp := Block73984.hpExp939247, ht := by decide },
  { original := ⟨74061, by norm_num⟩, p := 939287, hp := Block73984.hp939287, r := 189743, t := 198065, hrt := by decide, hc1 := Block73984.hc1939287, hpExp := Block73984.hpExp939287, ht := by decide },
  { original := ⟨74062, by norm_num⟩, p := 939287, hp := Block73984.hp939287, r := 378232, t := 385575, hrt := by decide, hc1 := Block73984.hc1939287, hpExp := Block73984.hpExp939287, ht := by decide },
  { original := ⟨74063, by norm_num⟩, p := 939287, hp := Block73984.hp939287, r := 562424, t := 355647, hrt := by decide, hc1 := Block73984.hc1939287, hpExp := Block73984.hpExp939287, ht := by decide },
  { original := ⟨74064, by norm_num⟩, p := 939317, hp := Block73984.hp939317, r := 677208, t := 558075, hrt := by decide, hc1 := Block73984.hc1939317, hpExp := Block73984.hpExp939317, ht := by decide },
  { original := ⟨74065, by norm_num⟩, p := 939347, hp := Block73984.hp939347, r := 446512, t := 386562, hrt := by decide, hc1 := Block73984.hc1939347, hpExp := Block73984.hpExp939347, ht := by decide },
  { original := ⟨74066, by norm_num⟩, p := 939359, hp := Block73984.hp939359, r := 748992, t := 921944, hrt := by decide, hc1 := Block73984.hc1939359, hpExp := Block73984.hpExp939359, ht := by decide },
  { original := ⟨74067, by norm_num⟩, p := 939361, hp := Block73984.hp939361, r := 728136, t := 857028, hrt := by decide, hc1 := Block73984.hc1939361, hpExp := Block73984.hpExp939361, ht := by decide },
  { original := ⟨74068, by norm_num⟩, p := 939377, hp := Block73984.hp939377, r := 402823, t := 546497, hrt := by decide, hc1 := Block73984.hc1939377, hpExp := Block73984.hpExp939377, ht := by decide },
  { original := ⟨74069, by norm_num⟩, p := 939391, hp := Block73984.hp939391, r := 536247, t := 13132, hrt := by decide, hc1 := Block73984.hc1939391, hpExp := Block73984.hpExp939391, ht := by decide },
  { original := ⟨74070, by norm_num⟩, p := 939431, hp := Block73984.hp939431, r := 715831, t := 125437, hrt := by decide, hc1 := Block73984.hc1939431, hpExp := Block73984.hpExp939431, ht := by decide },
  { original := ⟨74071, by norm_num⟩, p := 939439, hp := Block73984.hp939439, r := 204981, t := 892777, hrt := by decide, hc1 := Block73984.hc1939439, hpExp := Block73984.hpExp939439, ht := by decide },
  { original := ⟨74072, by norm_num⟩, p := 939443, hp := Block73984.hp939443, r := 622389, t := 333430, hrt := by decide, hc1 := Block73984.hc1939443, hpExp := Block73984.hpExp939443, ht := by decide },
  { original := ⟨74073, by norm_num⟩, p := 939469, hp := Block73984.hp939469, r := 803665, t := 513807, hrt := by decide, hc1 := Block73984.hc1939469, hpExp := Block73984.hpExp939469, ht := by decide },
  { original := ⟨74074, by norm_num⟩, p := 939487, hp := Block73984.hp939487, r := 224706, t := 230163, hrt := by decide, hc1 := Block73984.hc1939487, hpExp := Block73984.hpExp939487, ht := by decide },
  { original := ⟨74075, by norm_num⟩, p := 939511, hp := Block73984.hp939511, r := 390122, t := 917365, hrt := by decide, hc1 := Block73984.hc1939511, hpExp := Block73984.hpExp939511, ht := by decide },
  { original := ⟨74076, by norm_num⟩, p := 939551, hp := Block73984.hp939551, r := 15919, t := 661168, hrt := by decide, hc1 := Block73984.hc1939551, hpExp := Block73984.hpExp939551, ht := by decide },
  { original := ⟨74077, by norm_num⟩, p := 939551, hp := Block73984.hp939551, r := 75944, t := 785907, hrt := by decide, hc1 := Block73984.hc1939551, hpExp := Block73984.hpExp939551, ht := by decide },
  { original := ⟨74078, by norm_num⟩, p := 939551, hp := Block73984.hp939551, r := 769320, t := 432027, hrt := by decide, hc1 := Block73984.hc1939551, hpExp := Block73984.hpExp939551, ht := by decide },
  { original := ⟨74079, by norm_num⟩, p := 939581, hp := Block73984.hp939581, r := 910427, t := 721517, hrt := by decide, hc1 := Block73984.hc1939581, hpExp := Block73984.hpExp939581, ht := by decide },
  { original := ⟨74080, by norm_num⟩, p := 939599, hp := Block73984.hp939599, r := 558092, t := 578382, hrt := by decide, hc1 := Block73984.hc1939599, hpExp := Block73984.hpExp939599, ht := by decide },
  { original := ⟨74081, by norm_num⟩, p := 939611, hp := Block73984.hp939611, r := 918854, t := 849833, hrt := by decide, hc1 := Block73984.hc1939611, hpExp := Block73984.hpExp939611, ht := by decide },
  { original := ⟨74082, by norm_num⟩, p := 939613, hp := Block73984.hp939613, r := 194649, t := 562481, hrt := by decide, hc1 := Block73984.hc1939613, hpExp := Block73984.hpExp939613, ht := by decide },
  { original := ⟨74083, by norm_num⟩, p := 939623, hp := Block73984.hp939623, r := 502783, t := 922655, hrt := by decide, hc1 := Block73984.hc1939623, hpExp := Block73984.hpExp939623, ht := by decide },
  { original := ⟨74084, by norm_num⟩, p := 939649, hp := Block73984.hp939649, r := 22475, t := 894009, hrt := by decide, hc1 := Block73984.hc1939649, hpExp := Block73984.hpExp939649, ht := by decide },
  { original := ⟨74085, by norm_num⟩, p := 939661, hp := Block73984.hp939661, r := 9623, t := 904381, hrt := by decide, hc1 := Block73984.hc1939661, hpExp := Block73984.hpExp939661, ht := by decide },
  { original := ⟨74086, by norm_num⟩, p := 939661, hp := Block73984.hp939661, r := 443217, t := 698663, hrt := by decide, hc1 := Block73984.hc1939661, hpExp := Block73984.hpExp939661, ht := by decide },
  { original := ⟨74087, by norm_num⟩, p := 939661, hp := Block73984.hp939661, r := 518593, t := 276278, hrt := by decide, hc1 := Block73984.hc1939661, hpExp := Block73984.hpExp939661, ht := by decide },
  { original := ⟨74088, by norm_num⟩, p := 939707, hp := Block73984.hp939707, r := 167307, t := 386018, hrt := by decide, hc1 := Block73984.hc1939707, hpExp := Block73984.hpExp939707, ht := by decide },
  { original := ⟨74089, by norm_num⟩, p := 939707, hp := Block73984.hp939707, r := 400575, t := 895032, hrt := by decide, hc1 := Block73984.hc1939707, hpExp := Block73984.hpExp939707, ht := by decide },
  { original := ⟨74090, by norm_num⟩, p := 939707, hp := Block73984.hp939707, r := 712447, t := 598364, hrt := by decide, hc1 := Block73984.hc1939707, hpExp := Block73984.hpExp939707, ht := by decide },
  { original := ⟨74091, by norm_num⟩, p := 939713, hp := Block73984.hp939713, r := 319592, t := 821083, hrt := by decide, hc1 := Block73984.hc1939713, hpExp := Block73984.hpExp939713, ht := by decide },
  { original := ⟨74092, by norm_num⟩, p := 939713, hp := Block73984.hp939713, r := 337406, t := 632633, hrt := by decide, hc1 := Block73984.hc1939713, hpExp := Block73984.hpExp939713, ht := by decide },
  { original := ⟨74093, by norm_num⟩, p := 939713, hp := Block73984.hp939713, r := 568924, t := 425710, hrt := by decide, hc1 := Block73984.hc1939713, hpExp := Block73984.hpExp939713, ht := by decide },
  { original := ⟨74094, by norm_num⟩, p := 939737, hp := Block73984.hp939737, r := 326827, t := 451331, hrt := by decide, hc1 := Block73984.hc1939737, hpExp := Block73984.hpExp939737, ht := by decide },
  { original := ⟨74095, by norm_num⟩, p := 939749, hp := Block73984.hp939749, r := 783693, t := 94181, hrt := by decide, hc1 := Block73984.hc1939749, hpExp := Block73984.hpExp939749, ht := by decide },
  { original := ⟨74096, by norm_num⟩, p := 939767, hp := Block73984.hp939767, r := 534013, t := 414705, hrt := by decide, hc1 := Block73984.hc1939767, hpExp := Block73984.hpExp939767, ht := by decide },
  { original := ⟨74097, by norm_num⟩, p := 939769, hp := Block73984.hp939769, r := 88152, t := 107602, hrt := by decide, hc1 := Block73984.hc1939769, hpExp := Block73984.hpExp939769, ht := by decide },
  { original := ⟨74098, by norm_num⟩, p := 939769, hp := Block73984.hp939769, r := 222576, t := 906240, hrt := by decide, hc1 := Block73984.hc1939769, hpExp := Block73984.hpExp939769, ht := by decide },
  { original := ⟨74099, by norm_num⟩, p := 939769, hp := Block73984.hp939769, r := 434696, t := 865696, hrt := by decide, hc1 := Block73984.hc1939769, hpExp := Block73984.hpExp939769, ht := by decide },
  { original := ⟨74100, by norm_num⟩, p := 939773, hp := Block73984.hp939773, r := 400805, t := 441727, hrt := by decide, hc1 := Block73984.hc1939773, hpExp := Block73984.hpExp939773, ht := by decide },
  { original := ⟨74101, by norm_num⟩, p := 939773, hp := Block73984.hp939773, r := 651451, t := 136301, hrt := by decide, hc1 := Block73984.hc1939773, hpExp := Block73984.hpExp939773, ht := by decide },
  { original := ⟨74102, by norm_num⟩, p := 939773, hp := Block73984.hp939773, r := 708645, t := 361745, hrt := by decide, hc1 := Block73984.hc1939773, hpExp := Block73984.hpExp939773, ht := by decide },
  { original := ⟨74103, by norm_num⟩, p := 939791, hp := Block73984.hp939791, r := 154004, t := 367341, hrt := by decide, hc1 := Block73984.hc1939791, hpExp := Block73984.hpExp939791, ht := by decide },
  { original := ⟨74104, by norm_num⟩, p := 939791, hp := Block73984.hp939791, r := 600770, t := 829379, hrt := by decide, hc1 := Block73984.hc1939791, hpExp := Block73984.hpExp939791, ht := by decide },
  { original := ⟨74105, by norm_num⟩, p := 939791, hp := Block73984.hp939791, r := 807449, t := 682862, hrt := by decide, hc1 := Block73984.hc1939791, hpExp := Block73984.hpExp939791, ht := by decide },
  { original := ⟨74106, by norm_num⟩, p := 939793, hp := Block73984.hp939793, r := 235883, t := 850293, hrt := by decide, hc1 := Block73984.hc1939793, hpExp := Block73984.hpExp939793, ht := by decide },
  { original := ⟨74107, by norm_num⟩, p := 939823, hp := Block73984.hp939823, r := 291111, t := 541724, hrt := by decide, hc1 := Block73984.hc1939823, hpExp := Block73984.hpExp939823, ht := by decide },
  { original := ⟨74108, by norm_num⟩, p := 939823, hp := Block73984.hp939823, r := 429169, t := 227596, hrt := by decide, hc1 := Block73984.hc1939823, hpExp := Block73984.hpExp939823, ht := by decide },
  { original := ⟨74109, by norm_num⟩, p := 939823, hp := Block73984.hp939823, r := 915969, t := 170503, hrt := by decide, hc1 := Block73984.hc1939823, hpExp := Block73984.hpExp939823, ht := by decide },
  { original := ⟨74110, by norm_num⟩, p := 939847, hp := Block73984.hp939847, r := 245061, t := 666434, hrt := by decide, hc1 := Block73984.hc1939847, hpExp := Block73984.hpExp939847, ht := by decide },
  { original := ⟨74111, by norm_num⟩, p := 939847, hp := Block73984.hp939847, r := 318257, t := 325351, hrt := by decide, hc1 := Block73984.hc1939847, hpExp := Block73984.hpExp939847, ht := by decide },
  { original := ⟨74112, by norm_num⟩, p := 939847, hp := Block73984.hp939847, r := 500933, t := 887909, hrt := by decide, hc1 := Block73984.hc1939847, hpExp := Block73984.hpExp939847, ht := by decide },
  { original := ⟨74113, by norm_num⟩, p := 939853, hp := Block73984.hp939853, r := 8900, t := 645400, hrt := by decide, hc1 := Block73984.hc1939853, hpExp := Block73984.hpExp939853, ht := by decide },
  { original := ⟨74114, by norm_num⟩, p := 939871, hp := Block73984.hp939871, r := 22, t := 236678, hrt := by decide, hc1 := Block73984.hc1939871, hpExp := Block73984.hpExp939871, ht := by decide },
  { original := ⟨74115, by norm_num⟩, p := 939871, hp := Block73984.hp939871, r := 416000, t := 357181, hrt := by decide, hc1 := Block73984.hc1939871, hpExp := Block73984.hpExp939871, ht := by decide },
  { original := ⟨74116, by norm_num⟩, p := 939871, hp := Block73984.hp939871, r := 550704, t := 346012, hrt := by decide, hc1 := Block73984.hc1939871, hpExp := Block73984.hpExp939871, ht := by decide },
  { original := ⟨74117, by norm_num⟩, p := 939881, hp := Block73984.hp939881, r := 1769, t := 311212, hrt := by decide, hc1 := Block73984.hc1939881, hpExp := Block73984.hpExp939881, ht := by decide },
  { original := ⟨74118, by norm_num⟩, p := 939881, hp := Block73984.hp939881, r := 215477, t := 251068, hrt := by decide, hc1 := Block73984.hc1939881, hpExp := Block73984.hpExp939881, ht := by decide },
  { original := ⟨74119, by norm_num⟩, p := 939881, hp := Block73984.hp939881, r := 567170, t := 377601, hrt := by decide, hc1 := Block73984.hc1939881, hpExp := Block73984.hpExp939881, ht := by decide },
  { original := ⟨74120, by norm_num⟩, p := 939901, hp := Block73984.hp939901, r := 48315, t := 31808, hrt := by decide, hc1 := Block73984.hc1939901, hpExp := Block73984.hpExp939901, ht := by decide },
  { original := ⟨74121, by norm_num⟩, p := 939923, hp := Block73984.hp939923, r := 211016, t := 110088, hrt := by decide, hc1 := Block73984.hc1939923, hpExp := Block73984.hpExp939923, ht := by decide },
  { original := ⟨74122, by norm_num⟩, p := 939931, hp := Block73984.hp939931, r := 291433, t := 48638, hrt := by decide, hc1 := Block73984.hc1939931, hpExp := Block73984.hpExp939931, ht := by decide },
  { original := ⟨74123, by norm_num⟩, p := 939971, hp := Block73984.hp939971, r := 293153, t := 906449, hrt := by decide, hc1 := Block73984.hc1939971, hpExp := Block73984.hpExp939971, ht := by decide },
  { original := ⟨74124, by norm_num⟩, p := 939971, hp := Block73984.hp939971, r := 498628, t := 667889, hrt := by decide, hc1 := Block73984.hc1939971, hpExp := Block73984.hpExp939971, ht := by decide },
  { original := ⟨74125, by norm_num⟩, p := 939971, hp := Block73984.hp939971, r := 601189, t := 305604, hrt := by decide, hc1 := Block73984.hc1939971, hpExp := Block73984.hpExp939971, ht := by decide },
  { original := ⟨74126, by norm_num⟩, p := 939973, hp := Block73984.hp939973, r := 115963, t := 67893, hrt := by decide, hc1 := Block73984.hc1939973, hpExp := Block73984.hpExp939973, ht := by decide },
  { original := ⟨74127, by norm_num⟩, p := 939973, hp := Block73984.hp939973, r := 412171, t := 19098, hrt := by decide, hc1 := Block73984.hc1939973, hpExp := Block73984.hpExp939973, ht := by decide },
  { original := ⟨74128, by norm_num⟩, p := 939973, hp := Block73984.hp939973, r := 758671, t := 852982, hrt := by decide, hc1 := Block73984.hc1939973, hpExp := Block73984.hpExp939973, ht := by decide },
  { original := ⟨74129, by norm_num⟩, p := 939997, hp := Block73984.hp939997, r := 253385, t := 864393, hrt := by decide, hc1 := Block73984.hc1939997, hpExp := Block73984.hpExp939997, ht := by decide },
  { original := ⟨74130, by norm_num⟩, p := 939997, hp := Block73984.hp939997, r := 384418, t := 537366, hrt := by decide, hc1 := Block73984.hc1939997, hpExp := Block73984.hpExp939997, ht := by decide },
  { original := ⟨74131, by norm_num⟩, p := 939997, hp := Block73984.hp939997, r := 793032, t := 478235, hrt := by decide, hc1 := Block73984.hc1939997, hpExp := Block73984.hpExp939997, ht := by decide },
  { original := ⟨74132, by norm_num⟩, p := 940001, hp := Block73984.hp940001, r := 681755, t := 638205, hrt := by decide, hc1 := Block73984.hc1940001, hpExp := Block73984.hpExp940001, ht := by decide },
  { original := ⟨74133, by norm_num⟩, p := 940031, hp := Block73984.hp940031, r := 891922, t := 817746, hrt := by decide, hc1 := Block73984.hc1940031, hpExp := Block73984.hpExp940031, ht := by decide },
  { original := ⟨74134, by norm_num⟩, p := 940067, hp := Block73984.hp940067, r := 885158, t := 375404, hrt := by decide, hc1 := Block73984.hc1940067, hpExp := Block73984.hpExp940067, ht := by decide },
  { original := ⟨74135, by norm_num⟩, p := 940073, hp := Block73984.hp940073, r := 223159, t := 771835, hrt := by decide, hc1 := Block73984.hc1940073, hpExp := Block73984.hpExp940073, ht := by decide },
  { original := ⟨74136, by norm_num⟩, p := 940073, hp := Block73984.hp940073, r := 326017, t := 483338, hrt := by decide, hc1 := Block73984.hc1940073, hpExp := Block73984.hpExp940073, ht := by decide },
  { original := ⟨74137, by norm_num⟩, p := 940073, hp := Block73984.hp940073, r := 511215, t := 624973, hrt := by decide, hc1 := Block73984.hc1940073, hpExp := Block73984.hpExp940073, ht := by decide },
  { original := ⟨74138, by norm_num⟩, p := 940087, hp := Block73984.hp940087, r := 882225, t := 728467, hrt := by decide, hc1 := Block73984.hc1940087, hpExp := Block73984.hpExp940087, ht := by decide },
  { original := ⟨74139, by norm_num⟩, p := 940097, hp := Block73984.hp940097, r := 359660, t := 148777, hrt := by decide, hc1 := Block73984.hc1940097, hpExp := Block73984.hpExp940097, ht := by decide },
  { original := ⟨74140, by norm_num⟩, p := 940157, hp := Block73984.hp940157, r := 310203, t := 495463, hrt := by decide, hc1 := Block73984.hc1940157, hpExp := Block73984.hpExp940157, ht := by decide },
  { original := ⟨74141, by norm_num⟩, p := 940157, hp := Block73984.hp940157, r := 558840, t := 341957, hrt := by decide, hc1 := Block73984.hc1940157, hpExp := Block73984.hpExp940157, ht := by decide },
  { original := ⟨74142, by norm_num⟩, p := 940157, hp := Block73984.hp940157, r := 926405, t := 102737, hrt := by decide, hc1 := Block73984.hc1940157, hpExp := Block73984.hpExp940157, ht := by decide },
  { original := ⟨74143, by norm_num⟩, p := 940201, hp := Block73984.hp940201, r := 155174, t := 524737, hrt := by decide, hc1 := Block73984.hc1940201, hpExp := Block73984.hpExp940201, ht := by decide },
  { original := ⟨74144, by norm_num⟩, p := 940223, hp := Block73984.hp940223, r := 330258, t := 189895, hrt := by decide, hc1 := Block73984.hc1940223, hpExp := Block73984.hpExp940223, ht := by decide },
  { original := ⟨74145, by norm_num⟩, p := 940249, hp := Block73984.hp940249, r := 34929, t := 626998, hrt := by decide, hc1 := Block73984.hc1940249, hpExp := Block73984.hpExp940249, ht := by decide },
  { original := ⟨74146, by norm_num⟩, p := 940259, hp := Block73984.hp940259, r := 180111, t := 209708, hrt := by decide, hc1 := Block73984.hc1940259, hpExp := Block73984.hpExp940259, ht := by decide },
  { original := ⟨74147, by norm_num⟩, p := 940297, hp := Block73984.hp940297, r := 578309, t := 59321, hrt := by decide, hc1 := Block73984.hc1940297, hpExp := Block73984.hpExp940297, ht := by decide },
  { original := ⟨74148, by norm_num⟩, p := 940301, hp := Block73984.hp940301, r := 846368, t := 861587, hrt := by decide, hc1 := Block73984.hc1940301, hpExp := Block73984.hpExp940301, ht := by decide },
  { original := ⟨74149, by norm_num⟩, p := 940319, hp := Block73984.hp940319, r := 142965, t := 880159, hrt := by decide, hc1 := Block73984.hc1940319, hpExp := Block73984.hpExp940319, ht := by decide },
  { original := ⟨74150, by norm_num⟩, p := 940319, hp := Block73984.hp940319, r := 404422, t := 94615, hrt := by decide, hc1 := Block73984.hc1940319, hpExp := Block73984.hpExp940319, ht := by decide },
  { original := ⟨74151, by norm_num⟩, p := 940319, hp := Block73984.hp940319, r := 711970, t := 905864, hrt := by decide, hc1 := Block73984.hc1940319, hpExp := Block73984.hpExp940319, ht := by decide },
  { original := ⟨74152, by norm_num⟩, p := 940327, hp := Block73984.hp940327, r := 731599, t := 576121, hrt := by decide, hc1 := Block73984.hc1940327, hpExp := Block73984.hpExp940327, ht := by decide },
  { original := ⟨74153, by norm_num⟩, p := 940361, hp := Block73984.hp940361, r := 70403, t := 756346, hrt := by decide, hc1 := Block73984.hc1940361, hpExp := Block73984.hpExp940361, ht := by decide },
  { original := ⟨74154, by norm_num⟩, p := 940361, hp := Block73984.hp940361, r := 453206, t := 339152, hrt := by decide, hc1 := Block73984.hc1940361, hpExp := Block73984.hpExp940361, ht := by decide },
  { original := ⟨74155, by norm_num⟩, p := 940361, hp := Block73984.hp940361, r := 616416, t := 785224, hrt := by decide, hc1 := Block73984.hc1940361, hpExp := Block73984.hpExp940361, ht := by decide },
  { original := ⟨74156, by norm_num⟩, p := 940399, hp := Block73984.hp940399, r := 62235, t := 465862, hrt := by decide, hc1 := Block73984.hc1940399, hpExp := Block73984.hpExp940399, ht := by decide },
  { original := ⟨74157, by norm_num⟩, p := 940469, hp := Block73984.hp940469, r := 635884, t := 154804, hrt := by decide, hc1 := Block73984.hc1940469, hpExp := Block73984.hpExp940469, ht := by decide },
  { original := ⟨74158, by norm_num⟩, p := 940477, hp := Block73984.hp940477, r := 571481, t := 782551, hrt := by decide, hc1 := Block73984.hc1940477, hpExp := Block73984.hpExp940477, ht := by decide },
  { original := ⟨74159, by norm_num⟩, p := 940483, hp := Block73984.hp940483, r := 907453, t := 375176, hrt := by decide, hc1 := Block73984.hc1940483, hpExp := Block73984.hpExp940483, ht := by decide },
  { original := ⟨74160, by norm_num⟩, p := 940501, hp := Block73984.hp940501, r := 558944, t := 726019, hrt := by decide, hc1 := Block73984.hc1940501, hpExp := Block73984.hpExp940501, ht := by decide },
  { original := ⟨74161, by norm_num⟩, p := 940523, hp := Block73984.hp940523, r := 81565, t := 817990, hrt := by decide, hc1 := Block73984.hc1940523, hpExp := Block73984.hpExp940523, ht := by decide },
  { original := ⟨74162, by norm_num⟩, p := 940529, hp := Block73984.hp940529, r := 50545, t := 866120, hrt := by decide, hc1 := Block73984.hc1940529, hpExp := Block73984.hpExp940529, ht := by decide },
  { original := ⟨74163, by norm_num⟩, p := 940531, hp := Block73984.hp940531, r := 390520, t := 239588, hrt := by decide, hc1 := Block73984.hc1940531, hpExp := Block73984.hpExp940531, ht := by decide },
  { original := ⟨74164, by norm_num⟩, p := 940543, hp := Block73984.hp940543, r := 26690, t := 782411, hrt := by decide, hc1 := Block73984.hc1940543, hpExp := Block73984.hpExp940543, ht := by decide },
  { original := ⟨74165, by norm_num⟩, p := 940543, hp := Block73984.hp940543, r := 139105, t := 667038, hrt := by decide, hc1 := Block73984.hc1940543, hpExp := Block73984.hpExp940543, ht := by decide },
  { original := ⟨74166, by norm_num⟩, p := 940543, hp := Block73984.hp940543, r := 870605, t := 431637, hrt := by decide, hc1 := Block73984.hc1940543, hpExp := Block73984.hpExp940543, ht := by decide },
  { original := ⟨74167, by norm_num⟩, p := 940547, hp := Block73984.hp940547, r := 656195, t := 453729, hrt := by decide, hc1 := Block73984.hc1940547, hpExp := Block73984.hpExp940547, ht := by decide },
  { original := ⟨74168, by norm_num⟩, p := 940547, hp := Block73984.hp940547, r := 811360, t := 363401, hrt := by decide, hc1 := Block73984.hc1940547, hpExp := Block73984.hpExp940547, ht := by decide },
  { original := ⟨74169, by norm_num⟩, p := 940547, hp := Block73984.hp940547, r := 921722, t := 123417, hrt := by decide, hc1 := Block73984.hc1940547, hpExp := Block73984.hpExp940547, ht := by decide },
  { original := ⟨74170, by norm_num⟩, p := 940553, hp := Block73984.hp940553, r := 17695, t := 524162, hrt := by decide, hc1 := Block73984.hc1940553, hpExp := Block73984.hpExp940553, ht := by decide },
  { original := ⟨74171, by norm_num⟩, p := 940607, hp := Block73984.hp940607, r := 92676, t := 615924, hrt := by decide, hc1 := Block73984.hc1940607, hpExp := Block73984.hpExp940607, ht := by decide },
  { original := ⟨74172, by norm_num⟩, p := 940607, hp := Block73984.hp940607, r := 505136, t := 748667, hrt := by decide, hc1 := Block73984.hc1940607, hpExp := Block73984.hpExp940607, ht := by decide },
  { original := ⟨74173, by norm_num⟩, p := 940607, hp := Block73984.hp940607, r := 868784, t := 516623, hrt := by decide, hc1 := Block73984.hc1940607, hpExp := Block73984.hpExp940607, ht := by decide },
  { original := ⟨74174, by norm_num⟩, p := 940619, hp := Block73984.hp940619, r := 531561, t := 92394, hrt := by decide, hc1 := Block73984.hc1940619, hpExp := Block73984.hpExp940619, ht := by decide },
  { original := ⟨74175, by norm_num⟩, p := 940649, hp := Block73984.hp940649, r := 105534, t := 828975, hrt := by decide, hc1 := Block73984.hc1940649, hpExp := Block73984.hpExp940649, ht := by decide },
  { original := ⟨74176, by norm_num⟩, p := 940649, hp := Block73984.hp940649, r := 171962, t := 22173, hrt := by decide, hc1 := Block73984.hc1940649, hpExp := Block73984.hpExp940649, ht := by decide },
  { original := ⟨74177, by norm_num⟩, p := 940649, hp := Block73984.hp940649, r := 229967, t := 89501, hrt := by decide, hc1 := Block73984.hc1940649, hpExp := Block73984.hpExp940649, ht := by decide },
  { original := ⟨74178, by norm_num⟩, p := 940669, hp := Block73984.hp940669, r := 516025, t := 657139, hrt := by decide, hc1 := Block73984.hc1940669, hpExp := Block73984.hpExp940669, ht := by decide },
  { original := ⟨74179, by norm_num⟩, p := 940691, hp := Block73984.hp940691, r := 157509, t := 531417, hrt := by decide, hc1 := Block73984.hc1940691, hpExp := Block73984.hpExp940691, ht := by decide },
  { original := ⟨74180, by norm_num⟩, p := 940703, hp := Block73984.hp940703, r := 476625, t := 227738, hrt := by decide, hc1 := Block73984.hc1940703, hpExp := Block73984.hpExp940703, ht := by decide },
  { original := ⟨74181, by norm_num⟩, p := 940721, hp := Block73984.hp940721, r := 247166, t := 771844, hrt := by decide, hc1 := Block73984.hc1940721, hpExp := Block73984.hpExp940721, ht := by decide },
  { original := ⟨74182, by norm_num⟩, p := 940759, hp := Block73984.hp940759, r := 375160, t := 170569, hrt := by decide, hc1 := Block73984.hc1940759, hpExp := Block73984.hpExp940759, ht := by decide },
  { original := ⟨74183, by norm_num⟩, p := 940783, hp := Block73984.hp940783, r := 820098, t := 164820, hrt := by decide, hc1 := Block73984.hc1940783, hpExp := Block73984.hpExp940783, ht := by decide },
  { original := ⟨74184, by norm_num⟩, p := 940801, hp := Block73984.hp940801, r := 280438, t := 794120, hrt := by decide, hc1 := Block73984.hc1940801, hpExp := Block73984.hpExp940801, ht := by decide },
  { original := ⟨74185, by norm_num⟩, p := 940813, hp := Block73984.hp940813, r := 904554, t := 690032, hrt := by decide, hc1 := Block73984.hc1940813, hpExp := Block73984.hpExp940813, ht := by decide },
  { original := ⟨74186, by norm_num⟩, p := 940817, hp := Block73984.hp940817, r := 132173, t := 277066, hrt := by decide, hc1 := Block73984.hc1940817, hpExp := Block73984.hpExp940817, ht := by decide },
  { original := ⟨74187, by norm_num⟩, p := 940817, hp := Block73984.hp940817, r := 555960, t := 805409, hrt := by decide, hc1 := Block73984.hc1940817, hpExp := Block73984.hpExp940817, ht := by decide },
  { original := ⟨74188, by norm_num⟩, p := 940817, hp := Block73984.hp940817, r := 822264, t := 799159, hrt := by decide, hc1 := Block73984.hc1940817, hpExp := Block73984.hpExp940817, ht := by decide },
  { original := ⟨74189, by norm_num⟩, p := 940903, hp := Block73984.hp940903, r := 772958, t := 926299, hrt := by decide, hc1 := Block73984.hc1940903, hpExp := Block73984.hpExp940903, ht := by decide },
  { original := ⟨74190, by norm_num⟩, p := 940913, hp := Block73984.hp940913, r := 320091, t := 724742, hrt := by decide, hc1 := Block73984.hc1940913, hpExp := Block73984.hpExp940913, ht := by decide },
  { original := ⟨74191, by norm_num⟩, p := 940921, hp := Block73984.hp940921, r := 138212, t := 835207, hrt := by decide, hc1 := Block73984.hc1940921, hpExp := Block73984.hpExp940921, ht := by decide },
  { original := ⟨74192, by norm_num⟩, p := 940921, hp := Block73984.hp940921, r := 766098, t := 397727, hrt := by decide, hc1 := Block73984.hc1940921, hpExp := Block73984.hpExp940921, ht := by decide },
  { original := ⟨74193, by norm_num⟩, p := 940921, hp := Block73984.hp940921, r := 867766, t := 648908, hrt := by decide, hc1 := Block73984.hc1940921, hpExp := Block73984.hpExp940921, ht := by decide },
  { original := ⟨74194, by norm_num⟩, p := 940931, hp := Block73984.hp940931, r := 152530, t := 871937, hrt := by decide, hc1 := Block73984.hc1940931, hpExp := Block73984.hpExp940931, ht := by decide },
  { original := ⟨74195, by norm_num⟩, p := 940931, hp := Block73984.hp940931, r := 237286, t := 865145, hrt := by decide, hc1 := Block73984.hc1940931, hpExp := Block73984.hpExp940931, ht := by decide },
  { original := ⟨74196, by norm_num⟩, p := 940931, hp := Block73984.hp940931, r := 314330, t := 144780, hrt := by decide, hc1 := Block73984.hc1940931, hpExp := Block73984.hpExp940931, ht := by decide },
  { original := ⟨74197, by norm_num⟩, p := 940993, hp := Block73984.hp940993, r := 83159, t := 298600, hrt := by decide, hc1 := Block73984.hc1940993, hpExp := Block73984.hpExp940993, ht := by decide },
  { original := ⟨74198, by norm_num⟩, p := 941009, hp := Block73984.hp941009, r := 908926, t := 203825, hrt := by decide, hc1 := Block73984.hc1941009, hpExp := Block73984.hpExp941009, ht := by decide },
  { original := ⟨74199, by norm_num⟩, p := 941011, hp := Block73984.hp941011, r := 227823, t := 854232, hrt := by decide, hc1 := Block73984.hc1941011, hpExp := Block73984.hpExp941011, ht := by decide },
  { original := ⟨74200, by norm_num⟩, p := 941011, hp := Block73984.hp941011, r := 233753, t := 39906, hrt := by decide, hc1 := Block73984.hc1941011, hpExp := Block73984.hpExp941011, ht := by decide },
  { original := ⟨74201, by norm_num⟩, p := 941011, hp := Block73984.hp941011, r := 760610, t := 46873, hrt := by decide, hc1 := Block73984.hc1941011, hpExp := Block73984.hpExp941011, ht := by decide },
  { original := ⟨74202, by norm_num⟩, p := 941027, hp := Block73984.hp941027, r := 535575, t := 367642, hrt := by decide, hc1 := Block73984.hc1941027, hpExp := Block73984.hpExp941027, ht := by decide },
  { original := ⟨74203, by norm_num⟩, p := 941041, hp := Block73984.hp941041, r := 196391, t := 830229, hrt := by decide, hc1 := Block73984.hc1941041, hpExp := Block73984.hpExp941041, ht := by decide },
  { original := ⟨74204, by norm_num⟩, p := 941093, hp := Block73984.hp941093, r := 905459, t := 656698, hrt := by decide, hc1 := Block73984.hc1941093, hpExp := Block73984.hpExp941093, ht := by decide },
  { original := ⟨74205, by norm_num⟩, p := 941119, hp := Block73984.hp941119, r := 21559, t := 19957, hrt := by decide, hc1 := Block73984.hc1941119, hpExp := Block73984.hpExp941119, ht := by decide },
  { original := ⟨74206, by norm_num⟩, p := 941123, hp := Block73984.hp941123, r := 165340, t := 758835, hrt := by decide, hc1 := Block73984.hc1941123, hpExp := Block73984.hpExp941123, ht := by decide },
  { original := ⟨74207, by norm_num⟩, p := 941123, hp := Block73984.hp941123, r := 237152, t := 780602, hrt := by decide, hc1 := Block73984.hc1941123, hpExp := Block73984.hpExp941123, ht := by decide },
  { original := ⟨74208, by norm_num⟩, p := 941123, hp := Block73984.hp941123, r := 633472, t := 342809, hrt := by decide, hc1 := Block73984.hc1941123, hpExp := Block73984.hpExp941123, ht := by decide },
  { original := ⟨74209, by norm_num⟩, p := 941179, hp := Block73984.hp941179, r := 58798, t := 506080, hrt := by decide, hc1 := Block73984.hc1941179, hpExp := Block73984.hpExp941179, ht := by decide },
  { original := ⟨74210, by norm_num⟩, p := 941201, hp := Block73984.hp941201, r := 76997, t := 738440, hrt := by decide, hc1 := Block73984.hc1941201, hpExp := Block73984.hpExp941201, ht := by decide },
  { original := ⟨74211, by norm_num⟩, p := 941207, hp := Block73984.hp941207, r := 705924, t := 796762, hrt := by decide, hc1 := Block73984.hc1941207, hpExp := Block73984.hpExp941207, ht := by decide },
  { original := ⟨74212, by norm_num⟩, p := 941209, hp := Block73984.hp941209, r := 157497, t := 107752, hrt := by decide, hc1 := Block73984.hc1941209, hpExp := Block73984.hpExp941209, ht := by decide },
  { original := ⟨74213, by norm_num⟩, p := 941209, hp := Block73984.hp941209, r := 754502, t := 386398, hrt := by decide, hc1 := Block73984.hc1941209, hpExp := Block73984.hpExp941209, ht := by decide },
  { original := ⟨74214, by norm_num⟩, p := 941209, hp := Block73984.hp941209, r := 871644, t := 447059, hrt := by decide, hc1 := Block73984.hc1941209, hpExp := Block73984.hpExp941209, ht := by decide },
  { original := ⟨74215, by norm_num⟩, p := 941251, hp := Block73984.hp941251, r := 872830, t := 512292, hrt := by decide, hc1 := Block73984.hc1941251, hpExp := Block73984.hpExp941251, ht := by decide },
  { original := ⟨74216, by norm_num⟩, p := 941263, hp := Block73984.hp941263, r := 351664, t := 266709, hrt := by decide, hc1 := Block73984.hc1941263, hpExp := Block73984.hpExp941263, ht := by decide },
  { original := ⟨74217, by norm_num⟩, p := 941263, hp := Block73984.hp941263, r := 901537, t := 231218, hrt := by decide, hc1 := Block73984.hc1941263, hpExp := Block73984.hpExp941263, ht := by decide },
  { original := ⟨74218, by norm_num⟩, p := 941263, hp := Block73984.hp941263, r := 936215, t := 443336, hrt := by decide, hc1 := Block73984.hc1941263, hpExp := Block73984.hpExp941263, ht := by decide },
  { original := ⟨74219, by norm_num⟩, p := 941267, hp := Block73984.hp941267, r := 464051, t := 472732, hrt := by decide, hc1 := Block73984.hc1941267, hpExp := Block73984.hpExp941267, ht := by decide },
  { original := ⟨74220, by norm_num⟩, p := 941267, hp := Block73984.hp941267, r := 584202, t := 383051, hrt := by decide, hc1 := Block73984.hc1941267, hpExp := Block73984.hpExp941267, ht := by decide },
  { original := ⟨74221, by norm_num⟩, p := 941267, hp := Block73984.hp941267, r := 890361, t := 85484, hrt := by decide, hc1 := Block73984.hc1941267, hpExp := Block73984.hpExp941267, ht := by decide },
  { original := ⟨74222, by norm_num⟩, p := 941323, hp := Block73984.hp941323, r := 852218, t := 260027, hrt := by decide, hc1 := Block73984.hc1941323, hpExp := Block73984.hpExp941323, ht := by decide },
  { original := ⟨74223, by norm_num⟩, p := 941351, hp := Block73984.hp941351, r := 156710, t := 613156, hrt := by decide, hc1 := Block73984.hc1941351, hpExp := Block73984.hpExp941351, ht := by decide },
  { original := ⟨74224, by norm_num⟩, p := 941429, hp := Block73984.hp941429, r := 912771, t := 679085, hrt := by decide, hc1 := Block73984.hc1941429, hpExp := Block73984.hpExp941429, ht := by decide },
  { original := ⟨74225, by norm_num⟩, p := 941441, hp := Block73984.hp941441, r := 1288, t := 185591, hrt := by decide, hc1 := Block73984.hc1941441, hpExp := Block73984.hpExp941441, ht := by decide },
  { original := ⟨74226, by norm_num⟩, p := 941453, hp := Block73984.hp941453, r := 340028, t := 583456, hrt := by decide, hc1 := Block73984.hc1941453, hpExp := Block73984.hpExp941453, ht := by decide },
  { original := ⟨74227, by norm_num⟩, p := 941453, hp := Block73984.hp941453, r := 647053, t := 117336, hrt := by decide, hc1 := Block73984.hc1941453, hpExp := Block73984.hpExp941453, ht := by decide },
  { original := ⟨74228, by norm_num⟩, p := 941453, hp := Block73984.hp941453, r := 706124, t := 240661, hrt := by decide, hc1 := Block73984.hc1941453, hpExp := Block73984.hpExp941453, ht := by decide },
  { original := ⟨74229, by norm_num⟩, p := 941461, hp := Block73984.hp941461, r := 68265, t := 814532, hrt := by decide, hc1 := Block73984.hc1941461, hpExp := Block73984.hpExp941461, ht := by decide },
  { original := ⟨74230, by norm_num⟩, p := 941467, hp := Block73984.hp941467, r := 924814, t := 707348, hrt := by decide, hc1 := Block73984.hc1941467, hpExp := Block73984.hpExp941467, ht := by decide },
  { original := ⟨74231, by norm_num⟩, p := 941471, hp := Block73984.hp941471, r := 294178, t := 461777, hrt := by decide, hc1 := Block73984.hc1941471, hpExp := Block73984.hpExp941471, ht := by decide },
  { original := ⟨74232, by norm_num⟩, p := 941489, hp := Block73984.hp941489, r := 231270, t := 92760, hrt := by decide, hc1 := Block73984.hc1941489, hpExp := Block73984.hpExp941489, ht := by decide },
  { original := ⟨74233, by norm_num⟩, p := 941489, hp := Block73984.hp941489, r := 439521, t := 266969, hrt := by decide, hc1 := Block73984.hc1941489, hpExp := Block73984.hpExp941489, ht := by decide },
  { original := ⟨74234, by norm_num⟩, p := 941489, hp := Block73984.hp941489, r := 595208, t := 581760, hrt := by decide, hc1 := Block73984.hc1941489, hpExp := Block73984.hpExp941489, ht := by decide },
  { original := ⟨74235, by norm_num⟩, p := 941503, hp := Block73984.hp941503, r := 324673, t := 651791, hrt := by decide, hc1 := Block73984.hc1941503, hpExp := Block73984.hpExp941503, ht := by decide },
  { original := ⟨74236, by norm_num⟩, p := 941509, hp := Block73984.hp941509, r := 260348, t := 803043, hrt := by decide, hc1 := Block73984.hc1941509, hpExp := Block73984.hpExp941509, ht := by decide },
  { original := ⟨74237, by norm_num⟩, p := 941513, hp := Block73984.hp941513, r := 933126, t := 337972, hrt := by decide, hc1 := Block73984.hc1941513, hpExp := Block73984.hpExp941513, ht := by decide },
  { original := ⟨74238, by norm_num⟩, p := 941519, hp := Block73984.hp941519, r := 128248, t := 677056, hrt := by decide, hc1 := Block73984.hc1941519, hpExp := Block73984.hpExp941519, ht := by decide },
  { original := ⟨74239, by norm_num⟩, p := 941537, hp := Block73984.hp941537, r := 561799, t := 142043, hrt := by decide, hc1 := Block73984.hc1941537, hpExp := Block73984.hpExp941537, ht := by decide },
  { original := ⟨74240, by norm_num⟩, p := 941557, hp := Block73984.hp941557, r := 532878, t := 548780, hrt := by decide, hc1 := Block73984.hc1941557, hpExp := Block73984.hpExp941557, ht := by decide },
  { original := ⟨74241, by norm_num⟩, p := 941561, hp := Block73984.hp941561, r := 447187, t := 307239, hrt := by decide, hc1 := Block73984.hc1941561, hpExp := Block73984.hpExp941561, ht := by decide },
  { original := ⟨74242, by norm_num⟩, p := 941573, hp := Block73984.hp941573, r := 542189, t := 824956, hrt := by decide, hc1 := Block73984.hc1941573, hpExp := Block73984.hpExp941573, ht := by decide },
  { original := ⟨74243, by norm_num⟩, p := 941593, hp := Block73984.hp941593, r := 165704, t := 926875, hrt := by decide, hc1 := Block73984.hc1941593, hpExp := Block73984.hpExp941593, ht := by decide },
  { original := ⟨74244, by norm_num⟩, p := 941593, hp := Block73984.hp941593, r := 476452, t := 136333, hrt := by decide, hc1 := Block73984.hc1941593, hpExp := Block73984.hpExp941593, ht := by decide },
  { original := ⟨74245, by norm_num⟩, p := 941593, hp := Block73984.hp941593, r := 481701, t := 819978, hrt := by decide, hc1 := Block73984.hc1941593, hpExp := Block73984.hpExp941593, ht := by decide },
  { original := ⟨74246, by norm_num⟩, p := 941599, hp := Block73984.hp941599, r := 627130, t := 654452, hrt := by decide, hc1 := Block73984.hc1941599, hpExp := Block73984.hpExp941599, ht := by decide },
  { original := ⟨74247, by norm_num⟩, p := 941653, hp := Block73984.hp941653, r := 258037, t := 454876, hrt := by decide, hc1 := Block73984.hc1941653, hpExp := Block73984.hpExp941653, ht := by decide },
  { original := ⟨74248, by norm_num⟩, p := 941671, hp := Block73984.hp941671, r := 227308, t := 264974, hrt := by decide, hc1 := Block73984.hc1941671, hpExp := Block73984.hpExp941671, ht := by decide },
  { original := ⟨74249, by norm_num⟩, p := 941671, hp := Block73984.hp941671, r := 265210, t := 37980, hrt := by decide, hc1 := Block73984.hc1941671, hpExp := Block73984.hpExp941671, ht := by decide },
  { original := ⟨74250, by norm_num⟩, p := 941671, hp := Block73984.hp941671, r := 575756, t := 638717, hrt := by decide, hc1 := Block73984.hc1941671, hpExp := Block73984.hpExp941671, ht := by decide },
  { original := ⟨74251, by norm_num⟩, p := 941683, hp := Block73984.hp941683, r := 352139, t := 295242, hrt := by decide, hc1 := Block73984.hc1941683, hpExp := Block73984.hpExp941683, ht := by decide },
  { original := ⟨74252, by norm_num⟩, p := 941701, hp := Block73984.hp941701, r := 639893, t := 873819, hrt := by decide, hc1 := Block73984.hc1941701, hpExp := Block73984.hpExp941701, ht := by decide },
  { original := ⟨74253, by norm_num⟩, p := 941737, hp := Block73984.hp941737, r := 459421, t := 316391, hrt := by decide, hc1 := Block73984.hc1941737, hpExp := Block73984.hpExp941737, ht := by decide },
  { original := ⟨74254, by norm_num⟩, p := 941753, hp := Block73984.hp941753, r := 738695, t := 524210, hrt := by decide, hc1 := Block73984.hc1941753, hpExp := Block73984.hpExp941753, ht := by decide },
  { original := ⟨74255, by norm_num⟩, p := 941771, hp := Block73984.hp941771, r := 46840, t := 577909, hrt := by decide, hc1 := Block73984.hc1941771, hpExp := Block73984.hpExp941771, ht := by decide },
  { original := ⟨74256, by norm_num⟩, p := 941771, hp := Block73984.hp941771, r := 300395, t := 703805, hrt := by decide, hc1 := Block73984.hc1941771, hpExp := Block73984.hpExp941771, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime73984 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert73984 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert73984_original : CertSeq 73984 cert73984 := by intro i; fin_cases i <;> rfl

theorem cert73984_rawRoot (i : Fin 256) : rawEval (cert73984 i).p (cert73984 i).r = 0 := by
  exact cert_rawRoot (cert73984 i)

@[simp] theorem prime73984_absNorm (i : Fin 256) :
    (prime73984 i).asIdeal.absNorm = (cert73984 i).p := by
  simp [prime73984]

@[simp] theorem prime73984_inertiaDeg (i : Fin 256) :
    (prime73984 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime73984]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert73984_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert73984_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime73984_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime73984_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
