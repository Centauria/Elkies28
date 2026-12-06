import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block24832
theorem hp285007 : Nat.Prime 285007 := by norm_num
theorem hc1285007 : (K28Cubic.c1 : ZMod 285007) ≠ 0 := by decide
theorem hpExp285007 : ¬ 285007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 285007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp285023 : Nat.Prime 285023 := by norm_num
theorem hc1285023 : (K28Cubic.c1 : ZMod 285023) ≠ 0 := by decide
theorem hpExp285023 : ¬ 285023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 285023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp285049 : Nat.Prime 285049 := by norm_num
theorem hc1285049 : (K28Cubic.c1 : ZMod 285049) ≠ 0 := by decide
theorem hpExp285049 : ¬ 285049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 285049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp285071 : Nat.Prime 285071 := by norm_num
theorem hc1285071 : (K28Cubic.c1 : ZMod 285071) ≠ 0 := by decide
theorem hpExp285071 : ¬ 285071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 285071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp285079 : Nat.Prime 285079 := by norm_num
theorem hc1285079 : (K28Cubic.c1 : ZMod 285079) ≠ 0 := by decide
theorem hpExp285079 : ¬ 285079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 285079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp285101 : Nat.Prime 285101 := by norm_num
theorem hc1285101 : (K28Cubic.c1 : ZMod 285101) ≠ 0 := by decide
theorem hpExp285101 : ¬ 285101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 285101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp285113 : Nat.Prime 285113 := by norm_num
theorem hc1285113 : (K28Cubic.c1 : ZMod 285113) ≠ 0 := by decide
theorem hpExp285113 : ¬ 285113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 285113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp285119 : Nat.Prime 285119 := by norm_num
theorem hc1285119 : (K28Cubic.c1 : ZMod 285119) ≠ 0 := by decide
theorem hpExp285119 : ¬ 285119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 285119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp285121 : Nat.Prime 285121 := by norm_num
theorem hc1285121 : (K28Cubic.c1 : ZMod 285121) ≠ 0 := by decide
theorem hpExp285121 : ¬ 285121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 285121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp285151 : Nat.Prime 285151 := by norm_num
theorem hc1285151 : (K28Cubic.c1 : ZMod 285151) ≠ 0 := by decide
theorem hpExp285151 : ¬ 285151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 285151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp285179 : Nat.Prime 285179 := by norm_num
theorem hc1285179 : (K28Cubic.c1 : ZMod 285179) ≠ 0 := by decide
theorem hpExp285179 : ¬ 285179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 285179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp285191 : Nat.Prime 285191 := by norm_num
theorem hc1285191 : (K28Cubic.c1 : ZMod 285191) ≠ 0 := by decide
theorem hpExp285191 : ¬ 285191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 285191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp285199 : Nat.Prime 285199 := by norm_num
theorem hc1285199 : (K28Cubic.c1 : ZMod 285199) ≠ 0 := by decide
theorem hpExp285199 : ¬ 285199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 285199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp285221 : Nat.Prime 285221 := by norm_num
theorem hc1285221 : (K28Cubic.c1 : ZMod 285221) ≠ 0 := by decide
theorem hpExp285221 : ¬ 285221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 285221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp285227 : Nat.Prime 285227 := by norm_num
theorem hc1285227 : (K28Cubic.c1 : ZMod 285227) ≠ 0 := by decide
theorem hpExp285227 : ¬ 285227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 285227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp285251 : Nat.Prime 285251 := by norm_num
theorem hc1285251 : (K28Cubic.c1 : ZMod 285251) ≠ 0 := by decide
theorem hpExp285251 : ¬ 285251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 285251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp285283 : Nat.Prime 285283 := by norm_num
theorem hc1285283 : (K28Cubic.c1 : ZMod 285283) ≠ 0 := by decide
theorem hpExp285283 : ¬ 285283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 285283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp285287 : Nat.Prime 285287 := by norm_num
theorem hc1285287 : (K28Cubic.c1 : ZMod 285287) ≠ 0 := by decide
theorem hpExp285287 : ¬ 285287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 285287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp285289 : Nat.Prime 285289 := by norm_num
theorem hc1285289 : (K28Cubic.c1 : ZMod 285289) ≠ 0 := by decide
theorem hpExp285289 : ¬ 285289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 285289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp285301 : Nat.Prime 285301 := by norm_num
theorem hc1285301 : (K28Cubic.c1 : ZMod 285301) ≠ 0 := by decide
theorem hpExp285301 : ¬ 285301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 285301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp285317 : Nat.Prime 285317 := by norm_num
theorem hc1285317 : (K28Cubic.c1 : ZMod 285317) ≠ 0 := by decide
theorem hpExp285317 : ¬ 285317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 285317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp285421 : Nat.Prime 285421 := by norm_num
theorem hc1285421 : (K28Cubic.c1 : ZMod 285421) ≠ 0 := by decide
theorem hpExp285421 : ¬ 285421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 285421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp285433 : Nat.Prime 285433 := by norm_num
theorem hc1285433 : (K28Cubic.c1 : ZMod 285433) ≠ 0 := by decide
theorem hpExp285433 : ¬ 285433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 285433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp285451 : Nat.Prime 285451 := by norm_num
theorem hc1285451 : (K28Cubic.c1 : ZMod 285451) ≠ 0 := by decide
theorem hpExp285451 : ¬ 285451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 285451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp285457 : Nat.Prime 285457 := by norm_num
theorem hc1285457 : (K28Cubic.c1 : ZMod 285457) ≠ 0 := by decide
theorem hpExp285457 : ¬ 285457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 285457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp285463 : Nat.Prime 285463 := by norm_num
theorem hc1285463 : (K28Cubic.c1 : ZMod 285463) ≠ 0 := by decide
theorem hpExp285463 : ¬ 285463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 285463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp285473 : Nat.Prime 285473 := by norm_num
theorem hc1285473 : (K28Cubic.c1 : ZMod 285473) ≠ 0 := by decide
theorem hpExp285473 : ¬ 285473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 285473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp285497 : Nat.Prime 285497 := by norm_num
theorem hc1285497 : (K28Cubic.c1 : ZMod 285497) ≠ 0 := by decide
theorem hpExp285497 : ¬ 285497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 285497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp285517 : Nat.Prime 285517 := by norm_num
theorem hc1285517 : (K28Cubic.c1 : ZMod 285517) ≠ 0 := by decide
theorem hpExp285517 : ¬ 285517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 285517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp285521 : Nat.Prime 285521 := by norm_num
theorem hc1285521 : (K28Cubic.c1 : ZMod 285521) ≠ 0 := by decide
theorem hpExp285521 : ¬ 285521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 285521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp285533 : Nat.Prime 285533 := by norm_num
theorem hc1285533 : (K28Cubic.c1 : ZMod 285533) ≠ 0 := by decide
theorem hpExp285533 : ¬ 285533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 285533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp285559 : Nat.Prime 285559 := by norm_num
theorem hc1285559 : (K28Cubic.c1 : ZMod 285559) ≠ 0 := by decide
theorem hpExp285559 : ¬ 285559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 285559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp285569 : Nat.Prime 285569 := by norm_num
theorem hc1285569 : (K28Cubic.c1 : ZMod 285569) ≠ 0 := by decide
theorem hpExp285569 : ¬ 285569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 285569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp285611 : Nat.Prime 285611 := by norm_num
theorem hc1285611 : (K28Cubic.c1 : ZMod 285611) ≠ 0 := by decide
theorem hpExp285611 : ¬ 285611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 285611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp285613 : Nat.Prime 285613 := by norm_num
theorem hc1285613 : (K28Cubic.c1 : ZMod 285613) ≠ 0 := by decide
theorem hpExp285613 : ¬ 285613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 285613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp285629 : Nat.Prime 285629 := by norm_num
theorem hc1285629 : (K28Cubic.c1 : ZMod 285629) ≠ 0 := by decide
theorem hpExp285629 : ¬ 285629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 285629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp285631 : Nat.Prime 285631 := by norm_num
theorem hc1285631 : (K28Cubic.c1 : ZMod 285631) ≠ 0 := by decide
theorem hpExp285631 : ¬ 285631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 285631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp285641 : Nat.Prime 285641 := by norm_num
theorem hc1285641 : (K28Cubic.c1 : ZMod 285641) ≠ 0 := by decide
theorem hpExp285641 : ¬ 285641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 285641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp285643 : Nat.Prime 285643 := by norm_num
theorem hc1285643 : (K28Cubic.c1 : ZMod 285643) ≠ 0 := by decide
theorem hpExp285643 : ¬ 285643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 285643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp285661 : Nat.Prime 285661 := by norm_num
theorem hc1285661 : (K28Cubic.c1 : ZMod 285661) ≠ 0 := by decide
theorem hpExp285661 : ¬ 285661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 285661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp285673 : Nat.Prime 285673 := by norm_num
theorem hc1285673 : (K28Cubic.c1 : ZMod 285673) ≠ 0 := by decide
theorem hpExp285673 : ¬ 285673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 285673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp285697 : Nat.Prime 285697 := by norm_num
theorem hc1285697 : (K28Cubic.c1 : ZMod 285697) ≠ 0 := by decide
theorem hpExp285697 : ¬ 285697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 285697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp285709 : Nat.Prime 285709 := by norm_num
theorem hc1285709 : (K28Cubic.c1 : ZMod 285709) ≠ 0 := by decide
theorem hpExp285709 : ¬ 285709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 285709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp285721 : Nat.Prime 285721 := by norm_num
theorem hc1285721 : (K28Cubic.c1 : ZMod 285721) ≠ 0 := by decide
theorem hpExp285721 : ¬ 285721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 285721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp285731 : Nat.Prime 285731 := by norm_num
theorem hc1285731 : (K28Cubic.c1 : ZMod 285731) ≠ 0 := by decide
theorem hpExp285731 : ¬ 285731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 285731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp285757 : Nat.Prime 285757 := by norm_num
theorem hc1285757 : (K28Cubic.c1 : ZMod 285757) ≠ 0 := by decide
theorem hpExp285757 : ¬ 285757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 285757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp285763 : Nat.Prime 285763 := by norm_num
theorem hc1285763 : (K28Cubic.c1 : ZMod 285763) ≠ 0 := by decide
theorem hpExp285763 : ¬ 285763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 285763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp285767 : Nat.Prime 285767 := by norm_num
theorem hc1285767 : (K28Cubic.c1 : ZMod 285767) ≠ 0 := by decide
theorem hpExp285767 : ¬ 285767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 285767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp285781 : Nat.Prime 285781 := by norm_num
theorem hc1285781 : (K28Cubic.c1 : ZMod 285781) ≠ 0 := by decide
theorem hpExp285781 : ¬ 285781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 285781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp285823 : Nat.Prime 285823 := by norm_num
theorem hc1285823 : (K28Cubic.c1 : ZMod 285823) ≠ 0 := by decide
theorem hpExp285823 : ¬ 285823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 285823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp285827 : Nat.Prime 285827 := by norm_num
theorem hc1285827 : (K28Cubic.c1 : ZMod 285827) ≠ 0 := by decide
theorem hpExp285827 : ¬ 285827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 285827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp285839 : Nat.Prime 285839 := by norm_num
theorem hc1285839 : (K28Cubic.c1 : ZMod 285839) ≠ 0 := by decide
theorem hpExp285839 : ¬ 285839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 285839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp285953 : Nat.Prime 285953 := by norm_num
theorem hc1285953 : (K28Cubic.c1 : ZMod 285953) ≠ 0 := by decide
theorem hpExp285953 : ¬ 285953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 285953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp285977 : Nat.Prime 285977 := by norm_num
theorem hc1285977 : (K28Cubic.c1 : ZMod 285977) ≠ 0 := by decide
theorem hpExp285977 : ¬ 285977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 285977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp285979 : Nat.Prime 285979 := by norm_num
theorem hc1285979 : (K28Cubic.c1 : ZMod 285979) ≠ 0 := by decide
theorem hpExp285979 : ¬ 285979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 285979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp285983 : Nat.Prime 285983 := by norm_num
theorem hc1285983 : (K28Cubic.c1 : ZMod 285983) ≠ 0 := by decide
theorem hpExp285983 : ¬ 285983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 285983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp285997 : Nat.Prime 285997 := by norm_num
theorem hc1285997 : (K28Cubic.c1 : ZMod 285997) ≠ 0 := by decide
theorem hpExp285997 : ¬ 285997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 285997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp286001 : Nat.Prime 286001 := by norm_num
theorem hc1286001 : (K28Cubic.c1 : ZMod 286001) ≠ 0 := by decide
theorem hpExp286001 : ¬ 286001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 286001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp286043 : Nat.Prime 286043 := by norm_num
theorem hc1286043 : (K28Cubic.c1 : ZMod 286043) ≠ 0 := by decide
theorem hpExp286043 : ¬ 286043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 286043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp286049 : Nat.Prime 286049 := by norm_num
theorem hc1286049 : (K28Cubic.c1 : ZMod 286049) ≠ 0 := by decide
theorem hpExp286049 : ¬ 286049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 286049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp286063 : Nat.Prime 286063 := by norm_num
theorem hc1286063 : (K28Cubic.c1 : ZMod 286063) ≠ 0 := by decide
theorem hpExp286063 : ¬ 286063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 286063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp286073 : Nat.Prime 286073 := by norm_num
theorem hc1286073 : (K28Cubic.c1 : ZMod 286073) ≠ 0 := by decide
theorem hpExp286073 : ¬ 286073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 286073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp286129 : Nat.Prime 286129 := by norm_num
theorem hc1286129 : (K28Cubic.c1 : ZMod 286129) ≠ 0 := by decide
theorem hpExp286129 : ¬ 286129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 286129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp286171 : Nat.Prime 286171 := by norm_num
theorem hc1286171 : (K28Cubic.c1 : ZMod 286171) ≠ 0 := by decide
theorem hpExp286171 : ¬ 286171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 286171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp286199 : Nat.Prime 286199 := by norm_num
theorem hc1286199 : (K28Cubic.c1 : ZMod 286199) ≠ 0 := by decide
theorem hpExp286199 : ¬ 286199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 286199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp286243 : Nat.Prime 286243 := by norm_num
theorem hc1286243 : (K28Cubic.c1 : ZMod 286243) ≠ 0 := by decide
theorem hpExp286243 : ¬ 286243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 286243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp286289 : Nat.Prime 286289 := by norm_num
theorem hc1286289 : (K28Cubic.c1 : ZMod 286289) ≠ 0 := by decide
theorem hpExp286289 : ¬ 286289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 286289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp286301 : Nat.Prime 286301 := by norm_num
theorem hc1286301 : (K28Cubic.c1 : ZMod 286301) ≠ 0 := by decide
theorem hpExp286301 : ¬ 286301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 286301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp286333 : Nat.Prime 286333 := by norm_num
theorem hc1286333 : (K28Cubic.c1 : ZMod 286333) ≠ 0 := by decide
theorem hpExp286333 : ¬ 286333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 286333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp286367 : Nat.Prime 286367 := by norm_num
theorem hc1286367 : (K28Cubic.c1 : ZMod 286367) ≠ 0 := by decide
theorem hpExp286367 : ¬ 286367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 286367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp286369 : Nat.Prime 286369 := by norm_num
theorem hc1286369 : (K28Cubic.c1 : ZMod 286369) ≠ 0 := by decide
theorem hpExp286369 : ¬ 286369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 286369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp286381 : Nat.Prime 286381 := by norm_num
theorem hc1286381 : (K28Cubic.c1 : ZMod 286381) ≠ 0 := by decide
theorem hpExp286381 : ¬ 286381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 286381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp286393 : Nat.Prime 286393 := by norm_num
theorem hc1286393 : (K28Cubic.c1 : ZMod 286393) ≠ 0 := by decide
theorem hpExp286393 : ¬ 286393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 286393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp286411 : Nat.Prime 286411 := by norm_num
theorem hc1286411 : (K28Cubic.c1 : ZMod 286411) ≠ 0 := by decide
theorem hpExp286411 : ¬ 286411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 286411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp286421 : Nat.Prime 286421 := by norm_num
theorem hc1286421 : (K28Cubic.c1 : ZMod 286421) ≠ 0 := by decide
theorem hpExp286421 : ¬ 286421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 286421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp286427 : Nat.Prime 286427 := by norm_num
theorem hc1286427 : (K28Cubic.c1 : ZMod 286427) ≠ 0 := by decide
theorem hpExp286427 : ¬ 286427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 286427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp286453 : Nat.Prime 286453 := by norm_num
theorem hc1286453 : (K28Cubic.c1 : ZMod 286453) ≠ 0 := by decide
theorem hpExp286453 : ¬ 286453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 286453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp286477 : Nat.Prime 286477 := by norm_num
theorem hc1286477 : (K28Cubic.c1 : ZMod 286477) ≠ 0 := by decide
theorem hpExp286477 : ¬ 286477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 286477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp286487 : Nat.Prime 286487 := by norm_num
theorem hc1286487 : (K28Cubic.c1 : ZMod 286487) ≠ 0 := by decide
theorem hpExp286487 : ¬ 286487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 286487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp286493 : Nat.Prime 286493 := by norm_num
theorem hc1286493 : (K28Cubic.c1 : ZMod 286493) ≠ 0 := by decide
theorem hpExp286493 : ¬ 286493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 286493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp286499 : Nat.Prime 286499 := by norm_num
theorem hc1286499 : (K28Cubic.c1 : ZMod 286499) ≠ 0 := by decide
theorem hpExp286499 : ¬ 286499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 286499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp286513 : Nat.Prime 286513 := by norm_num
theorem hc1286513 : (K28Cubic.c1 : ZMod 286513) ≠ 0 := by decide
theorem hpExp286513 : ¬ 286513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 286513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp286519 : Nat.Prime 286519 := by norm_num
theorem hc1286519 : (K28Cubic.c1 : ZMod 286519) ≠ 0 := by decide
theorem hpExp286519 : ¬ 286519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 286519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp286541 : Nat.Prime 286541 := by norm_num
theorem hc1286541 : (K28Cubic.c1 : ZMod 286541) ≠ 0 := by decide
theorem hpExp286541 : ¬ 286541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 286541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp286543 : Nat.Prime 286543 := by norm_num
theorem hc1286543 : (K28Cubic.c1 : ZMod 286543) ≠ 0 := by decide
theorem hpExp286543 : ¬ 286543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 286543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp286547 : Nat.Prime 286547 := by norm_num
theorem hc1286547 : (K28Cubic.c1 : ZMod 286547) ≠ 0 := by decide
theorem hpExp286547 : ¬ 286547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 286547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp286553 : Nat.Prime 286553 := by norm_num
theorem hc1286553 : (K28Cubic.c1 : ZMod 286553) ≠ 0 := by decide
theorem hpExp286553 : ¬ 286553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 286553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp286591 : Nat.Prime 286591 := by norm_num
theorem hc1286591 : (K28Cubic.c1 : ZMod 286591) ≠ 0 := by decide
theorem hpExp286591 : ¬ 286591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 286591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp286619 : Nat.Prime 286619 := by norm_num
theorem hc1286619 : (K28Cubic.c1 : ZMod 286619) ≠ 0 := by decide
theorem hpExp286619 : ¬ 286619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 286619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp286633 : Nat.Prime 286633 := by norm_num
theorem hc1286633 : (K28Cubic.c1 : ZMod 286633) ≠ 0 := by decide
theorem hpExp286633 : ¬ 286633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 286633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp286651 : Nat.Prime 286651 := by norm_num
theorem hc1286651 : (K28Cubic.c1 : ZMod 286651) ≠ 0 := by decide
theorem hpExp286651 : ¬ 286651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 286651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp286673 : Nat.Prime 286673 := by norm_num
theorem hc1286673 : (K28Cubic.c1 : ZMod 286673) ≠ 0 := by decide
theorem hpExp286673 : ¬ 286673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 286673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp286687 : Nat.Prime 286687 := by norm_num
theorem hc1286687 : (K28Cubic.c1 : ZMod 286687) ≠ 0 := by decide
theorem hpExp286687 : ¬ 286687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 286687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp286697 : Nat.Prime 286697 := by norm_num
theorem hc1286697 : (K28Cubic.c1 : ZMod 286697) ≠ 0 := by decide
theorem hpExp286697 : ¬ 286697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 286697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp286721 : Nat.Prime 286721 := by norm_num
theorem hc1286721 : (K28Cubic.c1 : ZMod 286721) ≠ 0 := by decide
theorem hpExp286721 : ¬ 286721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 286721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp286733 : Nat.Prime 286733 := by norm_num
theorem hc1286733 : (K28Cubic.c1 : ZMod 286733) ≠ 0 := by decide
theorem hpExp286733 : ¬ 286733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 286733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp286751 : Nat.Prime 286751 := by norm_num
theorem hc1286751 : (K28Cubic.c1 : ZMod 286751) ≠ 0 := by decide
theorem hpExp286751 : ¬ 286751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 286751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp286771 : Nat.Prime 286771 := by norm_num
theorem hc1286771 : (K28Cubic.c1 : ZMod 286771) ≠ 0 := by decide
theorem hpExp286771 : ¬ 286771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 286771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp286777 : Nat.Prime 286777 := by norm_num
theorem hc1286777 : (K28Cubic.c1 : ZMod 286777) ≠ 0 := by decide
theorem hpExp286777 : ¬ 286777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 286777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp286789 : Nat.Prime 286789 := by norm_num
theorem hc1286789 : (K28Cubic.c1 : ZMod 286789) ≠ 0 := by decide
theorem hpExp286789 : ¬ 286789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 286789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp286813 : Nat.Prime 286813 := by norm_num
theorem hc1286813 : (K28Cubic.c1 : ZMod 286813) ≠ 0 := by decide
theorem hpExp286813 : ¬ 286813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 286813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp286831 : Nat.Prime 286831 := by norm_num
theorem hc1286831 : (K28Cubic.c1 : ZMod 286831) ≠ 0 := by decide
theorem hpExp286831 : ¬ 286831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 286831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp286927 : Nat.Prime 286927 := by norm_num
theorem hc1286927 : (K28Cubic.c1 : ZMod 286927) ≠ 0 := by decide
theorem hpExp286927 : ¬ 286927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 286927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp286981 : Nat.Prime 286981 := by norm_num
theorem hc1286981 : (K28Cubic.c1 : ZMod 286981) ≠ 0 := by decide
theorem hpExp286981 : ¬ 286981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 286981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp286987 : Nat.Prime 286987 := by norm_num
theorem hc1286987 : (K28Cubic.c1 : ZMod 286987) ≠ 0 := by decide
theorem hpExp286987 : ¬ 286987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 286987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp287003 : Nat.Prime 287003 := by norm_num
theorem hc1287003 : (K28Cubic.c1 : ZMod 287003) ≠ 0 := by decide
theorem hpExp287003 : ¬ 287003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 287003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp287057 : Nat.Prime 287057 := by norm_num
theorem hc1287057 : (K28Cubic.c1 : ZMod 287057) ≠ 0 := by decide
theorem hpExp287057 : ¬ 287057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 287057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp287059 : Nat.Prime 287059 := by norm_num
theorem hc1287059 : (K28Cubic.c1 : ZMod 287059) ≠ 0 := by decide
theorem hpExp287059 : ¬ 287059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 287059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp287087 : Nat.Prime 287087 := by norm_num
theorem hc1287087 : (K28Cubic.c1 : ZMod 287087) ≠ 0 := by decide
theorem hpExp287087 : ¬ 287087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 287087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp287093 : Nat.Prime 287093 := by norm_num
theorem hc1287093 : (K28Cubic.c1 : ZMod 287093) ≠ 0 := by decide
theorem hpExp287093 : ¬ 287093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 287093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp287099 : Nat.Prime 287099 := by norm_num
theorem hc1287099 : (K28Cubic.c1 : ZMod 287099) ≠ 0 := by decide
theorem hpExp287099 : ¬ 287099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 287099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp287107 : Nat.Prime 287107 := by norm_num
theorem hc1287107 : (K28Cubic.c1 : ZMod 287107) ≠ 0 := by decide
theorem hpExp287107 : ¬ 287107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 287107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp287117 : Nat.Prime 287117 := by norm_num
theorem hc1287117 : (K28Cubic.c1 : ZMod 287117) ≠ 0 := by decide
theorem hpExp287117 : ¬ 287117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 287117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp287137 : Nat.Prime 287137 := by norm_num
theorem hc1287137 : (K28Cubic.c1 : ZMod 287137) ≠ 0 := by decide
theorem hpExp287137 : ¬ 287137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 287137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp287173 : Nat.Prime 287173 := by norm_num
theorem hc1287173 : (K28Cubic.c1 : ZMod 287173) ≠ 0 := by decide
theorem hpExp287173 : ¬ 287173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 287173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp287179 : Nat.Prime 287179 := by norm_num
theorem hc1287179 : (K28Cubic.c1 : ZMod 287179) ≠ 0 := by decide
theorem hpExp287179 : ¬ 287179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 287179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp287191 : Nat.Prime 287191 := by norm_num
theorem hc1287191 : (K28Cubic.c1 : ZMod 287191) ≠ 0 := by decide
theorem hpExp287191 : ¬ 287191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 287191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp287219 : Nat.Prime 287219 := by norm_num
theorem hc1287219 : (K28Cubic.c1 : ZMod 287219) ≠ 0 := by decide
theorem hpExp287219 : ¬ 287219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 287219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp287237 : Nat.Prime 287237 := by norm_num
theorem hc1287237 : (K28Cubic.c1 : ZMod 287237) ≠ 0 := by decide
theorem hpExp287237 : ¬ 287237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 287237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp287239 : Nat.Prime 287239 := by norm_num
theorem hc1287239 : (K28Cubic.c1 : ZMod 287239) ≠ 0 := by decide
theorem hpExp287239 : ¬ 287239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 287239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp287257 : Nat.Prime 287257 := by norm_num
theorem hc1287257 : (K28Cubic.c1 : ZMod 287257) ≠ 0 := by decide
theorem hpExp287257 : ¬ 287257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 287257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp287269 : Nat.Prime 287269 := by norm_num
theorem hc1287269 : (K28Cubic.c1 : ZMod 287269) ≠ 0 := by decide
theorem hpExp287269 : ¬ 287269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 287269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp287281 : Nat.Prime 287281 := by norm_num
theorem hc1287281 : (K28Cubic.c1 : ZMod 287281) ≠ 0 := by decide
theorem hpExp287281 : ¬ 287281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 287281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp287291 : Nat.Prime 287291 := by norm_num
theorem hc1287291 : (K28Cubic.c1 : ZMod 287291) ≠ 0 := by decide
theorem hpExp287291 : ¬ 287291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 287291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp287297 : Nat.Prime 287297 := by norm_num
theorem hc1287297 : (K28Cubic.c1 : ZMod 287297) ≠ 0 := by decide
theorem hpExp287297 : ¬ 287297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 287297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp287327 : Nat.Prime 287327 := by norm_num
theorem hc1287327 : (K28Cubic.c1 : ZMod 287327) ≠ 0 := by decide
theorem hpExp287327 : ¬ 287327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 287327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp287333 : Nat.Prime 287333 := by norm_num
theorem hc1287333 : (K28Cubic.c1 : ZMod 287333) ≠ 0 := by decide
theorem hpExp287333 : ¬ 287333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 287333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp287347 : Nat.Prime 287347 := by norm_num
theorem hc1287347 : (K28Cubic.c1 : ZMod 287347) ≠ 0 := by decide
theorem hpExp287347 : ¬ 287347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 287347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp287383 : Nat.Prime 287383 := by norm_num
theorem hc1287383 : (K28Cubic.c1 : ZMod 287383) ≠ 0 := by decide
theorem hpExp287383 : ¬ 287383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 287383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp287387 : Nat.Prime 287387 := by norm_num
theorem hc1287387 : (K28Cubic.c1 : ZMod 287387) ≠ 0 := by decide
theorem hpExp287387 : ¬ 287387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 287387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp287393 : Nat.Prime 287393 := by norm_num
theorem hc1287393 : (K28Cubic.c1 : ZMod 287393) ≠ 0 := by decide
theorem hpExp287393 : ¬ 287393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 287393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp287437 : Nat.Prime 287437 := by norm_num
theorem hc1287437 : (K28Cubic.c1 : ZMod 287437) ≠ 0 := by decide
theorem hpExp287437 : ¬ 287437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 287437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp287449 : Nat.Prime 287449 := by norm_num
theorem hc1287449 : (K28Cubic.c1 : ZMod 287449) ≠ 0 := by decide
theorem hpExp287449 : ¬ 287449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 287449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp287491 : Nat.Prime 287491 := by norm_num
theorem hc1287491 : (K28Cubic.c1 : ZMod 287491) ≠ 0 := by decide
theorem hpExp287491 : ¬ 287491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 287491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp287501 : Nat.Prime 287501 := by norm_num
theorem hc1287501 : (K28Cubic.c1 : ZMod 287501) ≠ 0 := by decide
theorem hpExp287501 : ¬ 287501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 287501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp287537 : Nat.Prime 287537 := by norm_num
theorem hc1287537 : (K28Cubic.c1 : ZMod 287537) ≠ 0 := by decide
theorem hpExp287537 : ¬ 287537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 287537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp287549 : Nat.Prime 287549 := by norm_num
theorem hc1287549 : (K28Cubic.c1 : ZMod 287549) ≠ 0 := by decide
theorem hpExp287549 : ¬ 287549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 287549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp287629 : Nat.Prime 287629 := by norm_num
theorem hc1287629 : (K28Cubic.c1 : ZMod 287629) ≠ 0 := by decide
theorem hpExp287629 : ¬ 287629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 287629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp287669 : Nat.Prime 287669 := by norm_num
theorem hc1287669 : (K28Cubic.c1 : ZMod 287669) ≠ 0 := by decide
theorem hpExp287669 : ¬ 287669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 287669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp287671 : Nat.Prime 287671 := by norm_num
theorem hc1287671 : (K28Cubic.c1 : ZMod 287671) ≠ 0 := by decide
theorem hpExp287671 : ¬ 287671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 287671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp287681 : Nat.Prime 287681 := by norm_num
theorem hc1287681 : (K28Cubic.c1 : ZMod 287681) ≠ 0 := by decide
theorem hpExp287681 : ¬ 287681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 287681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp287701 : Nat.Prime 287701 := by norm_num
theorem hc1287701 : (K28Cubic.c1 : ZMod 287701) ≠ 0 := by decide
theorem hpExp287701 : ¬ 287701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 287701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp287747 : Nat.Prime 287747 := by norm_num
theorem hc1287747 : (K28Cubic.c1 : ZMod 287747) ≠ 0 := by decide
theorem hpExp287747 : ¬ 287747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 287747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp287783 : Nat.Prime 287783 := by norm_num
theorem hc1287783 : (K28Cubic.c1 : ZMod 287783) ≠ 0 := by decide
theorem hpExp287783 : ¬ 287783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 287783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp287813 : Nat.Prime 287813 := by norm_num
theorem hc1287813 : (K28Cubic.c1 : ZMod 287813) ≠ 0 := by decide
theorem hpExp287813 : ¬ 287813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 287813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp287821 : Nat.Prime 287821 := by norm_num
theorem hc1287821 : (K28Cubic.c1 : ZMod 287821) ≠ 0 := by decide
theorem hpExp287821 : ¬ 287821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 287821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp287849 : Nat.Prime 287849 := by norm_num
theorem hc1287849 : (K28Cubic.c1 : ZMod 287849) ≠ 0 := by decide
theorem hpExp287849 : ¬ 287849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 287849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp287851 : Nat.Prime 287851 := by norm_num
theorem hc1287851 : (K28Cubic.c1 : ZMod 287851) ≠ 0 := by decide
theorem hpExp287851 : ¬ 287851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 287851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp287857 : Nat.Prime 287857 := by norm_num
theorem hc1287857 : (K28Cubic.c1 : ZMod 287857) ≠ 0 := by decide
theorem hpExp287857 : ¬ 287857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 287857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp287863 : Nat.Prime 287863 := by norm_num
theorem hc1287863 : (K28Cubic.c1 : ZMod 287863) ≠ 0 := by decide
theorem hpExp287863 : ¬ 287863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 287863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp287867 : Nat.Prime 287867 := by norm_num
theorem hc1287867 : (K28Cubic.c1 : ZMod 287867) ≠ 0 := by decide
theorem hpExp287867 : ¬ 287867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 287867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp287887 : Nat.Prime 287887 := by norm_num
theorem hc1287887 : (K28Cubic.c1 : ZMod 287887) ≠ 0 := by decide
theorem hpExp287887 : ¬ 287887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 287887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp287921 : Nat.Prime 287921 := by norm_num
theorem hc1287921 : (K28Cubic.c1 : ZMod 287921) ≠ 0 := by decide
theorem hpExp287921 : ¬ 287921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 287921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp287939 : Nat.Prime 287939 := by norm_num
theorem hc1287939 : (K28Cubic.c1 : ZMod 287939) ≠ 0 := by decide
theorem hpExp287939 : ¬ 287939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 287939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp288023 : Nat.Prime 288023 := by norm_num
theorem hc1288023 : (K28Cubic.c1 : ZMod 288023) ≠ 0 := by decide
theorem hpExp288023 : ¬ 288023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 288023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp288049 : Nat.Prime 288049 := by norm_num
theorem hc1288049 : (K28Cubic.c1 : ZMod 288049) ≠ 0 := by decide
theorem hpExp288049 : ¬ 288049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 288049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp288061 : Nat.Prime 288061 := by norm_num
theorem hc1288061 : (K28Cubic.c1 : ZMod 288061) ≠ 0 := by decide
theorem hpExp288061 : ¬ 288061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 288061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp288077 : Nat.Prime 288077 := by norm_num
theorem hc1288077 : (K28Cubic.c1 : ZMod 288077) ≠ 0 := by decide
theorem hpExp288077 : ¬ 288077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 288077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp288109 : Nat.Prime 288109 := by norm_num
theorem hc1288109 : (K28Cubic.c1 : ZMod 288109) ≠ 0 := by decide
theorem hpExp288109 : ¬ 288109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 288109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp288137 : Nat.Prime 288137 := by norm_num
theorem hc1288137 : (K28Cubic.c1 : ZMod 288137) ≠ 0 := by decide
theorem hpExp288137 : ¬ 288137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 288137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp288179 : Nat.Prime 288179 := by norm_num
theorem hc1288179 : (K28Cubic.c1 : ZMod 288179) ≠ 0 := by decide
theorem hpExp288179 : ¬ 288179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 288179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp288181 : Nat.Prime 288181 := by norm_num
theorem hc1288181 : (K28Cubic.c1 : ZMod 288181) ≠ 0 := by decide
theorem hpExp288181 : ¬ 288181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 288181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp288191 : Nat.Prime 288191 := by norm_num
theorem hc1288191 : (K28Cubic.c1 : ZMod 288191) ≠ 0 := by decide
theorem hpExp288191 : ¬ 288191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 288191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp288199 : Nat.Prime 288199 := by norm_num
theorem hc1288199 : (K28Cubic.c1 : ZMod 288199) ≠ 0 := by decide
theorem hpExp288199 : ¬ 288199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 288199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp288209 : Nat.Prime 288209 := by norm_num
theorem hc1288209 : (K28Cubic.c1 : ZMod 288209) ≠ 0 := by decide
theorem hpExp288209 : ¬ 288209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 288209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp288241 : Nat.Prime 288241 := by norm_num
theorem hc1288241 : (K28Cubic.c1 : ZMod 288241) ≠ 0 := by decide
theorem hpExp288241 : ¬ 288241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 288241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp288247 : Nat.Prime 288247 := by norm_num
theorem hc1288247 : (K28Cubic.c1 : ZMod 288247) ≠ 0 := by decide
theorem hpExp288247 : ¬ 288247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 288247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp288257 : Nat.Prime 288257 := by norm_num
theorem hc1288257 : (K28Cubic.c1 : ZMod 288257) ≠ 0 := by decide
theorem hpExp288257 : ¬ 288257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 288257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp288283 : Nat.Prime 288283 := by norm_num
theorem hc1288283 : (K28Cubic.c1 : ZMod 288283) ≠ 0 := by decide
theorem hpExp288283 : ¬ 288283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 288283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp288293 : Nat.Prime 288293 := by norm_num
theorem hc1288293 : (K28Cubic.c1 : ZMod 288293) ≠ 0 := by decide
theorem hpExp288293 : ¬ 288293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 288293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp288307 : Nat.Prime 288307 := by norm_num
theorem hc1288307 : (K28Cubic.c1 : ZMod 288307) ≠ 0 := by decide
theorem hpExp288307 : ¬ 288307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 288307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block24832

/-- Raw-root certificates 24832 through 25087; original columns are stored explicitly. -/
def cert24832 : Fin 256 → RootCert := ![
  { original := ⟨24849, by norm_num⟩, p := 285007, hp := Block24832.hp285007, r := 85894, t := 195265, hrt := by decide, hc1 := Block24832.hc1285007, hpExp := Block24832.hpExp285007, ht := by decide },
  { original := ⟨24850, by norm_num⟩, p := 285023, hp := Block24832.hp285023, r := 173083, t := 44251, hrt := by decide, hc1 := Block24832.hc1285023, hpExp := Block24832.hpExp285023, ht := by decide },
  { original := ⟨24851, by norm_num⟩, p := 285049, hp := Block24832.hp285049, r := 61185, t := 228918, hrt := by decide, hc1 := Block24832.hc1285049, hpExp := Block24832.hpExp285049, ht := by decide },
  { original := ⟨24852, by norm_num⟩, p := 285071, hp := Block24832.hp285071, r := 97773, t := 164338, hrt := by decide, hc1 := Block24832.hc1285071, hpExp := Block24832.hpExp285071, ht := by decide },
  { original := ⟨24853, by norm_num⟩, p := 285079, hp := Block24832.hp285079, r := 786, t := 2519, hrt := by decide, hc1 := Block24832.hc1285079, hpExp := Block24832.hpExp285079, ht := by decide },
  { original := ⟨24854, by norm_num⟩, p := 285101, hp := Block24832.hp285101, r := 283021, t := 8502, hrt := by decide, hc1 := Block24832.hc1285101, hpExp := Block24832.hpExp285101, ht := by decide },
  { original := ⟨24855, by norm_num⟩, p := 285113, hp := Block24832.hp285113, r := 29228, t := 47, hrt := by decide, hc1 := Block24832.hc1285113, hpExp := Block24832.hpExp285113, ht := by decide },
  { original := ⟨24856, by norm_num⟩, p := 285119, hp := Block24832.hp285119, r := 3648, t := 210338, hrt := by decide, hc1 := Block24832.hc1285119, hpExp := Block24832.hpExp285119, ht := by decide },
  { original := ⟨24857, by norm_num⟩, p := 285121, hp := Block24832.hp285121, r := 82936, t := 271343, hrt := by decide, hc1 := Block24832.hc1285121, hpExp := Block24832.hpExp285121, ht := by decide },
  { original := ⟨24858, by norm_num⟩, p := 285151, hp := Block24832.hp285151, r := 103133, t := 247739, hrt := by decide, hc1 := Block24832.hc1285151, hpExp := Block24832.hpExp285151, ht := by decide },
  { original := ⟨24859, by norm_num⟩, p := 285151, hp := Block24832.hp285151, r := 141804, t := 87165, hrt := by decide, hc1 := Block24832.hc1285151, hpExp := Block24832.hpExp285151, ht := by decide },
  { original := ⟨24860, by norm_num⟩, p := 285151, hp := Block24832.hp285151, r := 242142, t := 235398, hrt := by decide, hc1 := Block24832.hc1285151, hpExp := Block24832.hpExp285151, ht := by decide },
  { original := ⟨24861, by norm_num⟩, p := 285179, hp := Block24832.hp285179, r := 34111, t := 238438, hrt := by decide, hc1 := Block24832.hc1285179, hpExp := Block24832.hpExp285179, ht := by decide },
  { original := ⟨24862, by norm_num⟩, p := 285191, hp := Block24832.hp285191, r := 120477, t := 196025, hrt := by decide, hc1 := Block24832.hc1285191, hpExp := Block24832.hpExp285191, ht := by decide },
  { original := ⟨24863, by norm_num⟩, p := 285191, hp := Block24832.hp285191, r := 217243, t := 248359, hrt := by decide, hc1 := Block24832.hc1285191, hpExp := Block24832.hpExp285191, ht := by decide },
  { original := ⟨24864, by norm_num⟩, p := 285191, hp := Block24832.hp285191, r := 239164, t := 125998, hrt := by decide, hc1 := Block24832.hc1285191, hpExp := Block24832.hpExp285191, ht := by decide },
  { original := ⟨24865, by norm_num⟩, p := 285199, hp := Block24832.hp285199, r := 125244, t := 53664, hrt := by decide, hc1 := Block24832.hc1285199, hpExp := Block24832.hpExp285199, ht := by decide },
  { original := ⟨24866, by norm_num⟩, p := 285221, hp := Block24832.hp285221, r := 143526, t := 157058, hrt := by decide, hc1 := Block24832.hc1285221, hpExp := Block24832.hpExp285221, ht := by decide },
  { original := ⟨24867, by norm_num⟩, p := 285227, hp := Block24832.hp285227, r := 272169, t := 131906, hrt := by decide, hc1 := Block24832.hc1285227, hpExp := Block24832.hpExp285227, ht := by decide },
  { original := ⟨24868, by norm_num⟩, p := 285251, hp := Block24832.hp285251, r := 73773, t := 107842, hrt := by decide, hc1 := Block24832.hc1285251, hpExp := Block24832.hpExp285251, ht := by decide },
  { original := ⟨24869, by norm_num⟩, p := 285283, hp := Block24832.hp285283, r := 9002, t := 283654, hrt := by decide, hc1 := Block24832.hc1285283, hpExp := Block24832.hpExp285283, ht := by decide },
  { original := ⟨24870, by norm_num⟩, p := 285283, hp := Block24832.hp285283, r := 45067, t := 211205, hrt := by decide, hc1 := Block24832.hc1285283, hpExp := Block24832.hpExp285283, ht := by decide },
  { original := ⟨24871, by norm_num⟩, p := 285283, hp := Block24832.hp285283, r := 121854, t := 75707, hrt := by decide, hc1 := Block24832.hc1285283, hpExp := Block24832.hpExp285283, ht := by decide },
  { original := ⟨24872, by norm_num⟩, p := 285287, hp := Block24832.hp285287, r := 84776, t := 189739, hrt := by decide, hc1 := Block24832.hc1285287, hpExp := Block24832.hpExp285287, ht := by decide },
  { original := ⟨24873, by norm_num⟩, p := 285289, hp := Block24832.hp285289, r := 237719, t := 67724, hrt := by decide, hc1 := Block24832.hc1285289, hpExp := Block24832.hpExp285289, ht := by decide },
  { original := ⟨24874, by norm_num⟩, p := 285301, hp := Block24832.hp285301, r := 197642, t := 191749, hrt := by decide, hc1 := Block24832.hc1285301, hpExp := Block24832.hpExp285301, ht := by decide },
  { original := ⟨24875, by norm_num⟩, p := 285317, hp := Block24832.hp285317, r := 181924, t := 57430, hrt := by decide, hc1 := Block24832.hc1285317, hpExp := Block24832.hpExp285317, ht := by decide },
  { original := ⟨24876, by norm_num⟩, p := 285421, hp := Block24832.hp285421, r := 146649, t := 256366, hrt := by decide, hc1 := Block24832.hc1285421, hpExp := Block24832.hpExp285421, ht := by decide },
  { original := ⟨24877, by norm_num⟩, p := 285433, hp := Block24832.hp285433, r := 242139, t := 200712, hrt := by decide, hc1 := Block24832.hc1285433, hpExp := Block24832.hpExp285433, ht := by decide },
  { original := ⟨24878, by norm_num⟩, p := 285451, hp := Block24832.hp285451, r := 49617, t := 183889, hrt := by decide, hc1 := Block24832.hc1285451, hpExp := Block24832.hpExp285451, ht := by decide },
  { original := ⟨24879, by norm_num⟩, p := 285457, hp := Block24832.hp285457, r := 56176, t := 127190, hrt := by decide, hc1 := Block24832.hc1285457, hpExp := Block24832.hpExp285457, ht := by decide },
  { original := ⟨24880, by norm_num⟩, p := 285457, hp := Block24832.hp285457, r := 162238, t := 259326, hrt := by decide, hc1 := Block24832.hc1285457, hpExp := Block24832.hpExp285457, ht := by decide },
  { original := ⟨24881, by norm_num⟩, p := 285457, hp := Block24832.hp285457, r := 200347, t := 184398, hrt := by decide, hc1 := Block24832.hc1285457, hpExp := Block24832.hpExp285457, ht := by decide },
  { original := ⟨24882, by norm_num⟩, p := 285463, hp := Block24832.hp285463, r := 206621, t := 76288, hrt := by decide, hc1 := Block24832.hc1285463, hpExp := Block24832.hpExp285463, ht := by decide },
  { original := ⟨24883, by norm_num⟩, p := 285473, hp := Block24832.hp285473, r := 120602, t := 36220, hrt := by decide, hc1 := Block24832.hc1285473, hpExp := Block24832.hpExp285473, ht := by decide },
  { original := ⟨24884, by norm_num⟩, p := 285497, hp := Block24832.hp285497, r := 69455, t := 26376, hrt := by decide, hc1 := Block24832.hc1285497, hpExp := Block24832.hpExp285497, ht := by decide },
  { original := ⟨24885, by norm_num⟩, p := 285497, hp := Block24832.hp285497, r := 138382, t := 32932, hrt := by decide, hc1 := Block24832.hc1285497, hpExp := Block24832.hpExp285497, ht := by decide },
  { original := ⟨24886, by norm_num⟩, p := 285497, hp := Block24832.hp285497, r := 185007, t := 226189, hrt := by decide, hc1 := Block24832.hc1285497, hpExp := Block24832.hpExp285497, ht := by decide },
  { original := ⟨24887, by norm_num⟩, p := 285517, hp := Block24832.hp285517, r := 107089, t := 160555, hrt := by decide, hc1 := Block24832.hc1285517, hpExp := Block24832.hpExp285517, ht := by decide },
  { original := ⟨24888, by norm_num⟩, p := 285521, hp := Block24832.hp285521, r := 26153, t := 170940, hrt := by decide, hc1 := Block24832.hc1285521, hpExp := Block24832.hpExp285521, ht := by decide },
  { original := ⟨24889, by norm_num⟩, p := 285533, hp := Block24832.hp285533, r := 131840, t := 124146, hrt := by decide, hc1 := Block24832.hc1285533, hpExp := Block24832.hpExp285533, ht := by decide },
  { original := ⟨24890, by norm_num⟩, p := 285559, hp := Block24832.hp285559, r := 162531, t := 271209, hrt := by decide, hc1 := Block24832.hc1285559, hpExp := Block24832.hpExp285559, ht := by decide },
  { original := ⟨24891, by norm_num⟩, p := 285569, hp := Block24832.hp285569, r := 267979, t := 100786, hrt := by decide, hc1 := Block24832.hc1285569, hpExp := Block24832.hpExp285569, ht := by decide },
  { original := ⟨24892, by norm_num⟩, p := 285611, hp := Block24832.hp285611, r := 130323, t := 12465, hrt := by decide, hc1 := Block24832.hc1285611, hpExp := Block24832.hpExp285611, ht := by decide },
  { original := ⟨24893, by norm_num⟩, p := 285611, hp := Block24832.hp285611, r := 244048, t := 271579, hrt := by decide, hc1 := Block24832.hc1285611, hpExp := Block24832.hpExp285611, ht := by decide },
  { original := ⟨24894, by norm_num⟩, p := 285611, hp := Block24832.hp285611, r := 268212, t := 1567, hrt := by decide, hc1 := Block24832.hc1285611, hpExp := Block24832.hpExp285611, ht := by decide },
  { original := ⟨24895, by norm_num⟩, p := 285613, hp := Block24832.hp285613, r := 97895, t := 166311, hrt := by decide, hc1 := Block24832.hc1285613, hpExp := Block24832.hpExp285613, ht := by decide },
  { original := ⟨24896, by norm_num⟩, p := 285629, hp := Block24832.hp285629, r := 104076, t := 77422, hrt := by decide, hc1 := Block24832.hc1285629, hpExp := Block24832.hpExp285629, ht := by decide },
  { original := ⟨24897, by norm_num⟩, p := 285631, hp := Block24832.hp285631, r := 24337, t := 83524, hrt := by decide, hc1 := Block24832.hc1285631, hpExp := Block24832.hpExp285631, ht := by decide },
  { original := ⟨24898, by norm_num⟩, p := 285631, hp := Block24832.hp285631, r := 121526, t := 222341, hrt := by decide, hc1 := Block24832.hc1285631, hpExp := Block24832.hpExp285631, ht := by decide },
  { original := ⟨24899, by norm_num⟩, p := 285631, hp := Block24832.hp285631, r := 224230, t := 265397, hrt := by decide, hc1 := Block24832.hc1285631, hpExp := Block24832.hpExp285631, ht := by decide },
  { original := ⟨24900, by norm_num⟩, p := 285641, hp := Block24832.hp285641, r := 133892, t := 29928, hrt := by decide, hc1 := Block24832.hc1285641, hpExp := Block24832.hpExp285641, ht := by decide },
  { original := ⟨24901, by norm_num⟩, p := 285643, hp := Block24832.hp285643, r := 92740, t := 3766, hrt := by decide, hc1 := Block24832.hc1285643, hpExp := Block24832.hpExp285643, ht := by decide },
  { original := ⟨24902, by norm_num⟩, p := 285643, hp := Block24832.hp285643, r := 140151, t := 61558, hrt := by decide, hc1 := Block24832.hc1285643, hpExp := Block24832.hpExp285643, ht := by decide },
  { original := ⟨24903, by norm_num⟩, p := 285643, hp := Block24832.hp285643, r := 150027, t := 220319, hrt := by decide, hc1 := Block24832.hc1285643, hpExp := Block24832.hpExp285643, ht := by decide },
  { original := ⟨24904, by norm_num⟩, p := 285661, hp := Block24832.hp285661, r := 154924, t := 106415, hrt := by decide, hc1 := Block24832.hc1285661, hpExp := Block24832.hpExp285661, ht := by decide },
  { original := ⟨24905, by norm_num⟩, p := 285661, hp := Block24832.hp285661, r := 266260, t := 193945, hrt := by decide, hc1 := Block24832.hc1285661, hpExp := Block24832.hpExp285661, ht := by decide },
  { original := ⟨24906, by norm_num⟩, p := 285661, hp := Block24832.hp285661, r := 283411, t := 270962, hrt := by decide, hc1 := Block24832.hc1285661, hpExp := Block24832.hpExp285661, ht := by decide },
  { original := ⟨24907, by norm_num⟩, p := 285673, hp := Block24832.hp285673, r := 31293, t := 230385, hrt := by decide, hc1 := Block24832.hc1285673, hpExp := Block24832.hpExp285673, ht := by decide },
  { original := ⟨24908, by norm_num⟩, p := 285697, hp := Block24832.hp285697, r := 201134, t := 133021, hrt := by decide, hc1 := Block24832.hc1285697, hpExp := Block24832.hpExp285697, ht := by decide },
  { original := ⟨24909, by norm_num⟩, p := 285697, hp := Block24832.hp285697, r := 230249, t := 191481, hrt := by decide, hc1 := Block24832.hc1285697, hpExp := Block24832.hpExp285697, ht := by decide },
  { original := ⟨24910, by norm_num⟩, p := 285697, hp := Block24832.hp285697, r := 274828, t := 246892, hrt := by decide, hc1 := Block24832.hc1285697, hpExp := Block24832.hpExp285697, ht := by decide },
  { original := ⟨24911, by norm_num⟩, p := 285709, hp := Block24832.hp285709, r := 133898, t := 7472, hrt := by decide, hc1 := Block24832.hc1285709, hpExp := Block24832.hpExp285709, ht := by decide },
  { original := ⟨24912, by norm_num⟩, p := 285721, hp := Block24832.hp285721, r := 37643, t := 185002, hrt := by decide, hc1 := Block24832.hc1285721, hpExp := Block24832.hpExp285721, ht := by decide },
  { original := ⟨24913, by norm_num⟩, p := 285731, hp := Block24832.hp285731, r := 172150, t := 210992, hrt := by decide, hc1 := Block24832.hc1285731, hpExp := Block24832.hpExp285731, ht := by decide },
  { original := ⟨24914, by norm_num⟩, p := 285757, hp := Block24832.hp285757, r := 79602, t := 22740, hrt := by decide, hc1 := Block24832.hc1285757, hpExp := Block24832.hpExp285757, ht := by decide },
  { original := ⟨24915, by norm_num⟩, p := 285763, hp := Block24832.hp285763, r := 148243, t := 227670, hrt := by decide, hc1 := Block24832.hc1285763, hpExp := Block24832.hpExp285763, ht := by decide },
  { original := ⟨24916, by norm_num⟩, p := 285763, hp := Block24832.hp285763, r := 199410, t := 93090, hrt := by decide, hc1 := Block24832.hc1285763, hpExp := Block24832.hpExp285763, ht := by decide },
  { original := ⟨24917, by norm_num⟩, p := 285763, hp := Block24832.hp285763, r := 231837, t := 250766, hrt := by decide, hc1 := Block24832.hc1285763, hpExp := Block24832.hpExp285763, ht := by decide },
  { original := ⟨24918, by norm_num⟩, p := 285767, hp := Block24832.hp285767, r := 117059, t := 136123, hrt := by decide, hc1 := Block24832.hc1285767, hpExp := Block24832.hpExp285767, ht := by decide },
  { original := ⟨24919, by norm_num⟩, p := 285781, hp := Block24832.hp285781, r := 193527, t := 11296, hrt := by decide, hc1 := Block24832.hc1285781, hpExp := Block24832.hpExp285781, ht := by decide },
  { original := ⟨24920, by norm_num⟩, p := 285823, hp := Block24832.hp285823, r := 193471, t := 245850, hrt := by decide, hc1 := Block24832.hc1285823, hpExp := Block24832.hpExp285823, ht := by decide },
  { original := ⟨24921, by norm_num⟩, p := 285827, hp := Block24832.hp285827, r := 231651, t := 235797, hrt := by decide, hc1 := Block24832.hc1285827, hpExp := Block24832.hpExp285827, ht := by decide },
  { original := ⟨24922, by norm_num⟩, p := 285839, hp := Block24832.hp285839, r := 121258, t := 150355, hrt := by decide, hc1 := Block24832.hc1285839, hpExp := Block24832.hpExp285839, ht := by decide },
  { original := ⟨24923, by norm_num⟩, p := 285839, hp := Block24832.hp285839, r := 126055, t := 194293, hrt := by decide, hc1 := Block24832.hc1285839, hpExp := Block24832.hpExp285839, ht := by decide },
  { original := ⟨24924, by norm_num⟩, p := 285839, hp := Block24832.hp285839, r := 192687, t := 227030, hrt := by decide, hc1 := Block24832.hc1285839, hpExp := Block24832.hpExp285839, ht := by decide },
  { original := ⟨24925, by norm_num⟩, p := 285953, hp := Block24832.hp285953, r := 19974, t := 125567, hrt := by decide, hc1 := Block24832.hc1285953, hpExp := Block24832.hpExp285953, ht := by decide },
  { original := ⟨24926, by norm_num⟩, p := 285977, hp := Block24832.hp285977, r := 86164, t := 31540, hrt := by decide, hc1 := Block24832.hc1285977, hpExp := Block24832.hpExp285977, ht := by decide },
  { original := ⟨24927, by norm_num⟩, p := 285977, hp := Block24832.hp285977, r := 95920, t := 29092, hrt := by decide, hc1 := Block24832.hc1285977, hpExp := Block24832.hpExp285977, ht := by decide },
  { original := ⟨24928, by norm_num⟩, p := 285977, hp := Block24832.hp285977, r := 117053, t := 225345, hrt := by decide, hc1 := Block24832.hc1285977, hpExp := Block24832.hpExp285977, ht := by decide },
  { original := ⟨24929, by norm_num⟩, p := 285979, hp := Block24832.hp285979, r := 167498, t := 94439, hrt := by decide, hc1 := Block24832.hc1285979, hpExp := Block24832.hpExp285979, ht := by decide },
  { original := ⟨24930, by norm_num⟩, p := 285983, hp := Block24832.hp285983, r := 246875, t := 98709, hrt := by decide, hc1 := Block24832.hc1285983, hpExp := Block24832.hpExp285983, ht := by decide },
  { original := ⟨24931, by norm_num⟩, p := 285997, hp := Block24832.hp285997, r := 209460, t := 124892, hrt := by decide, hc1 := Block24832.hc1285997, hpExp := Block24832.hpExp285997, ht := by decide },
  { original := ⟨24932, by norm_num⟩, p := 285997, hp := Block24832.hp285997, r := 235244, t := 265812, hrt := by decide, hc1 := Block24832.hc1285997, hpExp := Block24832.hpExp285997, ht := by decide },
  { original := ⟨24933, by norm_num⟩, p := 285997, hp := Block24832.hp285997, r := 254654, t := 181290, hrt := by decide, hc1 := Block24832.hc1285997, hpExp := Block24832.hpExp285997, ht := by decide },
  { original := ⟨24934, by norm_num⟩, p := 286001, hp := Block24832.hp286001, r := 211243, t := 87300, hrt := by decide, hc1 := Block24832.hc1286001, hpExp := Block24832.hpExp286001, ht := by decide },
  { original := ⟨24935, by norm_num⟩, p := 286043, hp := Block24832.hp286043, r := 267177, t := 199329, hrt := by decide, hc1 := Block24832.hc1286043, hpExp := Block24832.hpExp286043, ht := by decide },
  { original := ⟨24936, by norm_num⟩, p := 286049, hp := Block24832.hp286049, r := 192911, t := 251162, hrt := by decide, hc1 := Block24832.hc1286049, hpExp := Block24832.hpExp286049, ht := by decide },
  { original := ⟨24937, by norm_num⟩, p := 286049, hp := Block24832.hp286049, r := 194256, t := 81236, hrt := by decide, hc1 := Block24832.hc1286049, hpExp := Block24832.hpExp286049, ht := by decide },
  { original := ⟨24938, by norm_num⟩, p := 286049, hp := Block24832.hp286049, r := 226548, t := 239700, hrt := by decide, hc1 := Block24832.hc1286049, hpExp := Block24832.hpExp286049, ht := by decide },
  { original := ⟨24939, by norm_num⟩, p := 286063, hp := Block24832.hp286063, r := 52089, t := 174696, hrt := by decide, hc1 := Block24832.hc1286063, hpExp := Block24832.hpExp286063, ht := by decide },
  { original := ⟨24940, by norm_num⟩, p := 286063, hp := Block24832.hp286063, r := 135037, t := 33316, hrt := by decide, hc1 := Block24832.hc1286063, hpExp := Block24832.hpExp286063, ht := by decide },
  { original := ⟨24941, by norm_num⟩, p := 286063, hp := Block24832.hp286063, r := 270498, t := 78051, hrt := by decide, hc1 := Block24832.hc1286063, hpExp := Block24832.hpExp286063, ht := by decide },
  { original := ⟨24942, by norm_num⟩, p := 286073, hp := Block24832.hp286073, r := 70619, t := 147398, hrt := by decide, hc1 := Block24832.hc1286073, hpExp := Block24832.hpExp286073, ht := by decide },
  { original := ⟨24943, by norm_num⟩, p := 286129, hp := Block24832.hp286129, r := 69976, t := 147903, hrt := by decide, hc1 := Block24832.hc1286129, hpExp := Block24832.hpExp286129, ht := by decide },
  { original := ⟨24944, by norm_num⟩, p := 286171, hp := Block24832.hp286171, r := 155785, t := 23053, hrt := by decide, hc1 := Block24832.hc1286171, hpExp := Block24832.hpExp286171, ht := by decide },
  { original := ⟨24945, by norm_num⟩, p := 286199, hp := Block24832.hp286199, r := 16997, t := 16552, hrt := by decide, hc1 := Block24832.hc1286199, hpExp := Block24832.hpExp286199, ht := by decide },
  { original := ⟨24946, by norm_num⟩, p := 286243, hp := Block24832.hp286243, r := 83893, t := 189505, hrt := by decide, hc1 := Block24832.hc1286243, hpExp := Block24832.hpExp286243, ht := by decide },
  { original := ⟨24947, by norm_num⟩, p := 286243, hp := Block24832.hp286243, r := 109508, t := 182791, hrt := by decide, hc1 := Block24832.hc1286243, hpExp := Block24832.hpExp286243, ht := by decide },
  { original := ⟨24948, by norm_num⟩, p := 286243, hp := Block24832.hp286243, r := 149755, t := 200190, hrt := by decide, hc1 := Block24832.hc1286243, hpExp := Block24832.hpExp286243, ht := by decide },
  { original := ⟨24949, by norm_num⟩, p := 286289, hp := Block24832.hp286289, r := 55454, t := 253949, hrt := by decide, hc1 := Block24832.hc1286289, hpExp := Block24832.hpExp286289, ht := by decide },
  { original := ⟨24950, by norm_num⟩, p := 286289, hp := Block24832.hp286289, r := 189570, t := 149278, hrt := by decide, hc1 := Block24832.hc1286289, hpExp := Block24832.hpExp286289, ht := by decide },
  { original := ⟨24951, by norm_num⟩, p := 286289, hp := Block24832.hp286289, r := 257121, t := 169351, hrt := by decide, hc1 := Block24832.hc1286289, hpExp := Block24832.hpExp286289, ht := by decide },
  { original := ⟨24952, by norm_num⟩, p := 286301, hp := Block24832.hp286301, r := 278248, t := 53498, hrt := by decide, hc1 := Block24832.hc1286301, hpExp := Block24832.hpExp286301, ht := by decide },
  { original := ⟨24953, by norm_num⟩, p := 286333, hp := Block24832.hp286333, r := 263301, t := 272942, hrt := by decide, hc1 := Block24832.hc1286333, hpExp := Block24832.hpExp286333, ht := by decide },
  { original := ⟨24954, by norm_num⟩, p := 286367, hp := Block24832.hp286367, r := 259656, t := 94516, hrt := by decide, hc1 := Block24832.hc1286367, hpExp := Block24832.hpExp286367, ht := by decide },
  { original := ⟨24955, by norm_num⟩, p := 286369, hp := Block24832.hp286369, r := 145615, t := 56886, hrt := by decide, hc1 := Block24832.hc1286369, hpExp := Block24832.hpExp286369, ht := by decide },
  { original := ⟨24956, by norm_num⟩, p := 286381, hp := Block24832.hp286381, r := 90619, t := 57795, hrt := by decide, hc1 := Block24832.hc1286381, hpExp := Block24832.hpExp286381, ht := by decide },
  { original := ⟨24957, by norm_num⟩, p := 286393, hp := Block24832.hp286393, r := 204595, t := 64901, hrt := by decide, hc1 := Block24832.hc1286393, hpExp := Block24832.hpExp286393, ht := by decide },
  { original := ⟨24958, by norm_num⟩, p := 286411, hp := Block24832.hp286411, r := 211789, t := 176306, hrt := by decide, hc1 := Block24832.hc1286411, hpExp := Block24832.hpExp286411, ht := by decide },
  { original := ⟨24959, by norm_num⟩, p := 286421, hp := Block24832.hp286421, r := 3362, t := 12649, hrt := by decide, hc1 := Block24832.hc1286421, hpExp := Block24832.hpExp286421, ht := by decide },
  { original := ⟨24960, by norm_num⟩, p := 286421, hp := Block24832.hp286421, r := 11338, t := 4727, hrt := by decide, hc1 := Block24832.hc1286421, hpExp := Block24832.hpExp286421, ht := by decide },
  { original := ⟨24961, by norm_num⟩, p := 286421, hp := Block24832.hp286421, r := 42992, t := 269045, hrt := by decide, hc1 := Block24832.hc1286421, hpExp := Block24832.hpExp286421, ht := by decide },
  { original := ⟨24962, by norm_num⟩, p := 286427, hp := Block24832.hp286427, r := 207837, t := 134766, hrt := by decide, hc1 := Block24832.hc1286427, hpExp := Block24832.hpExp286427, ht := by decide },
  { original := ⟨24963, by norm_num⟩, p := 286427, hp := Block24832.hp286427, r := 222478, t := 41632, hrt := by decide, hc1 := Block24832.hc1286427, hpExp := Block24832.hpExp286427, ht := by decide },
  { original := ⟨24964, by norm_num⟩, p := 286427, hp := Block24832.hp286427, r := 246352, t := 110029, hrt := by decide, hc1 := Block24832.hc1286427, hpExp := Block24832.hpExp286427, ht := by decide },
  { original := ⟨24965, by norm_num⟩, p := 286453, hp := Block24832.hp286453, r := 169233, t := 48486, hrt := by decide, hc1 := Block24832.hc1286453, hpExp := Block24832.hpExp286453, ht := by decide },
  { original := ⟨24966, by norm_num⟩, p := 286477, hp := Block24832.hp286477, r := 232782, t := 37757, hrt := by decide, hc1 := Block24832.hc1286477, hpExp := Block24832.hpExp286477, ht := by decide },
  { original := ⟨24967, by norm_num⟩, p := 286487, hp := Block24832.hp286487, r := 79171, t := 247012, hrt := by decide, hc1 := Block24832.hc1286487, hpExp := Block24832.hpExp286487, ht := by decide },
  { original := ⟨24968, by norm_num⟩, p := 286493, hp := Block24832.hp286493, r := 108105, t := 15911, hrt := by decide, hc1 := Block24832.hc1286493, hpExp := Block24832.hpExp286493, ht := by decide },
  { original := ⟨24969, by norm_num⟩, p := 286493, hp := Block24832.hp286493, r := 166351, t := 7669, hrt := by decide, hc1 := Block24832.hc1286493, hpExp := Block24832.hpExp286493, ht := by decide },
  { original := ⟨24970, by norm_num⟩, p := 286493, hp := Block24832.hp286493, r := 272687, t := 262913, hrt := by decide, hc1 := Block24832.hc1286493, hpExp := Block24832.hpExp286493, ht := by decide },
  { original := ⟨24971, by norm_num⟩, p := 286499, hp := Block24832.hp286499, r := 281385, t := 30517, hrt := by decide, hc1 := Block24832.hc1286499, hpExp := Block24832.hpExp286499, ht := by decide },
  { original := ⟨24972, by norm_num⟩, p := 286513, hp := Block24832.hp286513, r := 199493, t := 234683, hrt := by decide, hc1 := Block24832.hc1286513, hpExp := Block24832.hpExp286513, ht := by decide },
  { original := ⟨24973, by norm_num⟩, p := 286519, hp := Block24832.hp286519, r := 198301, t := 125962, hrt := by decide, hc1 := Block24832.hc1286519, hpExp := Block24832.hpExp286519, ht := by decide },
  { original := ⟨24974, by norm_num⟩, p := 286541, hp := Block24832.hp286541, r := 106136, t := 134147, hrt := by decide, hc1 := Block24832.hc1286541, hpExp := Block24832.hpExp286541, ht := by decide },
  { original := ⟨24975, by norm_num⟩, p := 286543, hp := Block24832.hp286543, r := 258002, t := 272684, hrt := by decide, hc1 := Block24832.hc1286543, hpExp := Block24832.hpExp286543, ht := by decide },
  { original := ⟨24976, by norm_num⟩, p := 286547, hp := Block24832.hp286547, r := 129279, t := 176257, hrt := by decide, hc1 := Block24832.hc1286547, hpExp := Block24832.hpExp286547, ht := by decide },
  { original := ⟨24977, by norm_num⟩, p := 286553, hp := Block24832.hp286553, r := 65584, t := 71130, hrt := by decide, hc1 := Block24832.hc1286553, hpExp := Block24832.hpExp286553, ht := by decide },
  { original := ⟨24978, by norm_num⟩, p := 286591, hp := Block24832.hp286591, r := 177090, t := 131992, hrt := by decide, hc1 := Block24832.hc1286591, hpExp := Block24832.hpExp286591, ht := by decide },
  { original := ⟨24979, by norm_num⟩, p := 286619, hp := Block24832.hp286619, r := 19944, t := 229379, hrt := by decide, hc1 := Block24832.hc1286619, hpExp := Block24832.hpExp286619, ht := by decide },
  { original := ⟨24980, by norm_num⟩, p := 286619, hp := Block24832.hp286619, r := 135801, t := 166697, hrt := by decide, hc1 := Block24832.hc1286619, hpExp := Block24832.hpExp286619, ht := by decide },
  { original := ⟨24981, by norm_num⟩, p := 286619, hp := Block24832.hp286619, r := 174114, t := 177162, hrt := by decide, hc1 := Block24832.hc1286619, hpExp := Block24832.hpExp286619, ht := by decide },
  { original := ⟨24982, by norm_num⟩, p := 286633, hp := Block24832.hp286633, r := 64016, t := 214023, hrt := by decide, hc1 := Block24832.hc1286633, hpExp := Block24832.hpExp286633, ht := by decide },
  { original := ⟨24983, by norm_num⟩, p := 286651, hp := Block24832.hp286651, r := 4546, t := 126829, hrt := by decide, hc1 := Block24832.hc1286651, hpExp := Block24832.hpExp286651, ht := by decide },
  { original := ⟨24984, by norm_num⟩, p := 286673, hp := Block24832.hp286673, r := 99395, t := 61122, hrt := by decide, hc1 := Block24832.hc1286673, hpExp := Block24832.hpExp286673, ht := by decide },
  { original := ⟨24985, by norm_num⟩, p := 286673, hp := Block24832.hp286673, r := 152944, t := 117525, hrt := by decide, hc1 := Block24832.hc1286673, hpExp := Block24832.hpExp286673, ht := by decide },
  { original := ⟨24986, by norm_num⟩, p := 286673, hp := Block24832.hp286673, r := 255773, t := 108026, hrt := by decide, hc1 := Block24832.hc1286673, hpExp := Block24832.hpExp286673, ht := by decide },
  { original := ⟨24987, by norm_num⟩, p := 286687, hp := Block24832.hp286687, r := 99393, t := 274787, hrt := by decide, hc1 := Block24832.hc1286687, hpExp := Block24832.hpExp286687, ht := by decide },
  { original := ⟨24988, by norm_num⟩, p := 286697, hp := Block24832.hp286697, r := 68033, t := 42880, hrt := by decide, hc1 := Block24832.hc1286697, hpExp := Block24832.hpExp286697, ht := by decide },
  { original := ⟨24989, by norm_num⟩, p := 286697, hp := Block24832.hp286697, r := 100825, t := 83809, hrt := by decide, hc1 := Block24832.hc1286697, hpExp := Block24832.hpExp286697, ht := by decide },
  { original := ⟨24990, by norm_num⟩, p := 286697, hp := Block24832.hp286697, r := 212043, t := 160008, hrt := by decide, hc1 := Block24832.hc1286697, hpExp := Block24832.hpExp286697, ht := by decide },
  { original := ⟨24991, by norm_num⟩, p := 286721, hp := Block24832.hp286721, r := 148800, t := 112325, hrt := by decide, hc1 := Block24832.hc1286721, hpExp := Block24832.hpExp286721, ht := by decide },
  { original := ⟨24992, by norm_num⟩, p := 286733, hp := Block24832.hp286733, r := 83482, t := 110805, hrt := by decide, hc1 := Block24832.hc1286733, hpExp := Block24832.hpExp286733, ht := by decide },
  { original := ⟨24993, by norm_num⟩, p := 286733, hp := Block24832.hp286733, r := 108282, t := 118580, hrt := by decide, hc1 := Block24832.hc1286733, hpExp := Block24832.hpExp286733, ht := by decide },
  { original := ⟨24994, by norm_num⟩, p := 286733, hp := Block24832.hp286733, r := 156370, t := 57348, hrt := by decide, hc1 := Block24832.hc1286733, hpExp := Block24832.hpExp286733, ht := by decide },
  { original := ⟨24995, by norm_num⟩, p := 286751, hp := Block24832.hp286751, r := 68187, t := 120678, hrt := by decide, hc1 := Block24832.hc1286751, hpExp := Block24832.hpExp286751, ht := by decide },
  { original := ⟨24996, by norm_num⟩, p := 286771, hp := Block24832.hp286771, r := 282112, t := 33476, hrt := by decide, hc1 := Block24832.hc1286771, hpExp := Block24832.hpExp286771, ht := by decide },
  { original := ⟨24997, by norm_num⟩, p := 286777, hp := Block24832.hp286777, r := 249634, t := 179086, hrt := by decide, hc1 := Block24832.hc1286777, hpExp := Block24832.hpExp286777, ht := by decide },
  { original := ⟨24998, by norm_num⟩, p := 286789, hp := Block24832.hp286789, r := 27792, t := 74089, hrt := by decide, hc1 := Block24832.hc1286789, hpExp := Block24832.hpExp286789, ht := by decide },
  { original := ⟨24999, by norm_num⟩, p := 286789, hp := Block24832.hp286789, r := 128686, t := 69761, hrt := by decide, hc1 := Block24832.hc1286789, hpExp := Block24832.hpExp286789, ht := by decide },
  { original := ⟨25000, by norm_num⟩, p := 286789, hp := Block24832.hp286789, r := 137934, t := 142939, hrt := by decide, hc1 := Block24832.hc1286789, hpExp := Block24832.hpExp286789, ht := by decide },
  { original := ⟨25001, by norm_num⟩, p := 286813, hp := Block24832.hp286813, r := 207009, t := 140166, hrt := by decide, hc1 := Block24832.hc1286813, hpExp := Block24832.hpExp286813, ht := by decide },
  { original := ⟨25002, by norm_num⟩, p := 286831, hp := Block24832.hp286831, r := 2760, t := 137319, hrt := by decide, hc1 := Block24832.hc1286831, hpExp := Block24832.hpExp286831, ht := by decide },
  { original := ⟨25003, by norm_num⟩, p := 286927, hp := Block24832.hp286927, r := 198741, t := 171718, hrt := by decide, hc1 := Block24832.hc1286927, hpExp := Block24832.hpExp286927, ht := by decide },
  { original := ⟨25004, by norm_num⟩, p := 286981, hp := Block24832.hp286981, r := 266140, t := 69319, hrt := by decide, hc1 := Block24832.hc1286981, hpExp := Block24832.hpExp286981, ht := by decide },
  { original := ⟨25005, by norm_num⟩, p := 286987, hp := Block24832.hp286987, r := 150383, t := 67577, hrt := by decide, hc1 := Block24832.hc1286987, hpExp := Block24832.hpExp286987, ht := by decide },
  { original := ⟨25006, by norm_num⟩, p := 287003, hp := Block24832.hp287003, r := 7090, t := 162111, hrt := by decide, hc1 := Block24832.hc1287003, hpExp := Block24832.hpExp287003, ht := by decide },
  { original := ⟨25007, by norm_num⟩, p := 287057, hp := Block24832.hp287057, r := 2324, t := 89416, hrt := by decide, hc1 := Block24832.hc1287057, hpExp := Block24832.hpExp287057, ht := by decide },
  { original := ⟨25008, by norm_num⟩, p := 287057, hp := Block24832.hp287057, r := 142471, t := 111077, hrt := by decide, hc1 := Block24832.hc1287057, hpExp := Block24832.hpExp287057, ht := by decide },
  { original := ⟨25009, by norm_num⟩, p := 287057, hp := Block24832.hp287057, r := 151592, t := 86564, hrt := by decide, hc1 := Block24832.hc1287057, hpExp := Block24832.hpExp287057, ht := by decide },
  { original := ⟨25010, by norm_num⟩, p := 287059, hp := Block24832.hp287059, r := 231979, t := 6512, hrt := by decide, hc1 := Block24832.hc1287059, hpExp := Block24832.hpExp287059, ht := by decide },
  { original := ⟨25011, by norm_num⟩, p := 287087, hp := Block24832.hp287087, r := 5234, t := 227810, hrt := by decide, hc1 := Block24832.hc1287087, hpExp := Block24832.hpExp287087, ht := by decide },
  { original := ⟨25012, by norm_num⟩, p := 287087, hp := Block24832.hp287087, r := 205074, t := 159661, hrt := by decide, hc1 := Block24832.hc1287087, hpExp := Block24832.hpExp287087, ht := by decide },
  { original := ⟨25013, by norm_num⟩, p := 287087, hp := Block24832.hp287087, r := 222553, t := 186703, hrt := by decide, hc1 := Block24832.hc1287087, hpExp := Block24832.hpExp287087, ht := by decide },
  { original := ⟨25014, by norm_num⟩, p := 287093, hp := Block24832.hp287093, r := 199869, t := 212575, hrt := by decide, hc1 := Block24832.hc1287093, hpExp := Block24832.hpExp287093, ht := by decide },
  { original := ⟨25015, by norm_num⟩, p := 287099, hp := Block24832.hp287099, r := 107383, t := 179123, hrt := by decide, hc1 := Block24832.hc1287099, hpExp := Block24832.hpExp287099, ht := by decide },
  { original := ⟨25016, by norm_num⟩, p := 287099, hp := Block24832.hp287099, r := 197481, t := 128798, hrt := by decide, hc1 := Block24832.hc1287099, hpExp := Block24832.hpExp287099, ht := by decide },
  { original := ⟨25017, by norm_num⟩, p := 287099, hp := Block24832.hp287099, r := 229366, t := 266277, hrt := by decide, hc1 := Block24832.hc1287099, hpExp := Block24832.hpExp287099, ht := by decide },
  { original := ⟨25018, by norm_num⟩, p := 287107, hp := Block24832.hp287107, r := 72878, t := 161973, hrt := by decide, hc1 := Block24832.hc1287107, hpExp := Block24832.hpExp287107, ht := by decide },
  { original := ⟨25019, by norm_num⟩, p := 287117, hp := Block24832.hp287117, r := 163253, t := 36350, hrt := by decide, hc1 := Block24832.hc1287117, hpExp := Block24832.hpExp287117, ht := by decide },
  { original := ⟨25020, by norm_num⟩, p := 287137, hp := Block24832.hp287137, r := 46895, t := 15222, hrt := by decide, hc1 := Block24832.hc1287137, hpExp := Block24832.hpExp287137, ht := by decide },
  { original := ⟨25021, by norm_num⟩, p := 287173, hp := Block24832.hp287173, r := 79519, t := 285591, hrt := by decide, hc1 := Block24832.hc1287173, hpExp := Block24832.hpExp287173, ht := by decide },
  { original := ⟨25022, by norm_num⟩, p := 287179, hp := Block24832.hp287179, r := 131677, t := 130158, hrt := by decide, hc1 := Block24832.hc1287179, hpExp := Block24832.hpExp287179, ht := by decide },
  { original := ⟨25023, by norm_num⟩, p := 287191, hp := Block24832.hp287191, r := 72493, t := 110826, hrt := by decide, hc1 := Block24832.hc1287191, hpExp := Block24832.hpExp287191, ht := by decide },
  { original := ⟨25024, by norm_num⟩, p := 287191, hp := Block24832.hp287191, r := 157121, t := 67146, hrt := by decide, hc1 := Block24832.hc1287191, hpExp := Block24832.hpExp287191, ht := by decide },
  { original := ⟨25025, by norm_num⟩, p := 287191, hp := Block24832.hp287191, r := 235797, t := 109219, hrt := by decide, hc1 := Block24832.hc1287191, hpExp := Block24832.hpExp287191, ht := by decide },
  { original := ⟨25026, by norm_num⟩, p := 287219, hp := Block24832.hp287219, r := 286337, t := 146389, hrt := by decide, hc1 := Block24832.hc1287219, hpExp := Block24832.hpExp287219, ht := by decide },
  { original := ⟨25027, by norm_num⟩, p := 287237, hp := Block24832.hp287237, r := 42324, t := 117996, hrt := by decide, hc1 := Block24832.hc1287237, hpExp := Block24832.hpExp287237, ht := by decide },
  { original := ⟨25028, by norm_num⟩, p := 287239, hp := Block24832.hp287239, r := 120599, t := 185733, hrt := by decide, hc1 := Block24832.hc1287239, hpExp := Block24832.hpExp287239, ht := by decide },
  { original := ⟨25029, by norm_num⟩, p := 287257, hp := Block24832.hp287257, r := 86998, t := 47466, hrt := by decide, hc1 := Block24832.hc1287257, hpExp := Block24832.hpExp287257, ht := by decide },
  { original := ⟨25030, by norm_num⟩, p := 287257, hp := Block24832.hp287257, r := 91916, t := 210726, hrt := by decide, hc1 := Block24832.hc1287257, hpExp := Block24832.hpExp287257, ht := by decide },
  { original := ⟨25031, by norm_num⟩, p := 287257, hp := Block24832.hp287257, r := 176731, t := 29065, hrt := by decide, hc1 := Block24832.hc1287257, hpExp := Block24832.hpExp287257, ht := by decide },
  { original := ⟨25032, by norm_num⟩, p := 287269, hp := Block24832.hp287269, r := 16081, t := 34169, hrt := by decide, hc1 := Block24832.hc1287269, hpExp := Block24832.hpExp287269, ht := by decide },
  { original := ⟨25033, by norm_num⟩, p := 287269, hp := Block24832.hp287269, r := 242558, t := 34822, hrt := by decide, hc1 := Block24832.hc1287269, hpExp := Block24832.hpExp287269, ht := by decide },
  { original := ⟨25034, by norm_num⟩, p := 287269, hp := Block24832.hp287269, r := 267614, t := 218278, hrt := by decide, hc1 := Block24832.hc1287269, hpExp := Block24832.hpExp287269, ht := by decide },
  { original := ⟨25035, by norm_num⟩, p := 287281, hp := Block24832.hp287281, r := 13686, t := 19450, hrt := by decide, hc1 := Block24832.hc1287281, hpExp := Block24832.hpExp287281, ht := by decide },
  { original := ⟨25036, by norm_num⟩, p := 287291, hp := Block24832.hp287291, r := 171386, t := 170178, hrt := by decide, hc1 := Block24832.hc1287291, hpExp := Block24832.hpExp287291, ht := by decide },
  { original := ⟨25037, by norm_num⟩, p := 287291, hp := Block24832.hp287291, r := 258043, t := 252647, hrt := by decide, hc1 := Block24832.hc1287291, hpExp := Block24832.hpExp287291, ht := by decide },
  { original := ⟨25038, by norm_num⟩, p := 287291, hp := Block24832.hp287291, r := 275632, t := 151757, hrt := by decide, hc1 := Block24832.hc1287291, hpExp := Block24832.hpExp287291, ht := by decide },
  { original := ⟨25039, by norm_num⟩, p := 287297, hp := Block24832.hp287297, r := 162659, t := 97353, hrt := by decide, hc1 := Block24832.hc1287297, hpExp := Block24832.hpExp287297, ht := by decide },
  { original := ⟨25040, by norm_num⟩, p := 287327, hp := Block24832.hp287327, r := 286682, t := 91318, hrt := by decide, hc1 := Block24832.hc1287327, hpExp := Block24832.hpExp287327, ht := by decide },
  { original := ⟨25041, by norm_num⟩, p := 287333, hp := Block24832.hp287333, r := 283799, t := 198267, hrt := by decide, hc1 := Block24832.hc1287333, hpExp := Block24832.hpExp287333, ht := by decide },
  { original := ⟨25042, by norm_num⟩, p := 287347, hp := Block24832.hp287347, r := 31352, t := 170147, hrt := by decide, hc1 := Block24832.hc1287347, hpExp := Block24832.hpExp287347, ht := by decide },
  { original := ⟨25043, by norm_num⟩, p := 287383, hp := Block24832.hp287383, r := 57879, t := 79937, hrt := by decide, hc1 := Block24832.hc1287383, hpExp := Block24832.hpExp287383, ht := by decide },
  { original := ⟨25044, by norm_num⟩, p := 287387, hp := Block24832.hp287387, r := 142917, t := 268930, hrt := by decide, hc1 := Block24832.hc1287387, hpExp := Block24832.hpExp287387, ht := by decide },
  { original := ⟨25045, by norm_num⟩, p := 287387, hp := Block24832.hp287387, r := 189360, t := 45200, hrt := by decide, hc1 := Block24832.hc1287387, hpExp := Block24832.hpExp287387, ht := by decide },
  { original := ⟨25046, by norm_num⟩, p := 287387, hp := Block24832.hp287387, r := 231787, t := 260644, hrt := by decide, hc1 := Block24832.hc1287387, hpExp := Block24832.hpExp287387, ht := by decide },
  { original := ⟨25047, by norm_num⟩, p := 287393, hp := Block24832.hp287393, r := 241457, t := 133672, hrt := by decide, hc1 := Block24832.hc1287393, hpExp := Block24832.hpExp287393, ht := by decide },
  { original := ⟨25048, by norm_num⟩, p := 287437, hp := Block24832.hp287437, r := 33001, t := 71097, hrt := by decide, hc1 := Block24832.hc1287437, hpExp := Block24832.hpExp287437, ht := by decide },
  { original := ⟨25049, by norm_num⟩, p := 287437, hp := Block24832.hp287437, r := 76120, t := 98789, hrt := by decide, hc1 := Block24832.hc1287437, hpExp := Block24832.hpExp287437, ht := by decide },
  { original := ⟨25050, by norm_num⟩, p := 287437, hp := Block24832.hp287437, r := 167343, t := 117551, hrt := by decide, hc1 := Block24832.hc1287437, hpExp := Block24832.hpExp287437, ht := by decide },
  { original := ⟨25051, by norm_num⟩, p := 287449, hp := Block24832.hp287449, r := 96638, t := 257153, hrt := by decide, hc1 := Block24832.hc1287449, hpExp := Block24832.hpExp287449, ht := by decide },
  { original := ⟨25052, by norm_num⟩, p := 287491, hp := Block24832.hp287491, r := 241334, t := 201275, hrt := by decide, hc1 := Block24832.hc1287491, hpExp := Block24832.hpExp287491, ht := by decide },
  { original := ⟨25053, by norm_num⟩, p := 287501, hp := Block24832.hp287501, r := 217208, t := 114998, hrt := by decide, hc1 := Block24832.hc1287501, hpExp := Block24832.hpExp287501, ht := by decide },
  { original := ⟨25054, by norm_num⟩, p := 287537, hp := Block24832.hp287537, r := 222759, t := 17537, hrt := by decide, hc1 := Block24832.hc1287537, hpExp := Block24832.hpExp287537, ht := by decide },
  { original := ⟨25055, by norm_num⟩, p := 287549, hp := Block24832.hp287549, r := 223911, t := 224161, hrt := by decide, hc1 := Block24832.hc1287549, hpExp := Block24832.hpExp287549, ht := by decide },
  { original := ⟨25056, by norm_num⟩, p := 287629, hp := Block24832.hp287629, r := 133778, t := 207275, hrt := by decide, hc1 := Block24832.hc1287629, hpExp := Block24832.hpExp287629, ht := by decide },
  { original := ⟨25057, by norm_num⟩, p := 287629, hp := Block24832.hp287629, r := 204933, t := 167733, hrt := by decide, hc1 := Block24832.hc1287629, hpExp := Block24832.hpExp287629, ht := by decide },
  { original := ⟨25058, by norm_num⟩, p := 287629, hp := Block24832.hp287629, r := 264382, t := 200250, hrt := by decide, hc1 := Block24832.hc1287629, hpExp := Block24832.hpExp287629, ht := by decide },
  { original := ⟨25059, by norm_num⟩, p := 287669, hp := Block24832.hp287669, r := 46128, t := 111551, hrt := by decide, hc1 := Block24832.hc1287669, hpExp := Block24832.hpExp287669, ht := by decide },
  { original := ⟨25060, by norm_num⟩, p := 287669, hp := Block24832.hp287669, r := 184411, t := 96625, hrt := by decide, hc1 := Block24832.hc1287669, hpExp := Block24832.hpExp287669, ht := by decide },
  { original := ⟨25061, by norm_num⟩, p := 287669, hp := Block24832.hp287669, r := 195616, t := 79493, hrt := by decide, hc1 := Block24832.hc1287669, hpExp := Block24832.hpExp287669, ht := by decide },
  { original := ⟨25062, by norm_num⟩, p := 287671, hp := Block24832.hp287671, r := 94804, t := 249780, hrt := by decide, hc1 := Block24832.hc1287671, hpExp := Block24832.hpExp287671, ht := by decide },
  { original := ⟨25063, by norm_num⟩, p := 287681, hp := Block24832.hp287681, r := 209325, t := 140594, hrt := by decide, hc1 := Block24832.hc1287681, hpExp := Block24832.hpExp287681, ht := by decide },
  { original := ⟨25064, by norm_num⟩, p := 287701, hp := Block24832.hp287701, r := 1584, t := 157438, hrt := by decide, hc1 := Block24832.hc1287701, hpExp := Block24832.hpExp287701, ht := by decide },
  { original := ⟨25065, by norm_num⟩, p := 287747, hp := Block24832.hp287747, r := 5279, t := 209691, hrt := by decide, hc1 := Block24832.hc1287747, hpExp := Block24832.hpExp287747, ht := by decide },
  { original := ⟨25066, by norm_num⟩, p := 287783, hp := Block24832.hp287783, r := 170032, t := 159357, hrt := by decide, hc1 := Block24832.hc1287783, hpExp := Block24832.hpExp287783, ht := by decide },
  { original := ⟨25067, by norm_num⟩, p := 287813, hp := Block24832.hp287813, r := 96308, t := 56398, hrt := by decide, hc1 := Block24832.hc1287813, hpExp := Block24832.hpExp287813, ht := by decide },
  { original := ⟨25068, by norm_num⟩, p := 287821, hp := Block24832.hp287821, r := 35885, t := 91489, hrt := by decide, hc1 := Block24832.hc1287821, hpExp := Block24832.hpExp287821, ht := by decide },
  { original := ⟨25069, by norm_num⟩, p := 287849, hp := Block24832.hp287849, r := 207971, t := 229167, hrt := by decide, hc1 := Block24832.hc1287849, hpExp := Block24832.hpExp287849, ht := by decide },
  { original := ⟨25070, by norm_num⟩, p := 287851, hp := Block24832.hp287851, r := 56626, t := 29066, hrt := by decide, hc1 := Block24832.hc1287851, hpExp := Block24832.hpExp287851, ht := by decide },
  { original := ⟨25071, by norm_num⟩, p := 287851, hp := Block24832.hp287851, r := 206210, t := 187307, hrt := by decide, hc1 := Block24832.hc1287851, hpExp := Block24832.hpExp287851, ht := by decide },
  { original := ⟨25072, by norm_num⟩, p := 287851, hp := Block24832.hp287851, r := 224278, t := 71478, hrt := by decide, hc1 := Block24832.hc1287851, hpExp := Block24832.hpExp287851, ht := by decide },
  { original := ⟨25073, by norm_num⟩, p := 287857, hp := Block24832.hp287857, r := 177713, t := 109679, hrt := by decide, hc1 := Block24832.hc1287857, hpExp := Block24832.hpExp287857, ht := by decide },
  { original := ⟨25074, by norm_num⟩, p := 287863, hp := Block24832.hp287863, r := 96315, t := 46597, hrt := by decide, hc1 := Block24832.hc1287863, hpExp := Block24832.hpExp287863, ht := by decide },
  { original := ⟨25075, by norm_num⟩, p := 287867, hp := Block24832.hp287867, r := 219487, t := 228554, hrt := by decide, hc1 := Block24832.hc1287867, hpExp := Block24832.hpExp287867, ht := by decide },
  { original := ⟨25076, by norm_num⟩, p := 287887, hp := Block24832.hp287887, r := 131120, t := 104364, hrt := by decide, hc1 := Block24832.hc1287887, hpExp := Block24832.hpExp287887, ht := by decide },
  { original := ⟨25077, by norm_num⟩, p := 287921, hp := Block24832.hp287921, r := 173378, t := 257387, hrt := by decide, hc1 := Block24832.hc1287921, hpExp := Block24832.hpExp287921, ht := by decide },
  { original := ⟨25078, by norm_num⟩, p := 287939, hp := Block24832.hp287939, r := 71093, t := 39648, hrt := by decide, hc1 := Block24832.hc1287939, hpExp := Block24832.hpExp287939, ht := by decide },
  { original := ⟨25079, by norm_num⟩, p := 288023, hp := Block24832.hp288023, r := 141848, t := 166312, hrt := by decide, hc1 := Block24832.hc1288023, hpExp := Block24832.hpExp288023, ht := by decide },
  { original := ⟨25080, by norm_num⟩, p := 288049, hp := Block24832.hp288049, r := 11122, t := 43090, hrt := by decide, hc1 := Block24832.hc1288049, hpExp := Block24832.hpExp288049, ht := by decide },
  { original := ⟨25081, by norm_num⟩, p := 288061, hp := Block24832.hp288061, r := 283934, t := 5731, hrt := by decide, hc1 := Block24832.hc1288061, hpExp := Block24832.hpExp288061, ht := by decide },
  { original := ⟨25082, by norm_num⟩, p := 288077, hp := Block24832.hp288077, r := 157593, t := 124942, hrt := by decide, hc1 := Block24832.hc1288077, hpExp := Block24832.hpExp288077, ht := by decide },
  { original := ⟨25083, by norm_num⟩, p := 288109, hp := Block24832.hp288109, r := 5673, t := 268321, hrt := by decide, hc1 := Block24832.hc1288109, hpExp := Block24832.hpExp288109, ht := by decide },
  { original := ⟨25084, by norm_num⟩, p := 288109, hp := Block24832.hp288109, r := 132709, t := 227522, hrt := by decide, hc1 := Block24832.hc1288109, hpExp := Block24832.hpExp288109, ht := by decide },
  { original := ⟨25085, by norm_num⟩, p := 288109, hp := Block24832.hp288109, r := 186410, t := 80375, hrt := by decide, hc1 := Block24832.hc1288109, hpExp := Block24832.hpExp288109, ht := by decide },
  { original := ⟨25086, by norm_num⟩, p := 288137, hp := Block24832.hp288137, r := 12385, t := 192592, hrt := by decide, hc1 := Block24832.hc1288137, hpExp := Block24832.hpExp288137, ht := by decide },
  { original := ⟨25087, by norm_num⟩, p := 288137, hp := Block24832.hp288137, r := 22560, t := 223108, hrt := by decide, hc1 := Block24832.hc1288137, hpExp := Block24832.hpExp288137, ht := by decide },
  { original := ⟨25088, by norm_num⟩, p := 288137, hp := Block24832.hp288137, r := 195028, t := 160574, hrt := by decide, hc1 := Block24832.hc1288137, hpExp := Block24832.hpExp288137, ht := by decide },
  { original := ⟨25089, by norm_num⟩, p := 288179, hp := Block24832.hp288179, r := 141252, t := 216639, hrt := by decide, hc1 := Block24832.hc1288179, hpExp := Block24832.hpExp288179, ht := by decide },
  { original := ⟨25090, by norm_num⟩, p := 288181, hp := Block24832.hp288181, r := 266409, t := 241497, hrt := by decide, hc1 := Block24832.hc1288181, hpExp := Block24832.hpExp288181, ht := by decide },
  { original := ⟨25091, by norm_num⟩, p := 288191, hp := Block24832.hp288191, r := 122916, t := 196279, hrt := by decide, hc1 := Block24832.hc1288191, hpExp := Block24832.hpExp288191, ht := by decide },
  { original := ⟨25092, by norm_num⟩, p := 288191, hp := Block24832.hp288191, r := 244177, t := 135245, hrt := by decide, hc1 := Block24832.hc1288191, hpExp := Block24832.hpExp288191, ht := by decide },
  { original := ⟨25093, by norm_num⟩, p := 288191, hp := Block24832.hp288191, r := 244921, t := 244858, hrt := by decide, hc1 := Block24832.hc1288191, hpExp := Block24832.hpExp288191, ht := by decide },
  { original := ⟨25094, by norm_num⟩, p := 288199, hp := Block24832.hp288199, r := 191058, t := 163489, hrt := by decide, hc1 := Block24832.hc1288199, hpExp := Block24832.hpExp288199, ht := by decide },
  { original := ⟨25095, by norm_num⟩, p := 288209, hp := Block24832.hp288209, r := 168367, t := 156560, hrt := by decide, hc1 := Block24832.hc1288209, hpExp := Block24832.hpExp288209, ht := by decide },
  { original := ⟨25096, by norm_num⟩, p := 288241, hp := Block24832.hp288241, r := 22765, t := 161847, hrt := by decide, hc1 := Block24832.hc1288241, hpExp := Block24832.hpExp288241, ht := by decide },
  { original := ⟨25097, by norm_num⟩, p := 288247, hp := Block24832.hp288247, r := 238109, t := 69431, hrt := by decide, hc1 := Block24832.hc1288247, hpExp := Block24832.hpExp288247, ht := by decide },
  { original := ⟨25098, by norm_num⟩, p := 288257, hp := Block24832.hp288257, r := 148851, t := 143518, hrt := by decide, hc1 := Block24832.hc1288257, hpExp := Block24832.hpExp288257, ht := by decide },
  { original := ⟨25099, by norm_num⟩, p := 288257, hp := Block24832.hp288257, r := 152867, t := 80441, hrt := by decide, hc1 := Block24832.hc1288257, hpExp := Block24832.hpExp288257, ht := by decide },
  { original := ⟨25100, by norm_num⟩, p := 288257, hp := Block24832.hp288257, r := 178417, t := 64298, hrt := by decide, hc1 := Block24832.hc1288257, hpExp := Block24832.hpExp288257, ht := by decide },
  { original := ⟨25101, by norm_num⟩, p := 288283, hp := Block24832.hp288283, r := 73071, t := 144274, hrt := by decide, hc1 := Block24832.hc1288283, hpExp := Block24832.hpExp288283, ht := by decide },
  { original := ⟨25102, by norm_num⟩, p := 288293, hp := Block24832.hp288293, r := 236920, t := 40756, hrt := by decide, hc1 := Block24832.hc1288293, hpExp := Block24832.hpExp288293, ht := by decide },
  { original := ⟨25103, by norm_num⟩, p := 288307, hp := Block24832.hp288307, r := 9682, t := 169329, hrt := by decide, hc1 := Block24832.hc1288307, hpExp := Block24832.hpExp288307, ht := by decide },
  { original := ⟨25104, by norm_num⟩, p := 288307, hp := Block24832.hp288307, r := 77676, t := 244080, hrt := by decide, hc1 := Block24832.hc1288307, hpExp := Block24832.hpExp288307, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime24832 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert24832 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert24832_original : CertSeq 24832 cert24832 := by intro i; fin_cases i <;> rfl

theorem cert24832_rawRoot (i : Fin 256) : rawEval (cert24832 i).p (cert24832 i).r = 0 := by
  exact cert_rawRoot (cert24832 i)

@[simp] theorem prime24832_absNorm (i : Fin 256) :
    (prime24832 i).asIdeal.absNorm = (cert24832 i).p := by
  simp [prime24832]

@[simp] theorem prime24832_inertiaDeg (i : Fin 256) :
    (prime24832 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime24832]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert24832_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert24832_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime24832_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime24832_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
