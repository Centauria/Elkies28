import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block38400
theorem hp460619 : Nat.Prime 460619 := by norm_num
theorem hc1460619 : (K28Cubic.c1 : ZMod 460619) ≠ 0 := by decide
theorem hpExp460619 : ¬ 460619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 460619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp460627 : Nat.Prime 460627 := by norm_num
theorem hc1460627 : (K28Cubic.c1 : ZMod 460627) ≠ 0 := by decide
theorem hpExp460627 : ¬ 460627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 460627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp460633 : Nat.Prime 460633 := by norm_num
theorem hc1460633 : (K28Cubic.c1 : ZMod 460633) ≠ 0 := by decide
theorem hpExp460633 : ¬ 460633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 460633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp460637 : Nat.Prime 460637 := by norm_num
theorem hc1460637 : (K28Cubic.c1 : ZMod 460637) ≠ 0 := by decide
theorem hpExp460637 : ¬ 460637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 460637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp460657 : Nat.Prime 460657 := by norm_num
theorem hc1460657 : (K28Cubic.c1 : ZMod 460657) ≠ 0 := by decide
theorem hpExp460657 : ¬ 460657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 460657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp460673 : Nat.Prime 460673 := by norm_num
theorem hc1460673 : (K28Cubic.c1 : ZMod 460673) ≠ 0 := by decide
theorem hpExp460673 : ¬ 460673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 460673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp460709 : Nat.Prime 460709 := by norm_num
theorem hc1460709 : (K28Cubic.c1 : ZMod 460709) ≠ 0 := by decide
theorem hpExp460709 : ¬ 460709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 460709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp460711 : Nat.Prime 460711 := by norm_num
theorem hc1460711 : (K28Cubic.c1 : ZMod 460711) ≠ 0 := by decide
theorem hpExp460711 : ¬ 460711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 460711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp460721 : Nat.Prime 460721 := by norm_num
theorem hc1460721 : (K28Cubic.c1 : ZMod 460721) ≠ 0 := by decide
theorem hpExp460721 : ¬ 460721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 460721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp460771 : Nat.Prime 460771 := by norm_num
theorem hc1460771 : (K28Cubic.c1 : ZMod 460771) ≠ 0 := by decide
theorem hpExp460771 : ¬ 460771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 460771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp460777 : Nat.Prime 460777 := by norm_num
theorem hc1460777 : (K28Cubic.c1 : ZMod 460777) ≠ 0 := by decide
theorem hpExp460777 : ¬ 460777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 460777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp460787 : Nat.Prime 460787 := by norm_num
theorem hc1460787 : (K28Cubic.c1 : ZMod 460787) ≠ 0 := by decide
theorem hpExp460787 : ¬ 460787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 460787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp460793 : Nat.Prime 460793 := by norm_num
theorem hc1460793 : (K28Cubic.c1 : ZMod 460793) ≠ 0 := by decide
theorem hpExp460793 : ¬ 460793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 460793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp460813 : Nat.Prime 460813 := by norm_num
theorem hc1460813 : (K28Cubic.c1 : ZMod 460813) ≠ 0 := by decide
theorem hpExp460813 : ¬ 460813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 460813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp460829 : Nat.Prime 460829 := by norm_num
theorem hc1460829 : (K28Cubic.c1 : ZMod 460829) ≠ 0 := by decide
theorem hpExp460829 : ¬ 460829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 460829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp460841 : Nat.Prime 460841 := by norm_num
theorem hc1460841 : (K28Cubic.c1 : ZMod 460841) ≠ 0 := by decide
theorem hpExp460841 : ¬ 460841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 460841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp460919 : Nat.Prime 460919 := by norm_num
theorem hc1460919 : (K28Cubic.c1 : ZMod 460919) ≠ 0 := by decide
theorem hpExp460919 : ¬ 460919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 460919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp460937 : Nat.Prime 460937 := by norm_num
theorem hc1460937 : (K28Cubic.c1 : ZMod 460937) ≠ 0 := by decide
theorem hpExp460937 : ¬ 460937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 460937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp460949 : Nat.Prime 460949 := by norm_num
theorem hc1460949 : (K28Cubic.c1 : ZMod 460949) ≠ 0 := by decide
theorem hpExp460949 : ¬ 460949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 460949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp460973 : Nat.Prime 460973 := by norm_num
theorem hc1460973 : (K28Cubic.c1 : ZMod 460973) ≠ 0 := by decide
theorem hpExp460973 : ¬ 460973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 460973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp460979 : Nat.Prime 460979 := by norm_num
theorem hc1460979 : (K28Cubic.c1 : ZMod 460979) ≠ 0 := by decide
theorem hpExp460979 : ¬ 460979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 460979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp460981 : Nat.Prime 460981 := by norm_num
theorem hc1460981 : (K28Cubic.c1 : ZMod 460981) ≠ 0 := by decide
theorem hpExp460981 : ¬ 460981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 460981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp460987 : Nat.Prime 460987 := by norm_num
theorem hc1460987 : (K28Cubic.c1 : ZMod 460987) ≠ 0 := by decide
theorem hpExp460987 : ¬ 460987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 460987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp460991 : Nat.Prime 460991 := by norm_num
theorem hc1460991 : (K28Cubic.c1 : ZMod 460991) ≠ 0 := by decide
theorem hpExp460991 : ¬ 460991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 460991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp461009 : Nat.Prime 461009 := by norm_num
theorem hc1461009 : (K28Cubic.c1 : ZMod 461009) ≠ 0 := by decide
theorem hpExp461009 : ¬ 461009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 461009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp461011 : Nat.Prime 461011 := by norm_num
theorem hc1461011 : (K28Cubic.c1 : ZMod 461011) ≠ 0 := by decide
theorem hpExp461011 : ¬ 461011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 461011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp461017 : Nat.Prime 461017 := by norm_num
theorem hc1461017 : (K28Cubic.c1 : ZMod 461017) ≠ 0 := by decide
theorem hpExp461017 : ¬ 461017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 461017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp461051 : Nat.Prime 461051 := by norm_num
theorem hc1461051 : (K28Cubic.c1 : ZMod 461051) ≠ 0 := by decide
theorem hpExp461051 : ¬ 461051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 461051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp461053 : Nat.Prime 461053 := by norm_num
theorem hc1461053 : (K28Cubic.c1 : ZMod 461053) ≠ 0 := by decide
theorem hpExp461053 : ¬ 461053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 461053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp461093 : Nat.Prime 461093 := by norm_num
theorem hc1461093 : (K28Cubic.c1 : ZMod 461093) ≠ 0 := by decide
theorem hpExp461093 : ¬ 461093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 461093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp461143 : Nat.Prime 461143 := by norm_num
theorem hc1461143 : (K28Cubic.c1 : ZMod 461143) ≠ 0 := by decide
theorem hpExp461143 : ¬ 461143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 461143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp461147 : Nat.Prime 461147 := by norm_num
theorem hc1461147 : (K28Cubic.c1 : ZMod 461147) ≠ 0 := by decide
theorem hpExp461147 : ¬ 461147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 461147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp461171 : Nat.Prime 461171 := by norm_num
theorem hc1461171 : (K28Cubic.c1 : ZMod 461171) ≠ 0 := by decide
theorem hpExp461171 : ¬ 461171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 461171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp461233 : Nat.Prime 461233 := by norm_num
theorem hc1461233 : (K28Cubic.c1 : ZMod 461233) ≠ 0 := by decide
theorem hpExp461233 : ¬ 461233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 461233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp461239 : Nat.Prime 461239 := by norm_num
theorem hc1461239 : (K28Cubic.c1 : ZMod 461239) ≠ 0 := by decide
theorem hpExp461239 : ¬ 461239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 461239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp461269 : Nat.Prime 461269 := by norm_num
theorem hc1461269 : (K28Cubic.c1 : ZMod 461269) ≠ 0 := by decide
theorem hpExp461269 : ¬ 461269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 461269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp461273 : Nat.Prime 461273 := by norm_num
theorem hc1461273 : (K28Cubic.c1 : ZMod 461273) ≠ 0 := by decide
theorem hpExp461273 : ¬ 461273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 461273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp461297 : Nat.Prime 461297 := by norm_num
theorem hc1461297 : (K28Cubic.c1 : ZMod 461297) ≠ 0 := by decide
theorem hpExp461297 : ¬ 461297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 461297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp461309 : Nat.Prime 461309 := by norm_num
theorem hc1461309 : (K28Cubic.c1 : ZMod 461309) ≠ 0 := by decide
theorem hpExp461309 : ¬ 461309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 461309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp461323 : Nat.Prime 461323 := by norm_num
theorem hc1461323 : (K28Cubic.c1 : ZMod 461323) ≠ 0 := by decide
theorem hpExp461323 : ¬ 461323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 461323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp461327 : Nat.Prime 461327 := by norm_num
theorem hc1461327 : (K28Cubic.c1 : ZMod 461327) ≠ 0 := by decide
theorem hpExp461327 : ¬ 461327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 461327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp461333 : Nat.Prime 461333 := by norm_num
theorem hc1461333 : (K28Cubic.c1 : ZMod 461333) ≠ 0 := by decide
theorem hpExp461333 : ¬ 461333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 461333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp461359 : Nat.Prime 461359 := by norm_num
theorem hc1461359 : (K28Cubic.c1 : ZMod 461359) ≠ 0 := by decide
theorem hpExp461359 : ¬ 461359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 461359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp461393 : Nat.Prime 461393 := by norm_num
theorem hc1461393 : (K28Cubic.c1 : ZMod 461393) ≠ 0 := by decide
theorem hpExp461393 : ¬ 461393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 461393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp461407 : Nat.Prime 461407 := by norm_num
theorem hc1461407 : (K28Cubic.c1 : ZMod 461407) ≠ 0 := by decide
theorem hpExp461407 : ¬ 461407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 461407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp461411 : Nat.Prime 461411 := by norm_num
theorem hc1461411 : (K28Cubic.c1 : ZMod 461411) ≠ 0 := by decide
theorem hpExp461411 : ¬ 461411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 461411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp461413 : Nat.Prime 461413 := by norm_num
theorem hc1461413 : (K28Cubic.c1 : ZMod 461413) ≠ 0 := by decide
theorem hpExp461413 : ¬ 461413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 461413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp461437 : Nat.Prime 461437 := by norm_num
theorem hc1461437 : (K28Cubic.c1 : ZMod 461437) ≠ 0 := by decide
theorem hpExp461437 : ¬ 461437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 461437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp461441 : Nat.Prime 461441 := by norm_num
theorem hc1461441 : (K28Cubic.c1 : ZMod 461441) ≠ 0 := by decide
theorem hpExp461441 : ¬ 461441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 461441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp461443 : Nat.Prime 461443 := by norm_num
theorem hc1461443 : (K28Cubic.c1 : ZMod 461443) ≠ 0 := by decide
theorem hpExp461443 : ¬ 461443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 461443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp461507 : Nat.Prime 461507 := by norm_num
theorem hc1461507 : (K28Cubic.c1 : ZMod 461507) ≠ 0 := by decide
theorem hpExp461507 : ¬ 461507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 461507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp461521 : Nat.Prime 461521 := by norm_num
theorem hc1461521 : (K28Cubic.c1 : ZMod 461521) ≠ 0 := by decide
theorem hpExp461521 : ¬ 461521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 461521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp461569 : Nat.Prime 461569 := by norm_num
theorem hc1461569 : (K28Cubic.c1 : ZMod 461569) ≠ 0 := by decide
theorem hpExp461569 : ¬ 461569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 461569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp461603 : Nat.Prime 461603 := by norm_num
theorem hc1461603 : (K28Cubic.c1 : ZMod 461603) ≠ 0 := by decide
theorem hpExp461603 : ¬ 461603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 461603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp461609 : Nat.Prime 461609 := by norm_num
theorem hc1461609 : (K28Cubic.c1 : ZMod 461609) ≠ 0 := by decide
theorem hpExp461609 : ¬ 461609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 461609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp461627 : Nat.Prime 461627 := by norm_num
theorem hc1461627 : (K28Cubic.c1 : ZMod 461627) ≠ 0 := by decide
theorem hpExp461627 : ¬ 461627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 461627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp461653 : Nat.Prime 461653 := by norm_num
theorem hc1461653 : (K28Cubic.c1 : ZMod 461653) ≠ 0 := by decide
theorem hpExp461653 : ¬ 461653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 461653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp461687 : Nat.Prime 461687 := by norm_num
theorem hc1461687 : (K28Cubic.c1 : ZMod 461687) ≠ 0 := by decide
theorem hpExp461687 : ¬ 461687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 461687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp461689 : Nat.Prime 461689 := by norm_num
theorem hc1461689 : (K28Cubic.c1 : ZMod 461689) ≠ 0 := by decide
theorem hpExp461689 : ¬ 461689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 461689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp461707 : Nat.Prime 461707 := by norm_num
theorem hc1461707 : (K28Cubic.c1 : ZMod 461707) ≠ 0 := by decide
theorem hpExp461707 : ¬ 461707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 461707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp461717 : Nat.Prime 461717 := by norm_num
theorem hc1461717 : (K28Cubic.c1 : ZMod 461717) ≠ 0 := by decide
theorem hpExp461717 : ¬ 461717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 461717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp461801 : Nat.Prime 461801 := by norm_num
theorem hc1461801 : (K28Cubic.c1 : ZMod 461801) ≠ 0 := by decide
theorem hpExp461801 : ¬ 461801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 461801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp461803 : Nat.Prime 461803 := by norm_num
theorem hc1461803 : (K28Cubic.c1 : ZMod 461803) ≠ 0 := by decide
theorem hpExp461803 : ¬ 461803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 461803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp461819 : Nat.Prime 461819 := by norm_num
theorem hc1461819 : (K28Cubic.c1 : ZMod 461819) ≠ 0 := by decide
theorem hpExp461819 : ¬ 461819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 461819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp461861 : Nat.Prime 461861 := by norm_num
theorem hc1461861 : (K28Cubic.c1 : ZMod 461861) ≠ 0 := by decide
theorem hpExp461861 : ¬ 461861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 461861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp461887 : Nat.Prime 461887 := by norm_num
theorem hc1461887 : (K28Cubic.c1 : ZMod 461887) ≠ 0 := by decide
theorem hpExp461887 : ¬ 461887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 461887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp461891 : Nat.Prime 461891 := by norm_num
theorem hc1461891 : (K28Cubic.c1 : ZMod 461891) ≠ 0 := by decide
theorem hpExp461891 : ¬ 461891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 461891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp461917 : Nat.Prime 461917 := by norm_num
theorem hc1461917 : (K28Cubic.c1 : ZMod 461917) ≠ 0 := by decide
theorem hpExp461917 : ¬ 461917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 461917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp461921 : Nat.Prime 461921 := by norm_num
theorem hc1461921 : (K28Cubic.c1 : ZMod 461921) ≠ 0 := by decide
theorem hpExp461921 : ¬ 461921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 461921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp461957 : Nat.Prime 461957 := by norm_num
theorem hc1461957 : (K28Cubic.c1 : ZMod 461957) ≠ 0 := by decide
theorem hpExp461957 : ¬ 461957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 461957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp461977 : Nat.Prime 461977 := by norm_num
theorem hc1461977 : (K28Cubic.c1 : ZMod 461977) ≠ 0 := by decide
theorem hpExp461977 : ¬ 461977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 461977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp461983 : Nat.Prime 461983 := by norm_num
theorem hc1461983 : (K28Cubic.c1 : ZMod 461983) ≠ 0 := by decide
theorem hpExp461983 : ¬ 461983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 461983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp462013 : Nat.Prime 462013 := by norm_num
theorem hc1462013 : (K28Cubic.c1 : ZMod 462013) ≠ 0 := by decide
theorem hpExp462013 : ¬ 462013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 462013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp462073 : Nat.Prime 462073 := by norm_num
theorem hc1462073 : (K28Cubic.c1 : ZMod 462073) ≠ 0 := by decide
theorem hpExp462073 : ¬ 462073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 462073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp462079 : Nat.Prime 462079 := by norm_num
theorem hc1462079 : (K28Cubic.c1 : ZMod 462079) ≠ 0 := by decide
theorem hpExp462079 : ¬ 462079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 462079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp462103 : Nat.Prime 462103 := by norm_num
theorem hc1462103 : (K28Cubic.c1 : ZMod 462103) ≠ 0 := by decide
theorem hpExp462103 : ¬ 462103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 462103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp462109 : Nat.Prime 462109 := by norm_num
theorem hc1462109 : (K28Cubic.c1 : ZMod 462109) ≠ 0 := by decide
theorem hpExp462109 : ¬ 462109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 462109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp462113 : Nat.Prime 462113 := by norm_num
theorem hc1462113 : (K28Cubic.c1 : ZMod 462113) ≠ 0 := by decide
theorem hpExp462113 : ¬ 462113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 462113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp462149 : Nat.Prime 462149 := by norm_num
theorem hc1462149 : (K28Cubic.c1 : ZMod 462149) ≠ 0 := by decide
theorem hpExp462149 : ¬ 462149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 462149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp462181 : Nat.Prime 462181 := by norm_num
theorem hc1462181 : (K28Cubic.c1 : ZMod 462181) ≠ 0 := by decide
theorem hpExp462181 : ¬ 462181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 462181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp462199 : Nat.Prime 462199 := by norm_num
theorem hc1462199 : (K28Cubic.c1 : ZMod 462199) ≠ 0 := by decide
theorem hpExp462199 : ¬ 462199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 462199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp462263 : Nat.Prime 462263 := by norm_num
theorem hc1462263 : (K28Cubic.c1 : ZMod 462263) ≠ 0 := by decide
theorem hpExp462263 : ¬ 462263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 462263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp462337 : Nat.Prime 462337 := by norm_num
theorem hc1462337 : (K28Cubic.c1 : ZMod 462337) ≠ 0 := by decide
theorem hpExp462337 : ¬ 462337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 462337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp462373 : Nat.Prime 462373 := by norm_num
theorem hc1462373 : (K28Cubic.c1 : ZMod 462373) ≠ 0 := by decide
theorem hpExp462373 : ¬ 462373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 462373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp462409 : Nat.Prime 462409 := by norm_num
theorem hc1462409 : (K28Cubic.c1 : ZMod 462409) ≠ 0 := by decide
theorem hpExp462409 : ¬ 462409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 462409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp462419 : Nat.Prime 462419 := by norm_num
theorem hc1462419 : (K28Cubic.c1 : ZMod 462419) ≠ 0 := by decide
theorem hpExp462419 : ¬ 462419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 462419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp462437 : Nat.Prime 462437 := by norm_num
theorem hc1462437 : (K28Cubic.c1 : ZMod 462437) ≠ 0 := by decide
theorem hpExp462437 : ¬ 462437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 462437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp462443 : Nat.Prime 462443 := by norm_num
theorem hc1462443 : (K28Cubic.c1 : ZMod 462443) ≠ 0 := by decide
theorem hpExp462443 : ¬ 462443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 462443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp462467 : Nat.Prime 462467 := by norm_num
theorem hc1462467 : (K28Cubic.c1 : ZMod 462467) ≠ 0 := by decide
theorem hpExp462467 : ¬ 462467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 462467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp462481 : Nat.Prime 462481 := by norm_num
theorem hc1462481 : (K28Cubic.c1 : ZMod 462481) ≠ 0 := by decide
theorem hpExp462481 : ¬ 462481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 462481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp462491 : Nat.Prime 462491 := by norm_num
theorem hc1462491 : (K28Cubic.c1 : ZMod 462491) ≠ 0 := by decide
theorem hpExp462491 : ¬ 462491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 462491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp462529 : Nat.Prime 462529 := by norm_num
theorem hc1462529 : (K28Cubic.c1 : ZMod 462529) ≠ 0 := by decide
theorem hpExp462529 : ¬ 462529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 462529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp462557 : Nat.Prime 462557 := by norm_num
theorem hc1462557 : (K28Cubic.c1 : ZMod 462557) ≠ 0 := by decide
theorem hpExp462557 : ¬ 462557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 462557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp462569 : Nat.Prime 462569 := by norm_num
theorem hc1462569 : (K28Cubic.c1 : ZMod 462569) ≠ 0 := by decide
theorem hpExp462569 : ¬ 462569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 462569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp462589 : Nat.Prime 462589 := by norm_num
theorem hc1462589 : (K28Cubic.c1 : ZMod 462589) ≠ 0 := by decide
theorem hpExp462589 : ¬ 462589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 462589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp462607 : Nat.Prime 462607 := by norm_num
theorem hc1462607 : (K28Cubic.c1 : ZMod 462607) ≠ 0 := by decide
theorem hpExp462607 : ¬ 462607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 462607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp462629 : Nat.Prime 462629 := by norm_num
theorem hc1462629 : (K28Cubic.c1 : ZMod 462629) ≠ 0 := by decide
theorem hpExp462629 : ¬ 462629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 462629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp462643 : Nat.Prime 462643 := by norm_num
theorem hc1462643 : (K28Cubic.c1 : ZMod 462643) ≠ 0 := by decide
theorem hpExp462643 : ¬ 462643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 462643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp462659 : Nat.Prime 462659 := by norm_num
theorem hc1462659 : (K28Cubic.c1 : ZMod 462659) ≠ 0 := by decide
theorem hpExp462659 : ¬ 462659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 462659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp462667 : Nat.Prime 462667 := by norm_num
theorem hc1462667 : (K28Cubic.c1 : ZMod 462667) ≠ 0 := by decide
theorem hpExp462667 : ¬ 462667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 462667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp462673 : Nat.Prime 462673 := by norm_num
theorem hc1462673 : (K28Cubic.c1 : ZMod 462673) ≠ 0 := by decide
theorem hpExp462673 : ¬ 462673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 462673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp462713 : Nat.Prime 462713 := by norm_num
theorem hc1462713 : (K28Cubic.c1 : ZMod 462713) ≠ 0 := by decide
theorem hpExp462713 : ¬ 462713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 462713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp462719 : Nat.Prime 462719 := by norm_num
theorem hc1462719 : (K28Cubic.c1 : ZMod 462719) ≠ 0 := by decide
theorem hpExp462719 : ¬ 462719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 462719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp462733 : Nat.Prime 462733 := by norm_num
theorem hc1462733 : (K28Cubic.c1 : ZMod 462733) ≠ 0 := by decide
theorem hpExp462733 : ¬ 462733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 462733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp462739 : Nat.Prime 462739 := by norm_num
theorem hc1462739 : (K28Cubic.c1 : ZMod 462739) ≠ 0 := by decide
theorem hpExp462739 : ¬ 462739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 462739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp462773 : Nat.Prime 462773 := by norm_num
theorem hc1462773 : (K28Cubic.c1 : ZMod 462773) ≠ 0 := by decide
theorem hpExp462773 : ¬ 462773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 462773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp462827 : Nat.Prime 462827 := by norm_num
theorem hc1462827 : (K28Cubic.c1 : ZMod 462827) ≠ 0 := by decide
theorem hpExp462827 : ¬ 462827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 462827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp462841 : Nat.Prime 462841 := by norm_num
theorem hc1462841 : (K28Cubic.c1 : ZMod 462841) ≠ 0 := by decide
theorem hpExp462841 : ¬ 462841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 462841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp462851 : Nat.Prime 462851 := by norm_num
theorem hc1462851 : (K28Cubic.c1 : ZMod 462851) ≠ 0 := by decide
theorem hpExp462851 : ¬ 462851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 462851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp462863 : Nat.Prime 462863 := by norm_num
theorem hc1462863 : (K28Cubic.c1 : ZMod 462863) ≠ 0 := by decide
theorem hpExp462863 : ¬ 462863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 462863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp462881 : Nat.Prime 462881 := by norm_num
theorem hc1462881 : (K28Cubic.c1 : ZMod 462881) ≠ 0 := by decide
theorem hpExp462881 : ¬ 462881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 462881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp462887 : Nat.Prime 462887 := by norm_num
theorem hc1462887 : (K28Cubic.c1 : ZMod 462887) ≠ 0 := by decide
theorem hpExp462887 : ¬ 462887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 462887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp462911 : Nat.Prime 462911 := by norm_num
theorem hc1462911 : (K28Cubic.c1 : ZMod 462911) ≠ 0 := by decide
theorem hpExp462911 : ¬ 462911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 462911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp462953 : Nat.Prime 462953 := by norm_num
theorem hc1462953 : (K28Cubic.c1 : ZMod 462953) ≠ 0 := by decide
theorem hpExp462953 : ¬ 462953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 462953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp462983 : Nat.Prime 462983 := by norm_num
theorem hc1462983 : (K28Cubic.c1 : ZMod 462983) ≠ 0 := by decide
theorem hpExp462983 : ¬ 462983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 462983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp463031 : Nat.Prime 463031 := by norm_num
theorem hc1463031 : (K28Cubic.c1 : ZMod 463031) ≠ 0 := by decide
theorem hpExp463031 : ¬ 463031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 463031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp463093 : Nat.Prime 463093 := by norm_num
theorem hc1463093 : (K28Cubic.c1 : ZMod 463093) ≠ 0 := by decide
theorem hpExp463093 : ¬ 463093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 463093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp463103 : Nat.Prime 463103 := by norm_num
theorem hc1463103 : (K28Cubic.c1 : ZMod 463103) ≠ 0 := by decide
theorem hpExp463103 : ¬ 463103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 463103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp463181 : Nat.Prime 463181 := by norm_num
theorem hc1463181 : (K28Cubic.c1 : ZMod 463181) ≠ 0 := by decide
theorem hpExp463181 : ¬ 463181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 463181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp463189 : Nat.Prime 463189 := by norm_num
theorem hc1463189 : (K28Cubic.c1 : ZMod 463189) ≠ 0 := by decide
theorem hpExp463189 : ¬ 463189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 463189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp463207 : Nat.Prime 463207 := by norm_num
theorem hc1463207 : (K28Cubic.c1 : ZMod 463207) ≠ 0 := by decide
theorem hpExp463207 : ¬ 463207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 463207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp463231 : Nat.Prime 463231 := by norm_num
theorem hc1463231 : (K28Cubic.c1 : ZMod 463231) ≠ 0 := by decide
theorem hpExp463231 : ¬ 463231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 463231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp463247 : Nat.Prime 463247 := by norm_num
theorem hc1463247 : (K28Cubic.c1 : ZMod 463247) ≠ 0 := by decide
theorem hpExp463247 : ¬ 463247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 463247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp463249 : Nat.Prime 463249 := by norm_num
theorem hc1463249 : (K28Cubic.c1 : ZMod 463249) ≠ 0 := by decide
theorem hpExp463249 : ¬ 463249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 463249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp463261 : Nat.Prime 463261 := by norm_num
theorem hc1463261 : (K28Cubic.c1 : ZMod 463261) ≠ 0 := by decide
theorem hpExp463261 : ¬ 463261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 463261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp463283 : Nat.Prime 463283 := by norm_num
theorem hc1463283 : (K28Cubic.c1 : ZMod 463283) ≠ 0 := by decide
theorem hpExp463283 : ¬ 463283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 463283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp463291 : Nat.Prime 463291 := by norm_num
theorem hc1463291 : (K28Cubic.c1 : ZMod 463291) ≠ 0 := by decide
theorem hpExp463291 : ¬ 463291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 463291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp463297 : Nat.Prime 463297 := by norm_num
theorem hc1463297 : (K28Cubic.c1 : ZMod 463297) ≠ 0 := by decide
theorem hpExp463297 : ¬ 463297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 463297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp463303 : Nat.Prime 463303 := by norm_num
theorem hc1463303 : (K28Cubic.c1 : ZMod 463303) ≠ 0 := by decide
theorem hpExp463303 : ¬ 463303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 463303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp463313 : Nat.Prime 463313 := by norm_num
theorem hc1463313 : (K28Cubic.c1 : ZMod 463313) ≠ 0 := by decide
theorem hpExp463313 : ¬ 463313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 463313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp463319 : Nat.Prime 463319 := by norm_num
theorem hc1463319 : (K28Cubic.c1 : ZMod 463319) ≠ 0 := by decide
theorem hpExp463319 : ¬ 463319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 463319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp463343 : Nat.Prime 463343 := by norm_num
theorem hc1463343 : (K28Cubic.c1 : ZMod 463343) ≠ 0 := by decide
theorem hpExp463343 : ¬ 463343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 463343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp463387 : Nat.Prime 463387 := by norm_num
theorem hc1463387 : (K28Cubic.c1 : ZMod 463387) ≠ 0 := by decide
theorem hpExp463387 : ¬ 463387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 463387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp463433 : Nat.Prime 463433 := by norm_num
theorem hc1463433 : (K28Cubic.c1 : ZMod 463433) ≠ 0 := by decide
theorem hpExp463433 : ¬ 463433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 463433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp463447 : Nat.Prime 463447 := by norm_num
theorem hc1463447 : (K28Cubic.c1 : ZMod 463447) ≠ 0 := by decide
theorem hpExp463447 : ¬ 463447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 463447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp463451 : Nat.Prime 463451 := by norm_num
theorem hc1463451 : (K28Cubic.c1 : ZMod 463451) ≠ 0 := by decide
theorem hpExp463451 : ¬ 463451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 463451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp463453 : Nat.Prime 463453 := by norm_num
theorem hc1463453 : (K28Cubic.c1 : ZMod 463453) ≠ 0 := by decide
theorem hpExp463453 : ¬ 463453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 463453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp463457 : Nat.Prime 463457 := by norm_num
theorem hc1463457 : (K28Cubic.c1 : ZMod 463457) ≠ 0 := by decide
theorem hpExp463457 : ¬ 463457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 463457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp463459 : Nat.Prime 463459 := by norm_num
theorem hc1463459 : (K28Cubic.c1 : ZMod 463459) ≠ 0 := by decide
theorem hpExp463459 : ¬ 463459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 463459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp463501 : Nat.Prime 463501 := by norm_num
theorem hc1463501 : (K28Cubic.c1 : ZMod 463501) ≠ 0 := by decide
theorem hpExp463501 : ¬ 463501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 463501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp463511 : Nat.Prime 463511 := by norm_num
theorem hc1463511 : (K28Cubic.c1 : ZMod 463511) ≠ 0 := by decide
theorem hpExp463511 : ¬ 463511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 463511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp463513 : Nat.Prime 463513 := by norm_num
theorem hc1463513 : (K28Cubic.c1 : ZMod 463513) ≠ 0 := by decide
theorem hpExp463513 : ¬ 463513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 463513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp463523 : Nat.Prime 463523 := by norm_num
theorem hc1463523 : (K28Cubic.c1 : ZMod 463523) ≠ 0 := by decide
theorem hpExp463523 : ¬ 463523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 463523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp463537 : Nat.Prime 463537 := by norm_num
theorem hc1463537 : (K28Cubic.c1 : ZMod 463537) ≠ 0 := by decide
theorem hpExp463537 : ¬ 463537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 463537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp463549 : Nat.Prime 463549 := by norm_num
theorem hc1463549 : (K28Cubic.c1 : ZMod 463549) ≠ 0 := by decide
theorem hpExp463549 : ¬ 463549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 463549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp463613 : Nat.Prime 463613 := by norm_num
theorem hc1463613 : (K28Cubic.c1 : ZMod 463613) ≠ 0 := by decide
theorem hpExp463613 : ¬ 463613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 463613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp463627 : Nat.Prime 463627 := by norm_num
theorem hc1463627 : (K28Cubic.c1 : ZMod 463627) ≠ 0 := by decide
theorem hpExp463627 : ¬ 463627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 463627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp463633 : Nat.Prime 463633 := by norm_num
theorem hc1463633 : (K28Cubic.c1 : ZMod 463633) ≠ 0 := by decide
theorem hpExp463633 : ¬ 463633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 463633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp463649 : Nat.Prime 463649 := by norm_num
theorem hc1463649 : (K28Cubic.c1 : ZMod 463649) ≠ 0 := by decide
theorem hpExp463649 : ¬ 463649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 463649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp463663 : Nat.Prime 463663 := by norm_num
theorem hc1463663 : (K28Cubic.c1 : ZMod 463663) ≠ 0 := by decide
theorem hpExp463663 : ¬ 463663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 463663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp463679 : Nat.Prime 463679 := by norm_num
theorem hc1463679 : (K28Cubic.c1 : ZMod 463679) ≠ 0 := by decide
theorem hpExp463679 : ¬ 463679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 463679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp463717 : Nat.Prime 463717 := by norm_num
theorem hc1463717 : (K28Cubic.c1 : ZMod 463717) ≠ 0 := by decide
theorem hpExp463717 : ¬ 463717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 463717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp463747 : Nat.Prime 463747 := by norm_num
theorem hc1463747 : (K28Cubic.c1 : ZMod 463747) ≠ 0 := by decide
theorem hpExp463747 : ¬ 463747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 463747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp463753 : Nat.Prime 463753 := by norm_num
theorem hc1463753 : (K28Cubic.c1 : ZMod 463753) ≠ 0 := by decide
theorem hpExp463753 : ¬ 463753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 463753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp463763 : Nat.Prime 463763 := by norm_num
theorem hc1463763 : (K28Cubic.c1 : ZMod 463763) ≠ 0 := by decide
theorem hpExp463763 : ¬ 463763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 463763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp463781 : Nat.Prime 463781 := by norm_num
theorem hc1463781 : (K28Cubic.c1 : ZMod 463781) ≠ 0 := by decide
theorem hpExp463781 : ¬ 463781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 463781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp463807 : Nat.Prime 463807 := by norm_num
theorem hc1463807 : (K28Cubic.c1 : ZMod 463807) ≠ 0 := by decide
theorem hpExp463807 : ¬ 463807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 463807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp463823 : Nat.Prime 463823 := by norm_num
theorem hc1463823 : (K28Cubic.c1 : ZMod 463823) ≠ 0 := by decide
theorem hpExp463823 : ¬ 463823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 463823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp463829 : Nat.Prime 463829 := by norm_num
theorem hc1463829 : (K28Cubic.c1 : ZMod 463829) ≠ 0 := by decide
theorem hpExp463829 : ¬ 463829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 463829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp463849 : Nat.Prime 463849 := by norm_num
theorem hc1463849 : (K28Cubic.c1 : ZMod 463849) ≠ 0 := by decide
theorem hpExp463849 : ¬ 463849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 463849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp463861 : Nat.Prime 463861 := by norm_num
theorem hc1463861 : (K28Cubic.c1 : ZMod 463861) ≠ 0 := by decide
theorem hpExp463861 : ¬ 463861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 463861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp463867 : Nat.Prime 463867 := by norm_num
theorem hc1463867 : (K28Cubic.c1 : ZMod 463867) ≠ 0 := by decide
theorem hpExp463867 : ¬ 463867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 463867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp463873 : Nat.Prime 463873 := by norm_num
theorem hc1463873 : (K28Cubic.c1 : ZMod 463873) ≠ 0 := by decide
theorem hpExp463873 : ¬ 463873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 463873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp463891 : Nat.Prime 463891 := by norm_num
theorem hc1463891 : (K28Cubic.c1 : ZMod 463891) ≠ 0 := by decide
theorem hpExp463891 : ¬ 463891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 463891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp463907 : Nat.Prime 463907 := by norm_num
theorem hc1463907 : (K28Cubic.c1 : ZMod 463907) ≠ 0 := by decide
theorem hpExp463907 : ¬ 463907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 463907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp463919 : Nat.Prime 463919 := by norm_num
theorem hc1463919 : (K28Cubic.c1 : ZMod 463919) ≠ 0 := by decide
theorem hpExp463919 : ¬ 463919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 463919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp463921 : Nat.Prime 463921 := by norm_num
theorem hc1463921 : (K28Cubic.c1 : ZMod 463921) ≠ 0 := by decide
theorem hpExp463921 : ¬ 463921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 463921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp463949 : Nat.Prime 463949 := by norm_num
theorem hc1463949 : (K28Cubic.c1 : ZMod 463949) ≠ 0 := by decide
theorem hpExp463949 : ¬ 463949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 463949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp463963 : Nat.Prime 463963 := by norm_num
theorem hc1463963 : (K28Cubic.c1 : ZMod 463963) ≠ 0 := by decide
theorem hpExp463963 : ¬ 463963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 463963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp463993 : Nat.Prime 463993 := by norm_num
theorem hc1463993 : (K28Cubic.c1 : ZMod 463993) ≠ 0 := by decide
theorem hpExp463993 : ¬ 463993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 463993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block38400

/-- Raw-root certificates 38400 through 38655; original columns are stored explicitly. -/
def cert38400 : Fin 256 → RootCert := ![
  { original := ⟨38417, by norm_num⟩, p := 460619, hp := Block38400.hp460619, r := 409463, t := 329278, hrt := by decide, hc1 := Block38400.hc1460619, hpExp := Block38400.hpExp460619, ht := by decide },
  { original := ⟨38418, by norm_num⟩, p := 460627, hp := Block38400.hp460627, r := 243213, t := 53907, hrt := by decide, hc1 := Block38400.hc1460627, hpExp := Block38400.hpExp460627, ht := by decide },
  { original := ⟨38419, by norm_num⟩, p := 460633, hp := Block38400.hp460633, r := 178294, t := 344140, hrt := by decide, hc1 := Block38400.hc1460633, hpExp := Block38400.hpExp460633, ht := by decide },
  { original := ⟨38420, by norm_num⟩, p := 460633, hp := Block38400.hp460633, r := 240850, t := 118838, hrt := by decide, hc1 := Block38400.hc1460633, hpExp := Block38400.hpExp460633, ht := by decide },
  { original := ⟨38421, by norm_num⟩, p := 460633, hp := Block38400.hp460633, r := 278128, t := 458288, hrt := by decide, hc1 := Block38400.hc1460633, hpExp := Block38400.hpExp460633, ht := by decide },
  { original := ⟨38422, by norm_num⟩, p := 460637, hp := Block38400.hp460637, r := 112801, t := 177437, hrt := by decide, hc1 := Block38400.hc1460637, hpExp := Block38400.hpExp460637, ht := by decide },
  { original := ⟨38423, by norm_num⟩, p := 460637, hp := Block38400.hp460637, r := 153316, t := 175202, hrt := by decide, hc1 := Block38400.hc1460637, hpExp := Block38400.hpExp460637, ht := by decide },
  { original := ⟨38424, by norm_num⟩, p := 460637, hp := Block38400.hp460637, r := 168955, t := 107998, hrt := by decide, hc1 := Block38400.hc1460637, hpExp := Block38400.hpExp460637, ht := by decide },
  { original := ⟨38425, by norm_num⟩, p := 460657, hp := Block38400.hp460657, r := 231401, t := 330401, hrt := by decide, hc1 := Block38400.hc1460657, hpExp := Block38400.hpExp460657, ht := by decide },
  { original := ⟨38426, by norm_num⟩, p := 460657, hp := Block38400.hp460657, r := 355995, t := 205727, hrt := by decide, hc1 := Block38400.hc1460657, hpExp := Block38400.hpExp460657, ht := by decide },
  { original := ⟨38427, by norm_num⟩, p := 460657, hp := Block38400.hp460657, r := 397687, t := 385186, hrt := by decide, hc1 := Block38400.hc1460657, hpExp := Block38400.hpExp460657, ht := by decide },
  { original := ⟨38428, by norm_num⟩, p := 460673, hp := Block38400.hp460673, r := 116952, t := 84287, hrt := by decide, hc1 := Block38400.hc1460673, hpExp := Block38400.hpExp460673, ht := by decide },
  { original := ⟨38429, by norm_num⟩, p := 460709, hp := Block38400.hp460709, r := 174046, t := 168177, hrt := by decide, hc1 := Block38400.hc1460709, hpExp := Block38400.hpExp460709, ht := by decide },
  { original := ⟨38430, by norm_num⟩, p := 460709, hp := Block38400.hp460709, r := 230543, t := 268383, hrt := by decide, hc1 := Block38400.hc1460709, hpExp := Block38400.hpExp460709, ht := by decide },
  { original := ⟨38431, by norm_num⟩, p := 460709, hp := Block38400.hp460709, r := 265041, t := 24149, hrt := by decide, hc1 := Block38400.hc1460709, hpExp := Block38400.hpExp460709, ht := by decide },
  { original := ⟨38432, by norm_num⟩, p := 460711, hp := Block38400.hp460711, r := 314006, t := 193404, hrt := by decide, hc1 := Block38400.hc1460711, hpExp := Block38400.hpExp460711, ht := by decide },
  { original := ⟨38433, by norm_num⟩, p := 460721, hp := Block38400.hp460721, r := 369405, t := 226752, hrt := by decide, hc1 := Block38400.hc1460721, hpExp := Block38400.hpExp460721, ht := by decide },
  { original := ⟨38434, by norm_num⟩, p := 460771, hp := Block38400.hp460771, r := 422030, t := 31410, hrt := by decide, hc1 := Block38400.hc1460771, hpExp := Block38400.hpExp460771, ht := by decide },
  { original := ⟨38435, by norm_num⟩, p := 460777, hp := Block38400.hp460777, r := 166459, t := 202345, hrt := by decide, hc1 := Block38400.hc1460777, hpExp := Block38400.hpExp460777, ht := by decide },
  { original := ⟨38436, by norm_num⟩, p := 460787, hp := Block38400.hp460787, r := 110230, t := 402711, hrt := by decide, hc1 := Block38400.hc1460787, hpExp := Block38400.hpExp460787, ht := by decide },
  { original := ⟨38437, by norm_num⟩, p := 460787, hp := Block38400.hp460787, r := 157507, t := 96714, hrt := by decide, hc1 := Block38400.hc1460787, hpExp := Block38400.hpExp460787, ht := by decide },
  { original := ⟨38438, by norm_num⟩, p := 460787, hp := Block38400.hp460787, r := 346224, t := 422149, hrt := by decide, hc1 := Block38400.hc1460787, hpExp := Block38400.hpExp460787, ht := by decide },
  { original := ⟨38439, by norm_num⟩, p := 460793, hp := Block38400.hp460793, r := 132963, t := 58266, hrt := by decide, hc1 := Block38400.hc1460793, hpExp := Block38400.hpExp460793, ht := by decide },
  { original := ⟨38440, by norm_num⟩, p := 460813, hp := Block38400.hp460813, r := 185478, t := 366084, hrt := by decide, hc1 := Block38400.hc1460813, hpExp := Block38400.hpExp460813, ht := by decide },
  { original := ⟨38441, by norm_num⟩, p := 460829, hp := Block38400.hp460829, r := 420645, t := 215975, hrt := by decide, hc1 := Block38400.hc1460829, hpExp := Block38400.hpExp460829, ht := by decide },
  { original := ⟨38442, by norm_num⟩, p := 460841, hp := Block38400.hp460841, r := 163047, t := 432914, hrt := by decide, hc1 := Block38400.hc1460841, hpExp := Block38400.hpExp460841, ht := by decide },
  { original := ⟨38443, by norm_num⟩, p := 460919, hp := Block38400.hp460919, r := 72770, t := 331897, hrt := by decide, hc1 := Block38400.hc1460919, hpExp := Block38400.hpExp460919, ht := by decide },
  { original := ⟨38444, by norm_num⟩, p := 460937, hp := Block38400.hp460937, r := 406852, t := 37479, hrt := by decide, hc1 := Block38400.hc1460937, hpExp := Block38400.hpExp460937, ht := by decide },
  { original := ⟨38445, by norm_num⟩, p := 460949, hp := Block38400.hp460949, r := 198664, t := 196834, hrt := by decide, hc1 := Block38400.hc1460949, hpExp := Block38400.hpExp460949, ht := by decide },
  { original := ⟨38446, by norm_num⟩, p := 460973, hp := Block38400.hp460973, r := 171992, t := 58427, hrt := by decide, hc1 := Block38400.hc1460973, hpExp := Block38400.hpExp460973, ht := by decide },
  { original := ⟨38447, by norm_num⟩, p := 460979, hp := Block38400.hp460979, r := 247522, t := 20497, hrt := by decide, hc1 := Block38400.hc1460979, hpExp := Block38400.hpExp460979, ht := by decide },
  { original := ⟨38448, by norm_num⟩, p := 460981, hp := Block38400.hp460981, r := 331676, t := 173585, hrt := by decide, hc1 := Block38400.hc1460981, hpExp := Block38400.hpExp460981, ht := by decide },
  { original := ⟨38449, by norm_num⟩, p := 460987, hp := Block38400.hp460987, r := 54738, t := 435181, hrt := by decide, hc1 := Block38400.hc1460987, hpExp := Block38400.hpExp460987, ht := by decide },
  { original := ⟨38450, by norm_num⟩, p := 460987, hp := Block38400.hp460987, r := 75361, t := 231370, hrt := by decide, hc1 := Block38400.hc1460987, hpExp := Block38400.hpExp460987, ht := by decide },
  { original := ⟨38451, by norm_num⟩, p := 460987, hp := Block38400.hp460987, r := 88043, t := 255423, hrt := by decide, hc1 := Block38400.hc1460987, hpExp := Block38400.hpExp460987, ht := by decide },
  { original := ⟨38452, by norm_num⟩, p := 460991, hp := Block38400.hp460991, r := 177005, t := 376426, hrt := by decide, hc1 := Block38400.hc1460991, hpExp := Block38400.hpExp460991, ht := by decide },
  { original := ⟨38453, by norm_num⟩, p := 461009, hp := Block38400.hp461009, r := 2325, t := 169915, hrt := by decide, hc1 := Block38400.hc1461009, hpExp := Block38400.hpExp461009, ht := by decide },
  { original := ⟨38454, by norm_num⟩, p := 461009, hp := Block38400.hp461009, r := 73852, t := 273002, hrt := by decide, hc1 := Block38400.hc1461009, hpExp := Block38400.hpExp461009, ht := by decide },
  { original := ⟨38455, by norm_num⟩, p := 461009, hp := Block38400.hp461009, r := 327282, t := 18092, hrt := by decide, hc1 := Block38400.hc1461009, hpExp := Block38400.hpExp461009, ht := by decide },
  { original := ⟨38456, by norm_num⟩, p := 461011, hp := Block38400.hp461011, r := 390548, t := 168624, hrt := by decide, hc1 := Block38400.hc1461011, hpExp := Block38400.hpExp461011, ht := by decide },
  { original := ⟨38457, by norm_num⟩, p := 461017, hp := Block38400.hp461017, r := 82668, t := 247038, hrt := by decide, hc1 := Block38400.hc1461017, hpExp := Block38400.hpExp461017, ht := by decide },
  { original := ⟨38458, by norm_num⟩, p := 461051, hp := Block38400.hp461051, r := 87672, t := 88877, hrt := by decide, hc1 := Block38400.hc1461051, hpExp := Block38400.hpExp461051, ht := by decide },
  { original := ⟨38459, by norm_num⟩, p := 461053, hp := Block38400.hp461053, r := 160685, t := 45801, hrt := by decide, hc1 := Block38400.hc1461053, hpExp := Block38400.hpExp461053, ht := by decide },
  { original := ⟨38460, by norm_num⟩, p := 461053, hp := Block38400.hp461053, r := 317573, t := 30216, hrt := by decide, hc1 := Block38400.hc1461053, hpExp := Block38400.hpExp461053, ht := by decide },
  { original := ⟨38461, by norm_num⟩, p := 461053, hp := Block38400.hp461053, r := 448365, t := 385036, hrt := by decide, hc1 := Block38400.hc1461053, hpExp := Block38400.hpExp461053, ht := by decide },
  { original := ⟨38462, by norm_num⟩, p := 461093, hp := Block38400.hp461093, r := 155038, t := 9079, hrt := by decide, hc1 := Block38400.hc1461093, hpExp := Block38400.hpExp461093, ht := by decide },
  { original := ⟨38463, by norm_num⟩, p := 461143, hp := Block38400.hp461143, r := 440495, t := 81286, hrt := by decide, hc1 := Block38400.hc1461143, hpExp := Block38400.hpExp461143, ht := by decide },
  { original := ⟨38464, by norm_num⟩, p := 461147, hp := Block38400.hp461147, r := 372736, t := 395072, hrt := by decide, hc1 := Block38400.hc1461147, hpExp := Block38400.hpExp461147, ht := by decide },
  { original := ⟨38465, by norm_num⟩, p := 461171, hp := Block38400.hp461171, r := 102179, t := 313388, hrt := by decide, hc1 := Block38400.hc1461171, hpExp := Block38400.hpExp461171, ht := by decide },
  { original := ⟨38466, by norm_num⟩, p := 461233, hp := Block38400.hp461233, r := 10326, t := 65919, hrt := by decide, hc1 := Block38400.hc1461233, hpExp := Block38400.hpExp461233, ht := by decide },
  { original := ⟨38467, by norm_num⟩, p := 461233, hp := Block38400.hp461233, r := 49647, t := 150340, hrt := by decide, hc1 := Block38400.hc1461233, hpExp := Block38400.hpExp461233, ht := by decide },
  { original := ⟨38468, by norm_num⟩, p := 461233, hp := Block38400.hp461233, r := 68877, t := 244974, hrt := by decide, hc1 := Block38400.hc1461233, hpExp := Block38400.hpExp461233, ht := by decide },
  { original := ⟨38469, by norm_num⟩, p := 461239, hp := Block38400.hp461239, r := 131422, t := 273450, hrt := by decide, hc1 := Block38400.hc1461239, hpExp := Block38400.hpExp461239, ht := by decide },
  { original := ⟨38470, by norm_num⟩, p := 461269, hp := Block38400.hp461269, r := 181019, t := 376782, hrt := by decide, hc1 := Block38400.hc1461269, hpExp := Block38400.hpExp461269, ht := by decide },
  { original := ⟨38471, by norm_num⟩, p := 461269, hp := Block38400.hp461269, r := 269858, t := 406069, hrt := by decide, hc1 := Block38400.hc1461269, hpExp := Block38400.hpExp461269, ht := by decide },
  { original := ⟨38472, by norm_num⟩, p := 461269, hp := Block38400.hp461269, r := 395852, t := 139687, hrt := by decide, hc1 := Block38400.hc1461269, hpExp := Block38400.hpExp461269, ht := by decide },
  { original := ⟨38473, by norm_num⟩, p := 461273, hp := Block38400.hp461273, r := 127305, t := 172309, hrt := by decide, hc1 := Block38400.hc1461273, hpExp := Block38400.hpExp461273, ht := by decide },
  { original := ⟨38474, by norm_num⟩, p := 461273, hp := Block38400.hp461273, r := 312747, t := 67202, hrt := by decide, hc1 := Block38400.hc1461273, hpExp := Block38400.hpExp461273, ht := by decide },
  { original := ⟨38475, by norm_num⟩, p := 461273, hp := Block38400.hp461273, r := 334218, t := 221762, hrt := by decide, hc1 := Block38400.hc1461273, hpExp := Block38400.hpExp461273, ht := by decide },
  { original := ⟨38476, by norm_num⟩, p := 461297, hp := Block38400.hp461297, r := 97106, t := 403538, hrt := by decide, hc1 := Block38400.hc1461297, hpExp := Block38400.hpExp461297, ht := by decide },
  { original := ⟨38477, by norm_num⟩, p := 461309, hp := Block38400.hp461309, r := 141353, t := 141034, hrt := by decide, hc1 := Block38400.hc1461309, hpExp := Block38400.hpExp461309, ht := by decide },
  { original := ⟨38478, by norm_num⟩, p := 461323, hp := Block38400.hp461323, r := 195674, t := 201715, hrt := by decide, hc1 := Block38400.hc1461323, hpExp := Block38400.hpExp461323, ht := by decide },
  { original := ⟨38479, by norm_num⟩, p := 461327, hp := Block38400.hp461327, r := 379185, t := 85399, hrt := by decide, hc1 := Block38400.hc1461327, hpExp := Block38400.hpExp461327, ht := by decide },
  { original := ⟨38480, by norm_num⟩, p := 461333, hp := Block38400.hp461333, r := 92493, t := 75817, hrt := by decide, hc1 := Block38400.hc1461333, hpExp := Block38400.hpExp461333, ht := by decide },
  { original := ⟨38481, by norm_num⟩, p := 461359, hp := Block38400.hp461359, r := 217054, t := 323339, hrt := by decide, hc1 := Block38400.hc1461359, hpExp := Block38400.hpExp461359, ht := by decide },
  { original := ⟨38482, by norm_num⟩, p := 461393, hp := Block38400.hp461393, r := 303595, t := 438173, hrt := by decide, hc1 := Block38400.hc1461393, hpExp := Block38400.hpExp461393, ht := by decide },
  { original := ⟨38483, by norm_num⟩, p := 461407, hp := Block38400.hp461407, r := 253409, t := 12323, hrt := by decide, hc1 := Block38400.hc1461407, hpExp := Block38400.hpExp461407, ht := by decide },
  { original := ⟨38484, by norm_num⟩, p := 461411, hp := Block38400.hp461411, r := 151317, t := 18702, hrt := by decide, hc1 := Block38400.hc1461411, hpExp := Block38400.hpExp461411, ht := by decide },
  { original := ⟨38485, by norm_num⟩, p := 461413, hp := Block38400.hp461413, r := 158882, t := 27027, hrt := by decide, hc1 := Block38400.hc1461413, hpExp := Block38400.hpExp461413, ht := by decide },
  { original := ⟨38486, by norm_num⟩, p := 461413, hp := Block38400.hp461413, r := 238440, t := 243723, hrt := by decide, hc1 := Block38400.hc1461413, hpExp := Block38400.hpExp461413, ht := by decide },
  { original := ⟨38487, by norm_num⟩, p := 461413, hp := Block38400.hp461413, r := 384705, t := 190663, hrt := by decide, hc1 := Block38400.hc1461413, hpExp := Block38400.hpExp461413, ht := by decide },
  { original := ⟨38488, by norm_num⟩, p := 461437, hp := Block38400.hp461437, r := 301218, t := 40204, hrt := by decide, hc1 := Block38400.hc1461437, hpExp := Block38400.hpExp461437, ht := by decide },
  { original := ⟨38489, by norm_num⟩, p := 461441, hp := Block38400.hp461441, r := 134490, t := 216744, hrt := by decide, hc1 := Block38400.hc1461441, hpExp := Block38400.hpExp461441, ht := by decide },
  { original := ⟨38490, by norm_num⟩, p := 461441, hp := Block38400.hp461441, r := 375079, t := 56769, hrt := by decide, hc1 := Block38400.hc1461441, hpExp := Block38400.hpExp461441, ht := by decide },
  { original := ⟨38491, by norm_num⟩, p := 461441, hp := Block38400.hp461441, r := 377463, t := 187928, hrt := by decide, hc1 := Block38400.hc1461441, hpExp := Block38400.hpExp461441, ht := by decide },
  { original := ⟨38492, by norm_num⟩, p := 461443, hp := Block38400.hp461443, r := 164151, t := 88029, hrt := by decide, hc1 := Block38400.hc1461443, hpExp := Block38400.hpExp461443, ht := by decide },
  { original := ⟨38493, by norm_num⟩, p := 461443, hp := Block38400.hp461443, r := 305315, t := 268221, hrt := by decide, hc1 := Block38400.hc1461443, hpExp := Block38400.hpExp461443, ht := by decide },
  { original := ⟨38494, by norm_num⟩, p := 461443, hp := Block38400.hp461443, r := 386603, t := 105193, hrt := by decide, hc1 := Block38400.hc1461443, hpExp := Block38400.hpExp461443, ht := by decide },
  { original := ⟨38495, by norm_num⟩, p := 461507, hp := Block38400.hp461507, r := 306576, t := 189279, hrt := by decide, hc1 := Block38400.hc1461507, hpExp := Block38400.hpExp461507, ht := by decide },
  { original := ⟨38496, by norm_num⟩, p := 461521, hp := Block38400.hp461521, r := 76837, t := 288166, hrt := by decide, hc1 := Block38400.hc1461521, hpExp := Block38400.hpExp461521, ht := by decide },
  { original := ⟨38497, by norm_num⟩, p := 461521, hp := Block38400.hp461521, r := 262471, t := 415184, hrt := by decide, hc1 := Block38400.hc1461521, hpExp := Block38400.hpExp461521, ht := by decide },
  { original := ⟨38498, by norm_num⟩, p := 461521, hp := Block38400.hp461521, r := 375505, t := 219692, hrt := by decide, hc1 := Block38400.hc1461521, hpExp := Block38400.hpExp461521, ht := by decide },
  { original := ⟨38499, by norm_num⟩, p := 461569, hp := Block38400.hp461569, r := 380744, t := 400626, hrt := by decide, hc1 := Block38400.hc1461569, hpExp := Block38400.hpExp461569, ht := by decide },
  { original := ⟨38500, by norm_num⟩, p := 461603, hp := Block38400.hp461603, r := 6524, t := 50995, hrt := by decide, hc1 := Block38400.hc1461603, hpExp := Block38400.hpExp461603, ht := by decide },
  { original := ⟨38501, by norm_num⟩, p := 461609, hp := Block38400.hp461609, r := 183259, t := 219055, hrt := by decide, hc1 := Block38400.hc1461609, hpExp := Block38400.hpExp461609, ht := by decide },
  { original := ⟨38502, by norm_num⟩, p := 461609, hp := Block38400.hp461609, r := 207331, t := 153138, hrt := by decide, hc1 := Block38400.hc1461609, hpExp := Block38400.hpExp461609, ht := by decide },
  { original := ⟨38503, by norm_num⟩, p := 461609, hp := Block38400.hp461609, r := 258746, t := 89416, hrt := by decide, hc1 := Block38400.hc1461609, hpExp := Block38400.hpExp461609, ht := by decide },
  { original := ⟨38504, by norm_num⟩, p := 461627, hp := Block38400.hp461627, r := 158048, t := 348464, hrt := by decide, hc1 := Block38400.hc1461627, hpExp := Block38400.hpExp461627, ht := by decide },
  { original := ⟨38505, by norm_num⟩, p := 461653, hp := Block38400.hp461653, r := 11129, t := 434322, hrt := by decide, hc1 := Block38400.hc1461653, hpExp := Block38400.hpExp461653, ht := by decide },
  { original := ⟨38506, by norm_num⟩, p := 461653, hp := Block38400.hp461653, r := 204135, t := 324474, hrt := by decide, hc1 := Block38400.hc1461653, hpExp := Block38400.hpExp461653, ht := by decide },
  { original := ⟨38507, by norm_num⟩, p := 461653, hp := Block38400.hp461653, r := 441455, t := 164510, hrt := by decide, hc1 := Block38400.hc1461653, hpExp := Block38400.hpExp461653, ht := by decide },
  { original := ⟨38508, by norm_num⟩, p := 461687, hp := Block38400.hp461687, r := 276315, t := 229604, hrt := by decide, hc1 := Block38400.hc1461687, hpExp := Block38400.hpExp461687, ht := by decide },
  { original := ⟨38509, by norm_num⟩, p := 461687, hp := Block38400.hp461687, r := 338054, t := 393437, hrt := by decide, hc1 := Block38400.hc1461687, hpExp := Block38400.hpExp461687, ht := by decide },
  { original := ⟨38510, by norm_num⟩, p := 461687, hp := Block38400.hp461687, r := 460043, t := 300333, hrt := by decide, hc1 := Block38400.hc1461687, hpExp := Block38400.hpExp461687, ht := by decide },
  { original := ⟨38511, by norm_num⟩, p := 461689, hp := Block38400.hp461689, r := 151314, t := 68491, hrt := by decide, hc1 := Block38400.hc1461689, hpExp := Block38400.hpExp461689, ht := by decide },
  { original := ⟨38512, by norm_num⟩, p := 461707, hp := Block38400.hp461707, r := 368655, t := 297938, hrt := by decide, hc1 := Block38400.hc1461707, hpExp := Block38400.hpExp461707, ht := by decide },
  { original := ⟨38513, by norm_num⟩, p := 461717, hp := Block38400.hp461717, r := 75416, t := 78757, hrt := by decide, hc1 := Block38400.hc1461717, hpExp := Block38400.hpExp461717, ht := by decide },
  { original := ⟨38514, by norm_num⟩, p := 461801, hp := Block38400.hp461801, r := 51609, t := 39315, hrt := by decide, hc1 := Block38400.hc1461801, hpExp := Block38400.hpExp461801, ht := by decide },
  { original := ⟨38515, by norm_num⟩, p := 461803, hp := Block38400.hp461803, r := 123190, t := 226902, hrt := by decide, hc1 := Block38400.hc1461803, hpExp := Block38400.hpExp461803, ht := by decide },
  { original := ⟨38516, by norm_num⟩, p := 461803, hp := Block38400.hp461803, r := 421089, t := 160688, hrt := by decide, hc1 := Block38400.hc1461803, hpExp := Block38400.hpExp461803, ht := by decide },
  { original := ⟨38517, by norm_num⟩, p := 461803, hp := Block38400.hp461803, r := 425693, t := 74213, hrt := by decide, hc1 := Block38400.hc1461803, hpExp := Block38400.hpExp461803, ht := by decide },
  { original := ⟨38518, by norm_num⟩, p := 461819, hp := Block38400.hp461819, r := 251556, t := 454529, hrt := by decide, hc1 := Block38400.hc1461819, hpExp := Block38400.hpExp461819, ht := by decide },
  { original := ⟨38519, by norm_num⟩, p := 461861, hp := Block38400.hp461861, r := 384670, t := 253820, hrt := by decide, hc1 := Block38400.hc1461861, hpExp := Block38400.hpExp461861, ht := by decide },
  { original := ⟨38520, by norm_num⟩, p := 461887, hp := Block38400.hp461887, r := 110606, t := 293437, hrt := by decide, hc1 := Block38400.hc1461887, hpExp := Block38400.hpExp461887, ht := by decide },
  { original := ⟨38521, by norm_num⟩, p := 461891, hp := Block38400.hp461891, r := 138391, t := 229216, hrt := by decide, hc1 := Block38400.hc1461891, hpExp := Block38400.hpExp461891, ht := by decide },
  { original := ⟨38522, by norm_num⟩, p := 461917, hp := Block38400.hp461917, r := 420882, t := 332260, hrt := by decide, hc1 := Block38400.hc1461917, hpExp := Block38400.hpExp461917, ht := by decide },
  { original := ⟨38523, by norm_num⟩, p := 461921, hp := Block38400.hp461921, r := 159479, t := 394776, hrt := by decide, hc1 := Block38400.hc1461921, hpExp := Block38400.hpExp461921, ht := by decide },
  { original := ⟨38524, by norm_num⟩, p := 461957, hp := Block38400.hp461957, r := 108314, t := 320024, hrt := by decide, hc1 := Block38400.hc1461957, hpExp := Block38400.hpExp461957, ht := by decide },
  { original := ⟨38525, by norm_num⟩, p := 461957, hp := Block38400.hp461957, r := 209587, t := 446436, hrt := by decide, hc1 := Block38400.hc1461957, hpExp := Block38400.hpExp461957, ht := by decide },
  { original := ⟨38526, by norm_num⟩, p := 461957, hp := Block38400.hp461957, r := 434951, t := 157454, hrt := by decide, hc1 := Block38400.hc1461957, hpExp := Block38400.hpExp461957, ht := by decide },
  { original := ⟨38527, by norm_num⟩, p := 461977, hp := Block38400.hp461977, r := 221471, t := 209108, hrt := by decide, hc1 := Block38400.hc1461977, hpExp := Block38400.hpExp461977, ht := by decide },
  { original := ⟨38528, by norm_num⟩, p := 461977, hp := Block38400.hp461977, r := 302670, t := 128256, hrt := by decide, hc1 := Block38400.hc1461977, hpExp := Block38400.hpExp461977, ht := by decide },
  { original := ⟨38529, by norm_num⟩, p := 461977, hp := Block38400.hp461977, r := 345520, t := 124613, hrt := by decide, hc1 := Block38400.hc1461977, hpExp := Block38400.hpExp461977, ht := by decide },
  { original := ⟨38530, by norm_num⟩, p := 461983, hp := Block38400.hp461983, r := 351974, t := 170093, hrt := by decide, hc1 := Block38400.hc1461983, hpExp := Block38400.hpExp461983, ht := by decide },
  { original := ⟨38531, by norm_num⟩, p := 462013, hp := Block38400.hp462013, r := 209360, t := 55565, hrt := by decide, hc1 := Block38400.hc1462013, hpExp := Block38400.hpExp462013, ht := by decide },
  { original := ⟨38532, by norm_num⟩, p := 462073, hp := Block38400.hp462073, r := 338053, t := 68894, hrt := by decide, hc1 := Block38400.hc1462073, hpExp := Block38400.hpExp462073, ht := by decide },
  { original := ⟨38533, by norm_num⟩, p := 462079, hp := Block38400.hp462079, r := 83990, t := 281519, hrt := by decide, hc1 := Block38400.hc1462079, hpExp := Block38400.hpExp462079, ht := by decide },
  { original := ⟨38534, by norm_num⟩, p := 462079, hp := Block38400.hp462079, r := 285191, t := 351766, hrt := by decide, hc1 := Block38400.hc1462079, hpExp := Block38400.hpExp462079, ht := by decide },
  { original := ⟨38535, by norm_num⟩, p := 462079, hp := Block38400.hp462079, r := 403920, t := 290873, hrt := by decide, hc1 := Block38400.hc1462079, hpExp := Block38400.hpExp462079, ht := by decide },
  { original := ⟨38536, by norm_num⟩, p := 462103, hp := Block38400.hp462103, r := 37493, t := 337744, hrt := by decide, hc1 := Block38400.hc1462103, hpExp := Block38400.hpExp462103, ht := by decide },
  { original := ⟨38537, by norm_num⟩, p := 462103, hp := Block38400.hp462103, r := 145171, t := 359636, hrt := by decide, hc1 := Block38400.hc1462103, hpExp := Block38400.hpExp462103, ht := by decide },
  { original := ⟨38538, by norm_num⟩, p := 462103, hp := Block38400.hp462103, r := 183102, t := 226826, hrt := by decide, hc1 := Block38400.hc1462103, hpExp := Block38400.hpExp462103, ht := by decide },
  { original := ⟨38539, by norm_num⟩, p := 462109, hp := Block38400.hp462109, r := 153476, t := 371397, hrt := by decide, hc1 := Block38400.hc1462109, hpExp := Block38400.hpExp462109, ht := by decide },
  { original := ⟨38540, by norm_num⟩, p := 462109, hp := Block38400.hp462109, r := 295060, t := 255086, hrt := by decide, hc1 := Block38400.hc1462109, hpExp := Block38400.hpExp462109, ht := by decide },
  { original := ⟨38541, by norm_num⟩, p := 462109, hp := Block38400.hp462109, r := 337464, t := 297735, hrt := by decide, hc1 := Block38400.hc1462109, hpExp := Block38400.hpExp462109, ht := by decide },
  { original := ⟨38542, by norm_num⟩, p := 462113, hp := Block38400.hp462113, r := 38684, t := 224255, hrt := by decide, hc1 := Block38400.hc1462113, hpExp := Block38400.hpExp462113, ht := by decide },
  { original := ⟨38543, by norm_num⟩, p := 462149, hp := Block38400.hp462149, r := 136581, t := 371372, hrt := by decide, hc1 := Block38400.hc1462149, hpExp := Block38400.hpExp462149, ht := by decide },
  { original := ⟨38544, by norm_num⟩, p := 462181, hp := Block38400.hp462181, r := 393584, t := 403791, hrt := by decide, hc1 := Block38400.hc1462181, hpExp := Block38400.hpExp462181, ht := by decide },
  { original := ⟨38545, by norm_num⟩, p := 462199, hp := Block38400.hp462199, r := 394490, t := 394566, hrt := by decide, hc1 := Block38400.hc1462199, hpExp := Block38400.hpExp462199, ht := by decide },
  { original := ⟨38546, by norm_num⟩, p := 462263, hp := Block38400.hp462263, r := 53364, t := 13979, hrt := by decide, hc1 := Block38400.hc1462263, hpExp := Block38400.hpExp462263, ht := by decide },
  { original := ⟨38547, by norm_num⟩, p := 462337, hp := Block38400.hp462337, r := 58336, t := 357912, hrt := by decide, hc1 := Block38400.hc1462337, hpExp := Block38400.hpExp462337, ht := by decide },
  { original := ⟨38548, by norm_num⟩, p := 462373, hp := Block38400.hp462373, r := 7445, t := 309397, hrt := by decide, hc1 := Block38400.hc1462373, hpExp := Block38400.hpExp462373, ht := by decide },
  { original := ⟨38549, by norm_num⟩, p := 462373, hp := Block38400.hp462373, r := 115489, t := 451943, hrt := by decide, hc1 := Block38400.hc1462373, hpExp := Block38400.hpExp462373, ht := by decide },
  { original := ⟨38550, by norm_num⟩, p := 462373, hp := Block38400.hp462373, r := 174948, t := 163406, hrt := by decide, hc1 := Block38400.hc1462373, hpExp := Block38400.hpExp462373, ht := by decide },
  { original := ⟨38551, by norm_num⟩, p := 462409, hp := Block38400.hp462409, r := 11353, t := 370652, hrt := by decide, hc1 := Block38400.hc1462409, hpExp := Block38400.hpExp462409, ht := by decide },
  { original := ⟨38552, by norm_num⟩, p := 462409, hp := Block38400.hp462409, r := 161280, t := 363632, hrt := by decide, hc1 := Block38400.hc1462409, hpExp := Block38400.hpExp462409, ht := by decide },
  { original := ⟨38553, by norm_num⟩, p := 462409, hp := Block38400.hp462409, r := 213292, t := 190534, hrt := by decide, hc1 := Block38400.hc1462409, hpExp := Block38400.hpExp462409, ht := by decide },
  { original := ⟨38554, by norm_num⟩, p := 462419, hp := Block38400.hp462419, r := 216129, t := 346997, hrt := by decide, hc1 := Block38400.hc1462419, hpExp := Block38400.hpExp462419, ht := by decide },
  { original := ⟨38555, by norm_num⟩, p := 462437, hp := Block38400.hp462437, r := 259269, t := 11097, hrt := by decide, hc1 := Block38400.hc1462437, hpExp := Block38400.hpExp462437, ht := by decide },
  { original := ⟨38556, by norm_num⟩, p := 462443, hp := Block38400.hp462443, r := 401096, t := 168426, hrt := by decide, hc1 := Block38400.hc1462443, hpExp := Block38400.hpExp462443, ht := by decide },
  { original := ⟨38557, by norm_num⟩, p := 462467, hp := Block38400.hp462467, r := 140267, t := 142404, hrt := by decide, hc1 := Block38400.hc1462467, hpExp := Block38400.hpExp462467, ht := by decide },
  { original := ⟨38558, by norm_num⟩, p := 462467, hp := Block38400.hp462467, r := 208802, t := 230904, hrt := by decide, hc1 := Block38400.hc1462467, hpExp := Block38400.hpExp462467, ht := by decide },
  { original := ⟨38559, by norm_num⟩, p := 462467, hp := Block38400.hp462467, r := 405908, t := 89159, hrt := by decide, hc1 := Block38400.hc1462467, hpExp := Block38400.hpExp462467, ht := by decide },
  { original := ⟨38560, by norm_num⟩, p := 462481, hp := Block38400.hp462481, r := 164154, t := 148338, hrt := by decide, hc1 := Block38400.hc1462481, hpExp := Block38400.hpExp462481, ht := by decide },
  { original := ⟨38561, by norm_num⟩, p := 462491, hp := Block38400.hp462491, r := 115455, t := 274186, hrt := by decide, hc1 := Block38400.hc1462491, hpExp := Block38400.hpExp462491, ht := by decide },
  { original := ⟨38562, by norm_num⟩, p := 462491, hp := Block38400.hp462491, r := 228908, t := 140839, hrt := by decide, hc1 := Block38400.hc1462491, hpExp := Block38400.hpExp462491, ht := by decide },
  { original := ⟨38563, by norm_num⟩, p := 462491, hp := Block38400.hp462491, r := 330822, t := 47466, hrt := by decide, hc1 := Block38400.hc1462491, hpExp := Block38400.hpExp462491, ht := by decide },
  { original := ⟨38564, by norm_num⟩, p := 462529, hp := Block38400.hp462529, r := 368712, t := 60636, hrt := by decide, hc1 := Block38400.hc1462529, hpExp := Block38400.hpExp462529, ht := by decide },
  { original := ⟨38565, by norm_num⟩, p := 462557, hp := Block38400.hp462557, r := 101889, t := 329371, hrt := by decide, hc1 := Block38400.hc1462557, hpExp := Block38400.hpExp462557, ht := by decide },
  { original := ⟨38566, by norm_num⟩, p := 462569, hp := Block38400.hp462569, r := 226290, t := 33675, hrt := by decide, hc1 := Block38400.hc1462569, hpExp := Block38400.hpExp462569, ht := by decide },
  { original := ⟨38567, by norm_num⟩, p := 462589, hp := Block38400.hp462589, r := 248295, t := 379773, hrt := by decide, hc1 := Block38400.hc1462589, hpExp := Block38400.hpExp462589, ht := by decide },
  { original := ⟨38568, by norm_num⟩, p := 462607, hp := Block38400.hp462607, r := 283043, t := 428768, hrt := by decide, hc1 := Block38400.hc1462607, hpExp := Block38400.hpExp462607, ht := by decide },
  { original := ⟨38569, by norm_num⟩, p := 462629, hp := Block38400.hp462629, r := 302072, t := 91, hrt := by decide, hc1 := Block38400.hc1462629, hpExp := Block38400.hpExp462629, ht := by decide },
  { original := ⟨38570, by norm_num⟩, p := 462643, hp := Block38400.hp462643, r := 95155, t := 389825, hrt := by decide, hc1 := Block38400.hc1462643, hpExp := Block38400.hpExp462643, ht := by decide },
  { original := ⟨38571, by norm_num⟩, p := 462643, hp := Block38400.hp462643, r := 112485, t := 158768, hrt := by decide, hc1 := Block38400.hc1462643, hpExp := Block38400.hpExp462643, ht := by decide },
  { original := ⟨38572, by norm_num⟩, p := 462643, hp := Block38400.hp462643, r := 290344, t := 376693, hrt := by decide, hc1 := Block38400.hc1462643, hpExp := Block38400.hpExp462643, ht := by decide },
  { original := ⟨38573, by norm_num⟩, p := 462659, hp := Block38400.hp462659, r := 43969, t := 371734, hrt := by decide, hc1 := Block38400.hc1462659, hpExp := Block38400.hpExp462659, ht := by decide },
  { original := ⟨38574, by norm_num⟩, p := 462667, hp := Block38400.hp462667, r := 9137, t := 233148, hrt := by decide, hc1 := Block38400.hc1462667, hpExp := Block38400.hpExp462667, ht := by decide },
  { original := ⟨38575, by norm_num⟩, p := 462673, hp := Block38400.hp462673, r := 107529, t := 179691, hrt := by decide, hc1 := Block38400.hc1462673, hpExp := Block38400.hpExp462673, ht := by decide },
  { original := ⟨38576, by norm_num⟩, p := 462713, hp := Block38400.hp462713, r := 292740, t := 91420, hrt := by decide, hc1 := Block38400.hc1462713, hpExp := Block38400.hpExp462713, ht := by decide },
  { original := ⟨38577, by norm_num⟩, p := 462719, hp := Block38400.hp462719, r := 437920, t := 219567, hrt := by decide, hc1 := Block38400.hc1462719, hpExp := Block38400.hpExp462719, ht := by decide },
  { original := ⟨38578, by norm_num⟩, p := 462733, hp := Block38400.hp462733, r := 334328, t := 239368, hrt := by decide, hc1 := Block38400.hc1462733, hpExp := Block38400.hpExp462733, ht := by decide },
  { original := ⟨38579, by norm_num⟩, p := 462733, hp := Block38400.hp462733, r := 367554, t := 436654, hrt := by decide, hc1 := Block38400.hc1462733, hpExp := Block38400.hpExp462733, ht := by decide },
  { original := ⟨38580, by norm_num⟩, p := 462733, hp := Block38400.hp462733, r := 436656, t := 249444, hrt := by decide, hc1 := Block38400.hc1462733, hpExp := Block38400.hpExp462733, ht := by decide },
  { original := ⟨38581, by norm_num⟩, p := 462739, hp := Block38400.hp462739, r := 141541, t := 15817, hrt := by decide, hc1 := Block38400.hc1462739, hpExp := Block38400.hpExp462739, ht := by decide },
  { original := ⟨38582, by norm_num⟩, p := 462773, hp := Block38400.hp462773, r := 74901, t := 219918, hrt := by decide, hc1 := Block38400.hc1462773, hpExp := Block38400.hpExp462773, ht := by decide },
  { original := ⟨38583, by norm_num⟩, p := 462773, hp := Block38400.hp462773, r := 392149, t := 172884, hrt := by decide, hc1 := Block38400.hc1462773, hpExp := Block38400.hpExp462773, ht := by decide },
  { original := ⟨38584, by norm_num⟩, p := 462773, hp := Block38400.hp462773, r := 457566, t := 69971, hrt := by decide, hc1 := Block38400.hc1462773, hpExp := Block38400.hpExp462773, ht := by decide },
  { original := ⟨38585, by norm_num⟩, p := 462827, hp := Block38400.hp462827, r := 233233, t := 361694, hrt := by decide, hc1 := Block38400.hc1462827, hpExp := Block38400.hpExp462827, ht := by decide },
  { original := ⟨38586, by norm_num⟩, p := 462841, hp := Block38400.hp462841, r := 388747, t := 195107, hrt := by decide, hc1 := Block38400.hc1462841, hpExp := Block38400.hpExp462841, ht := by decide },
  { original := ⟨38587, by norm_num⟩, p := 462851, hp := Block38400.hp462851, r := 217477, t := 72120, hrt := by decide, hc1 := Block38400.hc1462851, hpExp := Block38400.hpExp462851, ht := by decide },
  { original := ⟨38588, by norm_num⟩, p := 462863, hp := Block38400.hp462863, r := 122956, t := 58127, hrt := by decide, hc1 := Block38400.hc1462863, hpExp := Block38400.hpExp462863, ht := by decide },
  { original := ⟨38589, by norm_num⟩, p := 462881, hp := Block38400.hp462881, r := 111298, t := 156120, hrt := by decide, hc1 := Block38400.hc1462881, hpExp := Block38400.hpExp462881, ht := by decide },
  { original := ⟨38590, by norm_num⟩, p := 462887, hp := Block38400.hp462887, r := 96466, t := 107242, hrt := by decide, hc1 := Block38400.hc1462887, hpExp := Block38400.hpExp462887, ht := by decide },
  { original := ⟨38591, by norm_num⟩, p := 462911, hp := Block38400.hp462911, r := 389729, t := 425914, hrt := by decide, hc1 := Block38400.hc1462911, hpExp := Block38400.hpExp462911, ht := by decide },
  { original := ⟨38592, by norm_num⟩, p := 462953, hp := Block38400.hp462953, r := 294428, t := 450299, hrt := by decide, hc1 := Block38400.hc1462953, hpExp := Block38400.hpExp462953, ht := by decide },
  { original := ⟨38593, by norm_num⟩, p := 462983, hp := Block38400.hp462983, r := 462898, t := 53992, hrt := by decide, hc1 := Block38400.hc1462983, hpExp := Block38400.hpExp462983, ht := by decide },
  { original := ⟨38594, by norm_num⟩, p := 463031, hp := Block38400.hp463031, r := 264417, t := 401156, hrt := by decide, hc1 := Block38400.hc1463031, hpExp := Block38400.hpExp463031, ht := by decide },
  { original := ⟨38595, by norm_num⟩, p := 463093, hp := Block38400.hp463093, r := 119142, t := 91762, hrt := by decide, hc1 := Block38400.hc1463093, hpExp := Block38400.hpExp463093, ht := by decide },
  { original := ⟨38596, by norm_num⟩, p := 463093, hp := Block38400.hp463093, r := 347579, t := 127275, hrt := by decide, hc1 := Block38400.hc1463093, hpExp := Block38400.hpExp463093, ht := by decide },
  { original := ⟨38597, by norm_num⟩, p := 463093, hp := Block38400.hp463093, r := 396471, t := 244056, hrt := by decide, hc1 := Block38400.hc1463093, hpExp := Block38400.hpExp463093, ht := by decide },
  { original := ⟨38598, by norm_num⟩, p := 463103, hp := Block38400.hp463103, r := 74047, t := 430136, hrt := by decide, hc1 := Block38400.hc1463103, hpExp := Block38400.hpExp463103, ht := by decide },
  { original := ⟨38599, by norm_num⟩, p := 463103, hp := Block38400.hp463103, r := 109658, t := 458825, hrt := by decide, hc1 := Block38400.hc1463103, hpExp := Block38400.hpExp463103, ht := by decide },
  { original := ⟨38600, by norm_num⟩, p := 463103, hp := Block38400.hp463103, r := 269675, t := 37245, hrt := by decide, hc1 := Block38400.hc1463103, hpExp := Block38400.hpExp463103, ht := by decide },
  { original := ⟨38601, by norm_num⟩, p := 463181, hp := Block38400.hp463181, r := 167080, t := 223038, hrt := by decide, hc1 := Block38400.hc1463181, hpExp := Block38400.hpExp463181, ht := by decide },
  { original := ⟨38602, by norm_num⟩, p := 463189, hp := Block38400.hp463189, r := 379630, t := 353509, hrt := by decide, hc1 := Block38400.hc1463189, hpExp := Block38400.hpExp463189, ht := by decide },
  { original := ⟨38603, by norm_num⟩, p := 463207, hp := Block38400.hp463207, r := 234351, t := 16912, hrt := by decide, hc1 := Block38400.hc1463207, hpExp := Block38400.hpExp463207, ht := by decide },
  { original := ⟨38604, by norm_num⟩, p := 463231, hp := Block38400.hp463231, r := 251186, t := 406611, hrt := by decide, hc1 := Block38400.hc1463231, hpExp := Block38400.hpExp463231, ht := by decide },
  { original := ⟨38605, by norm_num⟩, p := 463247, hp := Block38400.hp463247, r := 307401, t := 380903, hrt := by decide, hc1 := Block38400.hc1463247, hpExp := Block38400.hpExp463247, ht := by decide },
  { original := ⟨38606, by norm_num⟩, p := 463249, hp := Block38400.hp463249, r := 117482, t := 448385, hrt := by decide, hc1 := Block38400.hc1463249, hpExp := Block38400.hpExp463249, ht := by decide },
  { original := ⟨38607, by norm_num⟩, p := 463261, hp := Block38400.hp463261, r := 174143, t := 69062, hrt := by decide, hc1 := Block38400.hc1463261, hpExp := Block38400.hpExp463261, ht := by decide },
  { original := ⟨38608, by norm_num⟩, p := 463283, hp := Block38400.hp463283, r := 422679, t := 260180, hrt := by decide, hc1 := Block38400.hc1463283, hpExp := Block38400.hpExp463283, ht := by decide },
  { original := ⟨38609, by norm_num⟩, p := 463291, hp := Block38400.hp463291, r := 66197, t := 446037, hrt := by decide, hc1 := Block38400.hc1463291, hpExp := Block38400.hpExp463291, ht := by decide },
  { original := ⟨38610, by norm_num⟩, p := 463297, hp := Block38400.hp463297, r := 234860, t := 143343, hrt := by decide, hc1 := Block38400.hc1463297, hpExp := Block38400.hpExp463297, ht := by decide },
  { original := ⟨38611, by norm_num⟩, p := 463303, hp := Block38400.hp463303, r := 342856, t := 199547, hrt := by decide, hc1 := Block38400.hc1463303, hpExp := Block38400.hpExp463303, ht := by decide },
  { original := ⟨38612, by norm_num⟩, p := 463313, hp := Block38400.hp463313, r := 87564, t := 199987, hrt := by decide, hc1 := Block38400.hc1463313, hpExp := Block38400.hpExp463313, ht := by decide },
  { original := ⟨38613, by norm_num⟩, p := 463313, hp := Block38400.hp463313, r := 455578, t := 348316, hrt := by decide, hc1 := Block38400.hc1463313, hpExp := Block38400.hpExp463313, ht := by decide },
  { original := ⟨38614, by norm_num⟩, p := 463313, hp := Block38400.hp463313, r := 455918, t := 378323, hrt := by decide, hc1 := Block38400.hc1463313, hpExp := Block38400.hpExp463313, ht := by decide },
  { original := ⟨38615, by norm_num⟩, p := 463319, hp := Block38400.hp463319, r := 49075, t := 120610, hrt := by decide, hc1 := Block38400.hc1463319, hpExp := Block38400.hpExp463319, ht := by decide },
  { original := ⟨38616, by norm_num⟩, p := 463343, hp := Block38400.hp463343, r := 207939, t := 306810, hrt := by decide, hc1 := Block38400.hc1463343, hpExp := Block38400.hpExp463343, ht := by decide },
  { original := ⟨38617, by norm_num⟩, p := 463343, hp := Block38400.hp463343, r := 284457, t := 288622, hrt := by decide, hc1 := Block38400.hc1463343, hpExp := Block38400.hpExp463343, ht := by decide },
  { original := ⟨38618, by norm_num⟩, p := 463343, hp := Block38400.hp463343, r := 426293, t := 331254, hrt := by decide, hc1 := Block38400.hc1463343, hpExp := Block38400.hpExp463343, ht := by decide },
  { original := ⟨38619, by norm_num⟩, p := 463387, hp := Block38400.hp463387, r := 194981, t := 120880, hrt := by decide, hc1 := Block38400.hc1463387, hpExp := Block38400.hpExp463387, ht := by decide },
  { original := ⟨38620, by norm_num⟩, p := 463433, hp := Block38400.hp463433, r := 108014, t := 371706, hrt := by decide, hc1 := Block38400.hc1463433, hpExp := Block38400.hpExp463433, ht := by decide },
  { original := ⟨38621, by norm_num⟩, p := 463433, hp := Block38400.hp463433, r := 151642, t := 451701, hrt := by decide, hc1 := Block38400.hc1463433, hpExp := Block38400.hpExp463433, ht := by decide },
  { original := ⟨38622, by norm_num⟩, p := 463433, hp := Block38400.hp463433, r := 301069, t := 103459, hrt := by decide, hc1 := Block38400.hc1463433, hpExp := Block38400.hpExp463433, ht := by decide },
  { original := ⟨38623, by norm_num⟩, p := 463447, hp := Block38400.hp463447, r := 87069, t := 38175, hrt := by decide, hc1 := Block38400.hc1463447, hpExp := Block38400.hpExp463447, ht := by decide },
  { original := ⟨38624, by norm_num⟩, p := 463451, hp := Block38400.hp463451, r := 353041, t := 430098, hrt := by decide, hc1 := Block38400.hc1463451, hpExp := Block38400.hpExp463451, ht := by decide },
  { original := ⟨38625, by norm_num⟩, p := 463453, hp := Block38400.hp463453, r := 232728, t := 258490, hrt := by decide, hc1 := Block38400.hc1463453, hpExp := Block38400.hpExp463453, ht := by decide },
  { original := ⟨38626, by norm_num⟩, p := 463457, hp := Block38400.hp463457, r := 39544, t := 448239, hrt := by decide, hc1 := Block38400.hc1463457, hpExp := Block38400.hpExp463457, ht := by decide },
  { original := ⟨38627, by norm_num⟩, p := 463459, hp := Block38400.hp463459, r := 98768, t := 29182, hrt := by decide, hc1 := Block38400.hc1463459, hpExp := Block38400.hpExp463459, ht := by decide },
  { original := ⟨38628, by norm_num⟩, p := 463459, hp := Block38400.hp463459, r := 201841, t := 120110, hrt := by decide, hc1 := Block38400.hc1463459, hpExp := Block38400.hpExp463459, ht := by decide },
  { original := ⟨38629, by norm_num⟩, p := 463459, hp := Block38400.hp463459, r := 204059, t := 314167, hrt := by decide, hc1 := Block38400.hc1463459, hpExp := Block38400.hpExp463459, ht := by decide },
  { original := ⟨38630, by norm_num⟩, p := 463501, hp := Block38400.hp463501, r := 66227, t := 117703, hrt := by decide, hc1 := Block38400.hc1463501, hpExp := Block38400.hpExp463501, ht := by decide },
  { original := ⟨38631, by norm_num⟩, p := 463511, hp := Block38400.hp463511, r := 23750, t := 29266, hrt := by decide, hc1 := Block38400.hc1463511, hpExp := Block38400.hpExp463511, ht := by decide },
  { original := ⟨38632, by norm_num⟩, p := 463513, hp := Block38400.hp463513, r := 61348, t := 415234, hrt := by decide, hc1 := Block38400.hc1463513, hpExp := Block38400.hpExp463513, ht := by decide },
  { original := ⟨38633, by norm_num⟩, p := 463523, hp := Block38400.hp463523, r := 412959, t := 416463, hrt := by decide, hc1 := Block38400.hc1463523, hpExp := Block38400.hpExp463523, ht := by decide },
  { original := ⟨38634, by norm_num⟩, p := 463537, hp := Block38400.hp463537, r := 177973, t := 306801, hrt := by decide, hc1 := Block38400.hc1463537, hpExp := Block38400.hpExp463537, ht := by decide },
  { original := ⟨38635, by norm_num⟩, p := 463549, hp := Block38400.hp463549, r := 97814, t := 430658, hrt := by decide, hc1 := Block38400.hc1463549, hpExp := Block38400.hpExp463549, ht := by decide },
  { original := ⟨38636, by norm_num⟩, p := 463549, hp := Block38400.hp463549, r := 261637, t := 93108, hrt := by decide, hc1 := Block38400.hc1463549, hpExp := Block38400.hpExp463549, ht := by decide },
  { original := ⟨38637, by norm_num⟩, p := 463549, hp := Block38400.hp463549, r := 363344, t := 403332, hrt := by decide, hc1 := Block38400.hc1463549, hpExp := Block38400.hpExp463549, ht := by decide },
  { original := ⟨38638, by norm_num⟩, p := 463613, hp := Block38400.hp463613, r := 279725, t := 150261, hrt := by decide, hc1 := Block38400.hc1463613, hpExp := Block38400.hpExp463613, ht := by decide },
  { original := ⟨38639, by norm_num⟩, p := 463613, hp := Block38400.hp463613, r := 394170, t := 160830, hrt := by decide, hc1 := Block38400.hc1463613, hpExp := Block38400.hpExp463613, ht := by decide },
  { original := ⟨38640, by norm_num⟩, p := 463613, hp := Block38400.hp463613, r := 434181, t := 152522, hrt := by decide, hc1 := Block38400.hc1463613, hpExp := Block38400.hpExp463613, ht := by decide },
  { original := ⟨38641, by norm_num⟩, p := 463627, hp := Block38400.hp463627, r := 119325, t := 394766, hrt := by decide, hc1 := Block38400.hc1463627, hpExp := Block38400.hpExp463627, ht := by decide },
  { original := ⟨38642, by norm_num⟩, p := 463633, hp := Block38400.hp463633, r := 282542, t := 139654, hrt := by decide, hc1 := Block38400.hc1463633, hpExp := Block38400.hpExp463633, ht := by decide },
  { original := ⟨38643, by norm_num⟩, p := 463633, hp := Block38400.hp463633, r := 408774, t := 22456, hrt := by decide, hc1 := Block38400.hc1463633, hpExp := Block38400.hpExp463633, ht := by decide },
  { original := ⟨38644, by norm_num⟩, p := 463633, hp := Block38400.hp463633, r := 422522, t := 301523, hrt := by decide, hc1 := Block38400.hc1463633, hpExp := Block38400.hpExp463633, ht := by decide },
  { original := ⟨38645, by norm_num⟩, p := 463649, hp := Block38400.hp463649, r := 428676, t := 432021, hrt := by decide, hc1 := Block38400.hc1463649, hpExp := Block38400.hpExp463649, ht := by decide },
  { original := ⟨38646, by norm_num⟩, p := 463663, hp := Block38400.hp463663, r := 8100, t := 151296, hrt := by decide, hc1 := Block38400.hc1463663, hpExp := Block38400.hpExp463663, ht := by decide },
  { original := ⟨38647, by norm_num⟩, p := 463679, hp := Block38400.hp463679, r := 371143, t := 196028, hrt := by decide, hc1 := Block38400.hc1463679, hpExp := Block38400.hpExp463679, ht := by decide },
  { original := ⟨38648, by norm_num⟩, p := 463717, hp := Block38400.hp463717, r := 70985, t := 344415, hrt := by decide, hc1 := Block38400.hc1463717, hpExp := Block38400.hpExp463717, ht := by decide },
  { original := ⟨38649, by norm_num⟩, p := 463747, hp := Block38400.hp463747, r := 45612, t := 139274, hrt := by decide, hc1 := Block38400.hc1463747, hpExp := Block38400.hpExp463747, ht := by decide },
  { original := ⟨38650, by norm_num⟩, p := 463753, hp := Block38400.hp463753, r := 108919, t := 206310, hrt := by decide, hc1 := Block38400.hc1463753, hpExp := Block38400.hpExp463753, ht := by decide },
  { original := ⟨38651, by norm_num⟩, p := 463753, hp := Block38400.hp463753, r := 362727, t := 241431, hrt := by decide, hc1 := Block38400.hc1463753, hpExp := Block38400.hpExp463753, ht := by decide },
  { original := ⟨38652, by norm_num⟩, p := 463753, hp := Block38400.hp463753, r := 458078, t := 16012, hrt := by decide, hc1 := Block38400.hc1463753, hpExp := Block38400.hpExp463753, ht := by decide },
  { original := ⟨38653, by norm_num⟩, p := 463763, hp := Block38400.hp463763, r := 116845, t := 60405, hrt := by decide, hc1 := Block38400.hc1463763, hpExp := Block38400.hpExp463763, ht := by decide },
  { original := ⟨38654, by norm_num⟩, p := 463781, hp := Block38400.hp463781, r := 93480, t := 189665, hrt := by decide, hc1 := Block38400.hc1463781, hpExp := Block38400.hpExp463781, ht := by decide },
  { original := ⟨38655, by norm_num⟩, p := 463807, hp := Block38400.hp463807, r := 310287, t := 220522, hrt := by decide, hc1 := Block38400.hc1463807, hpExp := Block38400.hpExp463807, ht := by decide },
  { original := ⟨38656, by norm_num⟩, p := 463823, hp := Block38400.hp463823, r := 108096, t := 355322, hrt := by decide, hc1 := Block38400.hc1463823, hpExp := Block38400.hpExp463823, ht := by decide },
  { original := ⟨38657, by norm_num⟩, p := 463829, hp := Block38400.hp463829, r := 355331, t := 303944, hrt := by decide, hc1 := Block38400.hc1463829, hpExp := Block38400.hpExp463829, ht := by decide },
  { original := ⟨38658, by norm_num⟩, p := 463849, hp := Block38400.hp463849, r := 31332, t := 324299, hrt := by decide, hc1 := Block38400.hc1463849, hpExp := Block38400.hpExp463849, ht := by decide },
  { original := ⟨38659, by norm_num⟩, p := 463849, hp := Block38400.hp463849, r := 424361, t := 383196, hrt := by decide, hc1 := Block38400.hc1463849, hpExp := Block38400.hpExp463849, ht := by decide },
  { original := ⟨38660, by norm_num⟩, p := 463849, hp := Block38400.hp463849, r := 453600, t := 220203, hrt := by decide, hc1 := Block38400.hc1463849, hpExp := Block38400.hpExp463849, ht := by decide },
  { original := ⟨38661, by norm_num⟩, p := 463861, hp := Block38400.hp463861, r := 86120, t := 199388, hrt := by decide, hc1 := Block38400.hc1463861, hpExp := Block38400.hpExp463861, ht := by decide },
  { original := ⟨38662, by norm_num⟩, p := 463867, hp := Block38400.hp463867, r := 235099, t := 336093, hrt := by decide, hc1 := Block38400.hc1463867, hpExp := Block38400.hpExp463867, ht := by decide },
  { original := ⟨38663, by norm_num⟩, p := 463873, hp := Block38400.hp463873, r := 257545, t := 430159, hrt := by decide, hc1 := Block38400.hc1463873, hpExp := Block38400.hpExp463873, ht := by decide },
  { original := ⟨38664, by norm_num⟩, p := 463891, hp := Block38400.hp463891, r := 358615, t := 208765, hrt := by decide, hc1 := Block38400.hc1463891, hpExp := Block38400.hpExp463891, ht := by decide },
  { original := ⟨38665, by norm_num⟩, p := 463907, hp := Block38400.hp463907, r := 44009, t := 268176, hrt := by decide, hc1 := Block38400.hc1463907, hpExp := Block38400.hpExp463907, ht := by decide },
  { original := ⟨38666, by norm_num⟩, p := 463919, hp := Block38400.hp463919, r := 160637, t := 163424, hrt := by decide, hc1 := Block38400.hc1463919, hpExp := Block38400.hpExp463919, ht := by decide },
  { original := ⟨38667, by norm_num⟩, p := 463921, hp := Block38400.hp463921, r := 36523, t := 116511, hrt := by decide, hc1 := Block38400.hc1463921, hpExp := Block38400.hpExp463921, ht := by decide },
  { original := ⟨38668, by norm_num⟩, p := 463949, hp := Block38400.hp463949, r := 430846, t := 185726, hrt := by decide, hc1 := Block38400.hc1463949, hpExp := Block38400.hpExp463949, ht := by decide },
  { original := ⟨38669, by norm_num⟩, p := 463963, hp := Block38400.hp463963, r := 311044, t := 172730, hrt := by decide, hc1 := Block38400.hc1463963, hpExp := Block38400.hpExp463963, ht := by decide },
  { original := ⟨38670, by norm_num⟩, p := 463963, hp := Block38400.hp463963, r := 356170, t := 257661, hrt := by decide, hc1 := Block38400.hc1463963, hpExp := Block38400.hpExp463963, ht := by decide },
  { original := ⟨38671, by norm_num⟩, p := 463963, hp := Block38400.hp463963, r := 462999, t := 33572, hrt := by decide, hc1 := Block38400.hc1463963, hpExp := Block38400.hpExp463963, ht := by decide },
  { original := ⟨38672, by norm_num⟩, p := 463993, hp := Block38400.hp463993, r := 17402, t := 320077, hrt := by decide, hc1 := Block38400.hc1463993, hpExp := Block38400.hpExp463993, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime38400 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert38400 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert38400_original : CertSeq 38400 cert38400 := by intro i; fin_cases i <;> rfl

theorem cert38400_rawRoot (i : Fin 256) : rawEval (cert38400 i).p (cert38400 i).r = 0 := by
  exact cert_rawRoot (cert38400 i)

@[simp] theorem prime38400_absNorm (i : Fin 256) :
    (prime38400 i).asIdeal.absNorm = (cert38400 i).p := by
  simp [prime38400]

@[simp] theorem prime38400_inertiaDeg (i : Fin 256) :
    (prime38400 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime38400]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert38400_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert38400_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime38400_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime38400_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
