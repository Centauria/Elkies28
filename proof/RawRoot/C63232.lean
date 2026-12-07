import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block63232
theorem hp792983 : Nat.Prime 792983 := by norm_num
theorem hc1792983 : (K28Cubic.c1 : ZMod 792983) ≠ 0 := by decide
theorem hpExp792983 : ¬ 792983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 792983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp792989 : Nat.Prime 792989 := by norm_num
theorem hc1792989 : (K28Cubic.c1 : ZMod 792989) ≠ 0 := by decide
theorem hpExp792989 : ¬ 792989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 792989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp792991 : Nat.Prime 792991 := by norm_num
theorem hc1792991 : (K28Cubic.c1 : ZMod 792991) ≠ 0 := by decide
theorem hpExp792991 : ¬ 792991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 792991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp793043 : Nat.Prime 793043 := by norm_num
theorem hc1793043 : (K28Cubic.c1 : ZMod 793043) ≠ 0 := by decide
theorem hpExp793043 : ¬ 793043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 793043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp793099 : Nat.Prime 793099 := by norm_num
theorem hc1793099 : (K28Cubic.c1 : ZMod 793099) ≠ 0 := by decide
theorem hpExp793099 : ¬ 793099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 793099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp793103 : Nat.Prime 793103 := by norm_num
theorem hc1793103 : (K28Cubic.c1 : ZMod 793103) ≠ 0 := by decide
theorem hpExp793103 : ¬ 793103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 793103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp793123 : Nat.Prime 793123 := by norm_num
theorem hc1793123 : (K28Cubic.c1 : ZMod 793123) ≠ 0 := by decide
theorem hpExp793123 : ¬ 793123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 793123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp793129 : Nat.Prime 793129 := by norm_num
theorem hc1793129 : (K28Cubic.c1 : ZMod 793129) ≠ 0 := by decide
theorem hpExp793129 : ¬ 793129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 793129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp793139 : Nat.Prime 793139 := by norm_num
theorem hc1793139 : (K28Cubic.c1 : ZMod 793139) ≠ 0 := by decide
theorem hpExp793139 : ¬ 793139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 793139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp793297 : Nat.Prime 793297 := by norm_num
theorem hc1793297 : (K28Cubic.c1 : ZMod 793297) ≠ 0 := by decide
theorem hpExp793297 : ¬ 793297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 793297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp793301 : Nat.Prime 793301 := by norm_num
theorem hc1793301 : (K28Cubic.c1 : ZMod 793301) ≠ 0 := by decide
theorem hpExp793301 : ¬ 793301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 793301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp793327 : Nat.Prime 793327 := by norm_num
theorem hc1793327 : (K28Cubic.c1 : ZMod 793327) ≠ 0 := by decide
theorem hpExp793327 : ¬ 793327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 793327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp793333 : Nat.Prime 793333 := by norm_num
theorem hc1793333 : (K28Cubic.c1 : ZMod 793333) ≠ 0 := by decide
theorem hpExp793333 : ¬ 793333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 793333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp793337 : Nat.Prime 793337 := by norm_num
theorem hc1793337 : (K28Cubic.c1 : ZMod 793337) ≠ 0 := by decide
theorem hpExp793337 : ¬ 793337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 793337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp793343 : Nat.Prime 793343 := by norm_num
theorem hc1793343 : (K28Cubic.c1 : ZMod 793343) ≠ 0 := by decide
theorem hpExp793343 : ¬ 793343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 793343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp793379 : Nat.Prime 793379 := by norm_num
theorem hc1793379 : (K28Cubic.c1 : ZMod 793379) ≠ 0 := by decide
theorem hpExp793379 : ¬ 793379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 793379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp793399 : Nat.Prime 793399 := by norm_num
theorem hc1793399 : (K28Cubic.c1 : ZMod 793399) ≠ 0 := by decide
theorem hpExp793399 : ¬ 793399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 793399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp793439 : Nat.Prime 793439 := by norm_num
theorem hc1793439 : (K28Cubic.c1 : ZMod 793439) ≠ 0 := by decide
theorem hpExp793439 : ¬ 793439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 793439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp793453 : Nat.Prime 793453 := by norm_num
theorem hc1793453 : (K28Cubic.c1 : ZMod 793453) ≠ 0 := by decide
theorem hpExp793453 : ¬ 793453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 793453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp793487 : Nat.Prime 793487 := by norm_num
theorem hc1793487 : (K28Cubic.c1 : ZMod 793487) ≠ 0 := by decide
theorem hpExp793487 : ¬ 793487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 793487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp793489 : Nat.Prime 793489 := by norm_num
theorem hc1793489 : (K28Cubic.c1 : ZMod 793489) ≠ 0 := by decide
theorem hpExp793489 : ¬ 793489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 793489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp793493 : Nat.Prime 793493 := by norm_num
theorem hc1793493 : (K28Cubic.c1 : ZMod 793493) ≠ 0 := by decide
theorem hpExp793493 : ¬ 793493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 793493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp793511 : Nat.Prime 793511 := by norm_num
theorem hc1793511 : (K28Cubic.c1 : ZMod 793511) ≠ 0 := by decide
theorem hpExp793511 : ¬ 793511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 793511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp793519 : Nat.Prime 793519 := by norm_num
theorem hc1793519 : (K28Cubic.c1 : ZMod 793519) ≠ 0 := by decide
theorem hpExp793519 : ¬ 793519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 793519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp793537 : Nat.Prime 793537 := by norm_num
theorem hc1793537 : (K28Cubic.c1 : ZMod 793537) ≠ 0 := by decide
theorem hpExp793537 : ¬ 793537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 793537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp793547 : Nat.Prime 793547 := by norm_num
theorem hc1793547 : (K28Cubic.c1 : ZMod 793547) ≠ 0 := by decide
theorem hpExp793547 : ¬ 793547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 793547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp793553 : Nat.Prime 793553 := by norm_num
theorem hc1793553 : (K28Cubic.c1 : ZMod 793553) ≠ 0 := by decide
theorem hpExp793553 : ¬ 793553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 793553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp793591 : Nat.Prime 793591 := by norm_num
theorem hc1793591 : (K28Cubic.c1 : ZMod 793591) ≠ 0 := by decide
theorem hpExp793591 : ¬ 793591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 793591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp793607 : Nat.Prime 793607 := by norm_num
theorem hc1793607 : (K28Cubic.c1 : ZMod 793607) ≠ 0 := by decide
theorem hpExp793607 : ¬ 793607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 793607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp793621 : Nat.Prime 793621 := by norm_num
theorem hc1793621 : (K28Cubic.c1 : ZMod 793621) ≠ 0 := by decide
theorem hpExp793621 : ¬ 793621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 793621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp793669 : Nat.Prime 793669 := by norm_num
theorem hc1793669 : (K28Cubic.c1 : ZMod 793669) ≠ 0 := by decide
theorem hpExp793669 : ¬ 793669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 793669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp793673 : Nat.Prime 793673 := by norm_num
theorem hc1793673 : (K28Cubic.c1 : ZMod 793673) ≠ 0 := by decide
theorem hpExp793673 : ¬ 793673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 793673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp793691 : Nat.Prime 793691 := by norm_num
theorem hc1793691 : (K28Cubic.c1 : ZMod 793691) ≠ 0 := by decide
theorem hpExp793691 : ¬ 793691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 793691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp793699 : Nat.Prime 793699 := by norm_num
theorem hc1793699 : (K28Cubic.c1 : ZMod 793699) ≠ 0 := by decide
theorem hpExp793699 : ¬ 793699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 793699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp793711 : Nat.Prime 793711 := by norm_num
theorem hc1793711 : (K28Cubic.c1 : ZMod 793711) ≠ 0 := by decide
theorem hpExp793711 : ¬ 793711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 793711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp793717 : Nat.Prime 793717 := by norm_num
theorem hc1793717 : (K28Cubic.c1 : ZMod 793717) ≠ 0 := by decide
theorem hpExp793717 : ¬ 793717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 793717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp793721 : Nat.Prime 793721 := by norm_num
theorem hc1793721 : (K28Cubic.c1 : ZMod 793721) ≠ 0 := by decide
theorem hpExp793721 : ¬ 793721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 793721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp793733 : Nat.Prime 793733 := by norm_num
theorem hc1793733 : (K28Cubic.c1 : ZMod 793733) ≠ 0 := by decide
theorem hpExp793733 : ¬ 793733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 793733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp793739 : Nat.Prime 793739 := by norm_num
theorem hc1793739 : (K28Cubic.c1 : ZMod 793739) ≠ 0 := by decide
theorem hpExp793739 : ¬ 793739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 793739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp793769 : Nat.Prime 793769 := by norm_num
theorem hc1793769 : (K28Cubic.c1 : ZMod 793769) ≠ 0 := by decide
theorem hpExp793769 : ¬ 793769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 793769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp793787 : Nat.Prime 793787 := by norm_num
theorem hc1793787 : (K28Cubic.c1 : ZMod 793787) ≠ 0 := by decide
theorem hpExp793787 : ¬ 793787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 793787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp793789 : Nat.Prime 793789 := by norm_num
theorem hc1793789 : (K28Cubic.c1 : ZMod 793789) ≠ 0 := by decide
theorem hpExp793789 : ¬ 793789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 793789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp793813 : Nat.Prime 793813 := by norm_num
theorem hc1793813 : (K28Cubic.c1 : ZMod 793813) ≠ 0 := by decide
theorem hpExp793813 : ¬ 793813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 793813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp793841 : Nat.Prime 793841 := by norm_num
theorem hc1793841 : (K28Cubic.c1 : ZMod 793841) ≠ 0 := by decide
theorem hpExp793841 : ¬ 793841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 793841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp793843 : Nat.Prime 793843 := by norm_num
theorem hc1793843 : (K28Cubic.c1 : ZMod 793843) ≠ 0 := by decide
theorem hpExp793843 : ¬ 793843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 793843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp793853 : Nat.Prime 793853 := by norm_num
theorem hc1793853 : (K28Cubic.c1 : ZMod 793853) ≠ 0 := by decide
theorem hpExp793853 : ¬ 793853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 793853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp793889 : Nat.Prime 793889 := by norm_num
theorem hc1793889 : (K28Cubic.c1 : ZMod 793889) ≠ 0 := by decide
theorem hpExp793889 : ¬ 793889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 793889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp793931 : Nat.Prime 793931 := by norm_num
theorem hc1793931 : (K28Cubic.c1 : ZMod 793931) ≠ 0 := by decide
theorem hpExp793931 : ¬ 793931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 793931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp793967 : Nat.Prime 793967 := by norm_num
theorem hc1793967 : (K28Cubic.c1 : ZMod 793967) ≠ 0 := by decide
theorem hpExp793967 : ¬ 793967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 793967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp793979 : Nat.Prime 793979 := by norm_num
theorem hc1793979 : (K28Cubic.c1 : ZMod 793979) ≠ 0 := by decide
theorem hpExp793979 : ¬ 793979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 793979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp793981 : Nat.Prime 793981 := by norm_num
theorem hc1793981 : (K28Cubic.c1 : ZMod 793981) ≠ 0 := by decide
theorem hpExp793981 : ¬ 793981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 793981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp794009 : Nat.Prime 794009 := by norm_num
theorem hc1794009 : (K28Cubic.c1 : ZMod 794009) ≠ 0 := by decide
theorem hpExp794009 : ¬ 794009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 794009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp794011 : Nat.Prime 794011 := by norm_num
theorem hc1794011 : (K28Cubic.c1 : ZMod 794011) ≠ 0 := by decide
theorem hpExp794011 : ¬ 794011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 794011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp794033 : Nat.Prime 794033 := by norm_num
theorem hc1794033 : (K28Cubic.c1 : ZMod 794033) ≠ 0 := by decide
theorem hpExp794033 : ¬ 794033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 794033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp794063 : Nat.Prime 794063 := by norm_num
theorem hc1794063 : (K28Cubic.c1 : ZMod 794063) ≠ 0 := by decide
theorem hpExp794063 : ¬ 794063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 794063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp794071 : Nat.Prime 794071 := by norm_num
theorem hc1794071 : (K28Cubic.c1 : ZMod 794071) ≠ 0 := by decide
theorem hpExp794071 : ¬ 794071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 794071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp794077 : Nat.Prime 794077 := by norm_num
theorem hc1794077 : (K28Cubic.c1 : ZMod 794077) ≠ 0 := by decide
theorem hpExp794077 : ¬ 794077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 794077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp794089 : Nat.Prime 794089 := by norm_num
theorem hc1794089 : (K28Cubic.c1 : ZMod 794089) ≠ 0 := by decide
theorem hpExp794089 : ¬ 794089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 794089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp794111 : Nat.Prime 794111 := by norm_num
theorem hc1794111 : (K28Cubic.c1 : ZMod 794111) ≠ 0 := by decide
theorem hpExp794111 : ¬ 794111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 794111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp794113 : Nat.Prime 794113 := by norm_num
theorem hc1794113 : (K28Cubic.c1 : ZMod 794113) ≠ 0 := by decide
theorem hpExp794113 : ¬ 794113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 794113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp794119 : Nat.Prime 794119 := by norm_num
theorem hc1794119 : (K28Cubic.c1 : ZMod 794119) ≠ 0 := by decide
theorem hpExp794119 : ¬ 794119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 794119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp794137 : Nat.Prime 794137 := by norm_num
theorem hc1794137 : (K28Cubic.c1 : ZMod 794137) ≠ 0 := by decide
theorem hpExp794137 : ¬ 794137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 794137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp794149 : Nat.Prime 794149 := by norm_num
theorem hc1794149 : (K28Cubic.c1 : ZMod 794149) ≠ 0 := by decide
theorem hpExp794149 : ¬ 794149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 794149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp794153 : Nat.Prime 794153 := by norm_num
theorem hc1794153 : (K28Cubic.c1 : ZMod 794153) ≠ 0 := by decide
theorem hpExp794153 : ¬ 794153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 794153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp794161 : Nat.Prime 794161 := by norm_num
theorem hc1794161 : (K28Cubic.c1 : ZMod 794161) ≠ 0 := by decide
theorem hpExp794161 : ¬ 794161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 794161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp794173 : Nat.Prime 794173 := by norm_num
theorem hc1794173 : (K28Cubic.c1 : ZMod 794173) ≠ 0 := by decide
theorem hpExp794173 : ¬ 794173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 794173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp794179 : Nat.Prime 794179 := by norm_num
theorem hc1794179 : (K28Cubic.c1 : ZMod 794179) ≠ 0 := by decide
theorem hpExp794179 : ¬ 794179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 794179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp794191 : Nat.Prime 794191 := by norm_num
theorem hc1794191 : (K28Cubic.c1 : ZMod 794191) ≠ 0 := by decide
theorem hpExp794191 : ¬ 794191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 794191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp794201 : Nat.Prime 794201 := by norm_num
theorem hc1794201 : (K28Cubic.c1 : ZMod 794201) ≠ 0 := by decide
theorem hpExp794201 : ¬ 794201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 794201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp794203 : Nat.Prime 794203 := by norm_num
theorem hc1794203 : (K28Cubic.c1 : ZMod 794203) ≠ 0 := by decide
theorem hpExp794203 : ¬ 794203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 794203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp794221 : Nat.Prime 794221 := by norm_num
theorem hc1794221 : (K28Cubic.c1 : ZMod 794221) ≠ 0 := by decide
theorem hpExp794221 : ¬ 794221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 794221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp794239 : Nat.Prime 794239 := by norm_num
theorem hc1794239 : (K28Cubic.c1 : ZMod 794239) ≠ 0 := by decide
theorem hpExp794239 : ¬ 794239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 794239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp794249 : Nat.Prime 794249 := by norm_num
theorem hc1794249 : (K28Cubic.c1 : ZMod 794249) ≠ 0 := by decide
theorem hpExp794249 : ¬ 794249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 794249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp794327 : Nat.Prime 794327 := by norm_num
theorem hc1794327 : (K28Cubic.c1 : ZMod 794327) ≠ 0 := by decide
theorem hpExp794327 : ¬ 794327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 794327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp794341 : Nat.Prime 794341 := by norm_num
theorem hc1794341 : (K28Cubic.c1 : ZMod 794341) ≠ 0 := by decide
theorem hpExp794341 : ¬ 794341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 794341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp794363 : Nat.Prime 794363 := by norm_num
theorem hc1794363 : (K28Cubic.c1 : ZMod 794363) ≠ 0 := by decide
theorem hpExp794363 : ¬ 794363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 794363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp794383 : Nat.Prime 794383 := by norm_num
theorem hc1794383 : (K28Cubic.c1 : ZMod 794383) ≠ 0 := by decide
theorem hpExp794383 : ¬ 794383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 794383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp794389 : Nat.Prime 794389 := by norm_num
theorem hc1794389 : (K28Cubic.c1 : ZMod 794389) ≠ 0 := by decide
theorem hpExp794389 : ¬ 794389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 794389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp794407 : Nat.Prime 794407 := by norm_num
theorem hc1794407 : (K28Cubic.c1 : ZMod 794407) ≠ 0 := by decide
theorem hpExp794407 : ¬ 794407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 794407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp794413 : Nat.Prime 794413 := by norm_num
theorem hc1794413 : (K28Cubic.c1 : ZMod 794413) ≠ 0 := by decide
theorem hpExp794413 : ¬ 794413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 794413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp794449 : Nat.Prime 794449 := by norm_num
theorem hc1794449 : (K28Cubic.c1 : ZMod 794449) ≠ 0 := by decide
theorem hpExp794449 : ¬ 794449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 794449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp794471 : Nat.Prime 794471 := by norm_num
theorem hc1794471 : (K28Cubic.c1 : ZMod 794471) ≠ 0 := by decide
theorem hpExp794471 : ¬ 794471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 794471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp794477 : Nat.Prime 794477 := by norm_num
theorem hc1794477 : (K28Cubic.c1 : ZMod 794477) ≠ 0 := by decide
theorem hpExp794477 : ¬ 794477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 794477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp794483 : Nat.Prime 794483 := by norm_num
theorem hc1794483 : (K28Cubic.c1 : ZMod 794483) ≠ 0 := by decide
theorem hpExp794483 : ¬ 794483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 794483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp794491 : Nat.Prime 794491 := by norm_num
theorem hc1794491 : (K28Cubic.c1 : ZMod 794491) ≠ 0 := by decide
theorem hpExp794491 : ¬ 794491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 794491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp794509 : Nat.Prime 794509 := by norm_num
theorem hc1794509 : (K28Cubic.c1 : ZMod 794509) ≠ 0 := by decide
theorem hpExp794509 : ¬ 794509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 794509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp794531 : Nat.Prime 794531 := by norm_num
theorem hc1794531 : (K28Cubic.c1 : ZMod 794531) ≠ 0 := by decide
theorem hpExp794531 : ¬ 794531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 794531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp794537 : Nat.Prime 794537 := by norm_num
theorem hc1794537 : (K28Cubic.c1 : ZMod 794537) ≠ 0 := by decide
theorem hpExp794537 : ¬ 794537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 794537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp794543 : Nat.Prime 794543 := by norm_num
theorem hc1794543 : (K28Cubic.c1 : ZMod 794543) ≠ 0 := by decide
theorem hpExp794543 : ¬ 794543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 794543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp794551 : Nat.Prime 794551 := by norm_num
theorem hc1794551 : (K28Cubic.c1 : ZMod 794551) ≠ 0 := by decide
theorem hpExp794551 : ¬ 794551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 794551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp794557 : Nat.Prime 794557 := by norm_num
theorem hc1794557 : (K28Cubic.c1 : ZMod 794557) ≠ 0 := by decide
theorem hpExp794557 : ¬ 794557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 794557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp794569 : Nat.Prime 794569 := by norm_num
theorem hc1794569 : (K28Cubic.c1 : ZMod 794569) ≠ 0 := by decide
theorem hpExp794569 : ¬ 794569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 794569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp794579 : Nat.Prime 794579 := by norm_num
theorem hc1794579 : (K28Cubic.c1 : ZMod 794579) ≠ 0 := by decide
theorem hpExp794579 : ¬ 794579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 794579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp794593 : Nat.Prime 794593 := by norm_num
theorem hc1794593 : (K28Cubic.c1 : ZMod 794593) ≠ 0 := by decide
theorem hpExp794593 : ¬ 794593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 794593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp794653 : Nat.Prime 794653 := by norm_num
theorem hc1794653 : (K28Cubic.c1 : ZMod 794653) ≠ 0 := by decide
theorem hpExp794653 : ¬ 794653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 794653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp794659 : Nat.Prime 794659 := by norm_num
theorem hc1794659 : (K28Cubic.c1 : ZMod 794659) ≠ 0 := by decide
theorem hpExp794659 : ¬ 794659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 794659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp794669 : Nat.Prime 794669 := by norm_num
theorem hc1794669 : (K28Cubic.c1 : ZMod 794669) ≠ 0 := by decide
theorem hpExp794669 : ¬ 794669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 794669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp794693 : Nat.Prime 794693 := by norm_num
theorem hc1794693 : (K28Cubic.c1 : ZMod 794693) ≠ 0 := by decide
theorem hpExp794693 : ¬ 794693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 794693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp794711 : Nat.Prime 794711 := by norm_num
theorem hc1794711 : (K28Cubic.c1 : ZMod 794711) ≠ 0 := by decide
theorem hpExp794711 : ¬ 794711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 794711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp794741 : Nat.Prime 794741 := by norm_num
theorem hc1794741 : (K28Cubic.c1 : ZMod 794741) ≠ 0 := by decide
theorem hpExp794741 : ¬ 794741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 794741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp794743 : Nat.Prime 794743 := by norm_num
theorem hc1794743 : (K28Cubic.c1 : ZMod 794743) ≠ 0 := by decide
theorem hpExp794743 : ¬ 794743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 794743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp794749 : Nat.Prime 794749 := by norm_num
theorem hc1794749 : (K28Cubic.c1 : ZMod 794749) ≠ 0 := by decide
theorem hpExp794749 : ¬ 794749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 794749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp794831 : Nat.Prime 794831 := by norm_num
theorem hc1794831 : (K28Cubic.c1 : ZMod 794831) ≠ 0 := by decide
theorem hpExp794831 : ¬ 794831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 794831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp794879 : Nat.Prime 794879 := by norm_num
theorem hc1794879 : (K28Cubic.c1 : ZMod 794879) ≠ 0 := by decide
theorem hpExp794879 : ¬ 794879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 794879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp794887 : Nat.Prime 794887 := by norm_num
theorem hc1794887 : (K28Cubic.c1 : ZMod 794887) ≠ 0 := by decide
theorem hpExp794887 : ¬ 794887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 794887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp794921 : Nat.Prime 794921 := by norm_num
theorem hc1794921 : (K28Cubic.c1 : ZMod 794921) ≠ 0 := by decide
theorem hpExp794921 : ¬ 794921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 794921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp794923 : Nat.Prime 794923 := by norm_num
theorem hc1794923 : (K28Cubic.c1 : ZMod 794923) ≠ 0 := by decide
theorem hpExp794923 : ¬ 794923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 794923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp794953 : Nat.Prime 794953 := by norm_num
theorem hc1794953 : (K28Cubic.c1 : ZMod 794953) ≠ 0 := by decide
theorem hpExp794953 : ¬ 794953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 794953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp794957 : Nat.Prime 794957 := by norm_num
theorem hc1794957 : (K28Cubic.c1 : ZMod 794957) ≠ 0 := by decide
theorem hpExp794957 : ¬ 794957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 794957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp794993 : Nat.Prime 794993 := by norm_num
theorem hc1794993 : (K28Cubic.c1 : ZMod 794993) ≠ 0 := by decide
theorem hpExp794993 : ¬ 794993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 794993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp794999 : Nat.Prime 794999 := by norm_num
theorem hc1794999 : (K28Cubic.c1 : ZMod 794999) ≠ 0 := by decide
theorem hpExp794999 : ¬ 794999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 794999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp795007 : Nat.Prime 795007 := by norm_num
theorem hc1795007 : (K28Cubic.c1 : ZMod 795007) ≠ 0 := by decide
theorem hpExp795007 : ¬ 795007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 795007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp795023 : Nat.Prime 795023 := by norm_num
theorem hc1795023 : (K28Cubic.c1 : ZMod 795023) ≠ 0 := by decide
theorem hpExp795023 : ¬ 795023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 795023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp795077 : Nat.Prime 795077 := by norm_num
theorem hc1795077 : (K28Cubic.c1 : ZMod 795077) ≠ 0 := by decide
theorem hpExp795077 : ¬ 795077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 795077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp795079 : Nat.Prime 795079 := by norm_num
theorem hc1795079 : (K28Cubic.c1 : ZMod 795079) ≠ 0 := by decide
theorem hpExp795079 : ¬ 795079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 795079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp795083 : Nat.Prime 795083 := by norm_num
theorem hc1795083 : (K28Cubic.c1 : ZMod 795083) ≠ 0 := by decide
theorem hpExp795083 : ¬ 795083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 795083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp795097 : Nat.Prime 795097 := by norm_num
theorem hc1795097 : (K28Cubic.c1 : ZMod 795097) ≠ 0 := by decide
theorem hpExp795097 : ¬ 795097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 795097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp795103 : Nat.Prime 795103 := by norm_num
theorem hc1795103 : (K28Cubic.c1 : ZMod 795103) ≠ 0 := by decide
theorem hpExp795103 : ¬ 795103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 795103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp795127 : Nat.Prime 795127 := by norm_num
theorem hc1795127 : (K28Cubic.c1 : ZMod 795127) ≠ 0 := by decide
theorem hpExp795127 : ¬ 795127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 795127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp795161 : Nat.Prime 795161 := by norm_num
theorem hc1795161 : (K28Cubic.c1 : ZMod 795161) ≠ 0 := by decide
theorem hpExp795161 : ¬ 795161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 795161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp795187 : Nat.Prime 795187 := by norm_num
theorem hc1795187 : (K28Cubic.c1 : ZMod 795187) ≠ 0 := by decide
theorem hpExp795187 : ¬ 795187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 795187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp795203 : Nat.Prime 795203 := by norm_num
theorem hc1795203 : (K28Cubic.c1 : ZMod 795203) ≠ 0 := by decide
theorem hpExp795203 : ¬ 795203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 795203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp795217 : Nat.Prime 795217 := by norm_num
theorem hc1795217 : (K28Cubic.c1 : ZMod 795217) ≠ 0 := by decide
theorem hpExp795217 : ¬ 795217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 795217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp795233 : Nat.Prime 795233 := by norm_num
theorem hc1795233 : (K28Cubic.c1 : ZMod 795233) ≠ 0 := by decide
theorem hpExp795233 : ¬ 795233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 795233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp795239 : Nat.Prime 795239 := by norm_num
theorem hc1795239 : (K28Cubic.c1 : ZMod 795239) ≠ 0 := by decide
theorem hpExp795239 : ¬ 795239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 795239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp795251 : Nat.Prime 795251 := by norm_num
theorem hc1795251 : (K28Cubic.c1 : ZMod 795251) ≠ 0 := by decide
theorem hpExp795251 : ¬ 795251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 795251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp795253 : Nat.Prime 795253 := by norm_num
theorem hc1795253 : (K28Cubic.c1 : ZMod 795253) ≠ 0 := by decide
theorem hpExp795253 : ¬ 795253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 795253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp795299 : Nat.Prime 795299 := by norm_num
theorem hc1795299 : (K28Cubic.c1 : ZMod 795299) ≠ 0 := by decide
theorem hpExp795299 : ¬ 795299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 795299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp795323 : Nat.Prime 795323 := by norm_num
theorem hc1795323 : (K28Cubic.c1 : ZMod 795323) ≠ 0 := by decide
theorem hpExp795323 : ¬ 795323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 795323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp795329 : Nat.Prime 795329 := by norm_num
theorem hc1795329 : (K28Cubic.c1 : ZMod 795329) ≠ 0 := by decide
theorem hpExp795329 : ¬ 795329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 795329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp795337 : Nat.Prime 795337 := by norm_num
theorem hc1795337 : (K28Cubic.c1 : ZMod 795337) ≠ 0 := by decide
theorem hpExp795337 : ¬ 795337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 795337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp795343 : Nat.Prime 795343 := by norm_num
theorem hc1795343 : (K28Cubic.c1 : ZMod 795343) ≠ 0 := by decide
theorem hpExp795343 : ¬ 795343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 795343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp795349 : Nat.Prime 795349 := by norm_num
theorem hc1795349 : (K28Cubic.c1 : ZMod 795349) ≠ 0 := by decide
theorem hpExp795349 : ¬ 795349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 795349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp795449 : Nat.Prime 795449 := by norm_num
theorem hc1795449 : (K28Cubic.c1 : ZMod 795449) ≠ 0 := by decide
theorem hpExp795449 : ¬ 795449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 795449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp795461 : Nat.Prime 795461 := by norm_num
theorem hc1795461 : (K28Cubic.c1 : ZMod 795461) ≠ 0 := by decide
theorem hpExp795461 : ¬ 795461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 795461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp795467 : Nat.Prime 795467 := by norm_num
theorem hc1795467 : (K28Cubic.c1 : ZMod 795467) ≠ 0 := by decide
theorem hpExp795467 : ¬ 795467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 795467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp795479 : Nat.Prime 795479 := by norm_num
theorem hc1795479 : (K28Cubic.c1 : ZMod 795479) ≠ 0 := by decide
theorem hpExp795479 : ¬ 795479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 795479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp795503 : Nat.Prime 795503 := by norm_num
theorem hc1795503 : (K28Cubic.c1 : ZMod 795503) ≠ 0 := by decide
theorem hpExp795503 : ¬ 795503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 795503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp795517 : Nat.Prime 795517 := by norm_num
theorem hc1795517 : (K28Cubic.c1 : ZMod 795517) ≠ 0 := by decide
theorem hpExp795517 : ¬ 795517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 795517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp795527 : Nat.Prime 795527 := by norm_num
theorem hc1795527 : (K28Cubic.c1 : ZMod 795527) ≠ 0 := by decide
theorem hpExp795527 : ¬ 795527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 795527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp795539 : Nat.Prime 795539 := by norm_num
theorem hc1795539 : (K28Cubic.c1 : ZMod 795539) ≠ 0 := by decide
theorem hpExp795539 : ¬ 795539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 795539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp795551 : Nat.Prime 795551 := by norm_num
theorem hc1795551 : (K28Cubic.c1 : ZMod 795551) ≠ 0 := by decide
theorem hpExp795551 : ¬ 795551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 795551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp795581 : Nat.Prime 795581 := by norm_num
theorem hc1795581 : (K28Cubic.c1 : ZMod 795581) ≠ 0 := by decide
theorem hpExp795581 : ¬ 795581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 795581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp795589 : Nat.Prime 795589 := by norm_num
theorem hc1795589 : (K28Cubic.c1 : ZMod 795589) ≠ 0 := by decide
theorem hpExp795589 : ¬ 795589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 795589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp795601 : Nat.Prime 795601 := by norm_num
theorem hc1795601 : (K28Cubic.c1 : ZMod 795601) ≠ 0 := by decide
theorem hpExp795601 : ¬ 795601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 795601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp795643 : Nat.Prime 795643 := by norm_num
theorem hc1795643 : (K28Cubic.c1 : ZMod 795643) ≠ 0 := by decide
theorem hpExp795643 : ¬ 795643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 795643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp795647 : Nat.Prime 795647 := by norm_num
theorem hc1795647 : (K28Cubic.c1 : ZMod 795647) ≠ 0 := by decide
theorem hpExp795647 : ¬ 795647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 795647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp795659 : Nat.Prime 795659 := by norm_num
theorem hc1795659 : (K28Cubic.c1 : ZMod 795659) ≠ 0 := by decide
theorem hpExp795659 : ¬ 795659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 795659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp795661 : Nat.Prime 795661 := by norm_num
theorem hc1795661 : (K28Cubic.c1 : ZMod 795661) ≠ 0 := by decide
theorem hpExp795661 : ¬ 795661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 795661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp795667 : Nat.Prime 795667 := by norm_num
theorem hc1795667 : (K28Cubic.c1 : ZMod 795667) ≠ 0 := by decide
theorem hpExp795667 : ¬ 795667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 795667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp795679 : Nat.Prime 795679 := by norm_num
theorem hc1795679 : (K28Cubic.c1 : ZMod 795679) ≠ 0 := by decide
theorem hpExp795679 : ¬ 795679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 795679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp795703 : Nat.Prime 795703 := by norm_num
theorem hc1795703 : (K28Cubic.c1 : ZMod 795703) ≠ 0 := by decide
theorem hpExp795703 : ¬ 795703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 795703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp795709 : Nat.Prime 795709 := by norm_num
theorem hc1795709 : (K28Cubic.c1 : ZMod 795709) ≠ 0 := by decide
theorem hpExp795709 : ¬ 795709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 795709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp795713 : Nat.Prime 795713 := by norm_num
theorem hc1795713 : (K28Cubic.c1 : ZMod 795713) ≠ 0 := by decide
theorem hpExp795713 : ¬ 795713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 795713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp795761 : Nat.Prime 795761 := by norm_num
theorem hc1795761 : (K28Cubic.c1 : ZMod 795761) ≠ 0 := by decide
theorem hpExp795761 : ¬ 795761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 795761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp795763 : Nat.Prime 795763 := by norm_num
theorem hc1795763 : (K28Cubic.c1 : ZMod 795763) ≠ 0 := by decide
theorem hpExp795763 : ¬ 795763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 795763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp795791 : Nat.Prime 795791 := by norm_num
theorem hc1795791 : (K28Cubic.c1 : ZMod 795791) ≠ 0 := by decide
theorem hpExp795791 : ¬ 795791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 795791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp795797 : Nat.Prime 795797 := by norm_num
theorem hc1795797 : (K28Cubic.c1 : ZMod 795797) ≠ 0 := by decide
theorem hpExp795797 : ¬ 795797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 795797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp795799 : Nat.Prime 795799 := by norm_num
theorem hc1795799 : (K28Cubic.c1 : ZMod 795799) ≠ 0 := by decide
theorem hpExp795799 : ¬ 795799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 795799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp795803 : Nat.Prime 795803 := by norm_num
theorem hc1795803 : (K28Cubic.c1 : ZMod 795803) ≠ 0 := by decide
theorem hpExp795803 : ¬ 795803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 795803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp795827 : Nat.Prime 795827 := by norm_num
theorem hc1795827 : (K28Cubic.c1 : ZMod 795827) ≠ 0 := by decide
theorem hpExp795827 : ¬ 795827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 795827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp795829 : Nat.Prime 795829 := by norm_num
theorem hc1795829 : (K28Cubic.c1 : ZMod 795829) ≠ 0 := by decide
theorem hpExp795829 : ¬ 795829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 795829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp795877 : Nat.Prime 795877 := by norm_num
theorem hc1795877 : (K28Cubic.c1 : ZMod 795877) ≠ 0 := by decide
theorem hpExp795877 : ¬ 795877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 795877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp795913 : Nat.Prime 795913 := by norm_num
theorem hc1795913 : (K28Cubic.c1 : ZMod 795913) ≠ 0 := by decide
theorem hpExp795913 : ¬ 795913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 795913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp795937 : Nat.Prime 795937 := by norm_num
theorem hc1795937 : (K28Cubic.c1 : ZMod 795937) ≠ 0 := by decide
theorem hpExp795937 : ¬ 795937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 795937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp795941 : Nat.Prime 795941 := by norm_num
theorem hc1795941 : (K28Cubic.c1 : ZMod 795941) ≠ 0 := by decide
theorem hpExp795941 : ¬ 795941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 795941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp795943 : Nat.Prime 795943 := by norm_num
theorem hc1795943 : (K28Cubic.c1 : ZMod 795943) ≠ 0 := by decide
theorem hpExp795943 : ¬ 795943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 795943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp795947 : Nat.Prime 795947 := by norm_num
theorem hc1795947 : (K28Cubic.c1 : ZMod 795947) ≠ 0 := by decide
theorem hpExp795947 : ¬ 795947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 795947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block63232

/-- Raw-root certificates 63232 through 63487; original columns are stored explicitly. -/
def cert63232 : Fin 256 → RootCert := ![
  { original := ⟨63249, by norm_num⟩, p := 792983, hp := Block63232.hp792983, r := 64612, t := 633041, hrt := by decide, hc1 := Block63232.hc1792983, hpExp := Block63232.hpExp792983, ht := by decide },
  { original := ⟨63250, by norm_num⟩, p := 792983, hp := Block63232.hp792983, r := 383006, t := 776413, hrt := by decide, hc1 := Block63232.hc1792983, hpExp := Block63232.hpExp792983, ht := by decide },
  { original := ⟨63251, by norm_num⟩, p := 792983, hp := Block63232.hp792983, r := 486397, t := 176512, hrt := by decide, hc1 := Block63232.hc1792983, hpExp := Block63232.hpExp792983, ht := by decide },
  { original := ⟨63252, by norm_num⟩, p := 792989, hp := Block63232.hp792989, r := 305645, t := 439314, hrt := by decide, hc1 := Block63232.hc1792989, hpExp := Block63232.hpExp792989, ht := by decide },
  { original := ⟨63253, by norm_num⟩, p := 792991, hp := Block63232.hp792991, r := 283517, t := 9839, hrt := by decide, hc1 := Block63232.hc1792991, hpExp := Block63232.hpExp792991, ht := by decide },
  { original := ⟨63254, by norm_num⟩, p := 793043, hp := Block63232.hp793043, r := 230540, t := 39047, hrt := by decide, hc1 := Block63232.hc1793043, hpExp := Block63232.hpExp793043, ht := by decide },
  { original := ⟨63255, by norm_num⟩, p := 793099, hp := Block63232.hp793099, r := 126977, t := 529511, hrt := by decide, hc1 := Block63232.hc1793099, hpExp := Block63232.hpExp793099, ht := by decide },
  { original := ⟨63256, by norm_num⟩, p := 793099, hp := Block63232.hp793099, r := 580475, t := 257335, hrt := by decide, hc1 := Block63232.hc1793099, hpExp := Block63232.hpExp793099, ht := by decide },
  { original := ⟨63257, by norm_num⟩, p := 793099, hp := Block63232.hp793099, r := 735373, t := 6253, hrt := by decide, hc1 := Block63232.hc1793099, hpExp := Block63232.hpExp793099, ht := by decide },
  { original := ⟨63258, by norm_num⟩, p := 793103, hp := Block63232.hp793103, r := 37247, t := 224081, hrt := by decide, hc1 := Block63232.hc1793103, hpExp := Block63232.hpExp793103, ht := by decide },
  { original := ⟨63259, by norm_num⟩, p := 793123, hp := Block63232.hp793123, r := 562339, t := 126124, hrt := by decide, hc1 := Block63232.hc1793123, hpExp := Block63232.hpExp793123, ht := by decide },
  { original := ⟨63260, by norm_num⟩, p := 793129, hp := Block63232.hp793129, r := 331461, t := 152128, hrt := by decide, hc1 := Block63232.hc1793129, hpExp := Block63232.hpExp793129, ht := by decide },
  { original := ⟨63261, by norm_num⟩, p := 793129, hp := Block63232.hp793129, r := 433341, t := 88128, hrt := by decide, hc1 := Block63232.hc1793129, hpExp := Block63232.hpExp793129, ht := by decide },
  { original := ⟨63262, by norm_num⟩, p := 793129, hp := Block63232.hp793129, r := 702286, t := 552873, hrt := by decide, hc1 := Block63232.hc1793129, hpExp := Block63232.hpExp793129, ht := by decide },
  { original := ⟨63263, by norm_num⟩, p := 793139, hp := Block63232.hp793139, r := 50307, t := 555536, hrt := by decide, hc1 := Block63232.hc1793139, hpExp := Block63232.hpExp793139, ht := by decide },
  { original := ⟨63264, by norm_num⟩, p := 793297, hp := Block63232.hp793297, r := 135103, t := 789582, hrt := by decide, hc1 := Block63232.hc1793297, hpExp := Block63232.hpExp793297, ht := by decide },
  { original := ⟨63265, by norm_num⟩, p := 793301, hp := Block63232.hp793301, r := 506765, t := 72925, hrt := by decide, hc1 := Block63232.hc1793301, hpExp := Block63232.hpExp793301, ht := by decide },
  { original := ⟨63266, by norm_num⟩, p := 793327, hp := Block63232.hp793327, r := 702386, t := 748943, hrt := by decide, hc1 := Block63232.hc1793327, hpExp := Block63232.hpExp793327, ht := by decide },
  { original := ⟨63267, by norm_num⟩, p := 793333, hp := Block63232.hp793333, r := 118071, t := 564375, hrt := by decide, hc1 := Block63232.hc1793333, hpExp := Block63232.hpExp793333, ht := by decide },
  { original := ⟨63268, by norm_num⟩, p := 793337, hp := Block63232.hp793337, r := 138802, t := 255265, hrt := by decide, hc1 := Block63232.hc1793337, hpExp := Block63232.hpExp793337, ht := by decide },
  { original := ⟨63269, by norm_num⟩, p := 793343, hp := Block63232.hp793343, r := 282124, t := 792034, hrt := by decide, hc1 := Block63232.hc1793343, hpExp := Block63232.hpExp793343, ht := by decide },
  { original := ⟨63270, by norm_num⟩, p := 793379, hp := Block63232.hp793379, r := 326488, t := 411762, hrt := by decide, hc1 := Block63232.hc1793379, hpExp := Block63232.hpExp793379, ht := by decide },
  { original := ⟨63271, by norm_num⟩, p := 793399, hp := Block63232.hp793399, r := 182427, t := 507218, hrt := by decide, hc1 := Block63232.hc1793399, hpExp := Block63232.hpExp793399, ht := by decide },
  { original := ⟨63272, by norm_num⟩, p := 793399, hp := Block63232.hp793399, r := 585359, t := 388360, hrt := by decide, hc1 := Block63232.hc1793399, hpExp := Block63232.hpExp793399, ht := by decide },
  { original := ⟨63273, by norm_num⟩, p := 793399, hp := Block63232.hp793399, r := 630289, t := 691220, hrt := by decide, hc1 := Block63232.hc1793399, hpExp := Block63232.hpExp793399, ht := by decide },
  { original := ⟨63274, by norm_num⟩, p := 793439, hp := Block63232.hp793439, r := 5223, t := 146196, hrt := by decide, hc1 := Block63232.hc1793439, hpExp := Block63232.hpExp793439, ht := by decide },
  { original := ⟨63275, by norm_num⟩, p := 793453, hp := Block63232.hp793453, r := 78012, t := 541580, hrt := by decide, hc1 := Block63232.hc1793453, hpExp := Block63232.hpExp793453, ht := by decide },
  { original := ⟨63276, by norm_num⟩, p := 793487, hp := Block63232.hp793487, r := 471956, t := 398295, hrt := by decide, hc1 := Block63232.hc1793487, hpExp := Block63232.hpExp793487, ht := by decide },
  { original := ⟨63277, by norm_num⟩, p := 793487, hp := Block63232.hp793487, r := 702279, t := 492744, hrt := by decide, hc1 := Block63232.hc1793487, hpExp := Block63232.hpExp793487, ht := by decide },
  { original := ⟨63278, by norm_num⟩, p := 793487, hp := Block63232.hp793487, r := 710551, t := 695935, hrt := by decide, hc1 := Block63232.hc1793487, hpExp := Block63232.hpExp793487, ht := by decide },
  { original := ⟨63279, by norm_num⟩, p := 793489, hp := Block63232.hp793489, r := 322180, t := 589958, hrt := by decide, hc1 := Block63232.hc1793489, hpExp := Block63232.hpExp793489, ht := by decide },
  { original := ⟨63280, by norm_num⟩, p := 793493, hp := Block63232.hp793493, r := 109774, t := 372430, hrt := by decide, hc1 := Block63232.hc1793493, hpExp := Block63232.hpExp793493, ht := by decide },
  { original := ⟨63281, by norm_num⟩, p := 793511, hp := Block63232.hp793511, r := 371702, t := 547917, hrt := by decide, hc1 := Block63232.hc1793511, hpExp := Block63232.hpExp793511, ht := by decide },
  { original := ⟨63282, by norm_num⟩, p := 793519, hp := Block63232.hp793519, r := 55098, t := 722035, hrt := by decide, hc1 := Block63232.hc1793519, hpExp := Block63232.hpExp793519, ht := by decide },
  { original := ⟨63283, by norm_num⟩, p := 793537, hp := Block63232.hp793537, r := 397989, t := 535469, hrt := by decide, hc1 := Block63232.hc1793537, hpExp := Block63232.hpExp793537, ht := by decide },
  { original := ⟨63284, by norm_num⟩, p := 793547, hp := Block63232.hp793547, r := 667555, t := 16304, hrt := by decide, hc1 := Block63232.hc1793547, hpExp := Block63232.hpExp793547, ht := by decide },
  { original := ⟨63285, by norm_num⟩, p := 793553, hp := Block63232.hp793553, r := 115856, t := 643328, hrt := by decide, hc1 := Block63232.hc1793553, hpExp := Block63232.hpExp793553, ht := by decide },
  { original := ⟨63286, by norm_num⟩, p := 793591, hp := Block63232.hp793591, r := 737572, t := 256440, hrt := by decide, hc1 := Block63232.hc1793591, hpExp := Block63232.hpExp793591, ht := by decide },
  { original := ⟨63287, by norm_num⟩, p := 793607, hp := Block63232.hp793607, r := 375441, t := 571398, hrt := by decide, hc1 := Block63232.hc1793607, hpExp := Block63232.hpExp793607, ht := by decide },
  { original := ⟨63288, by norm_num⟩, p := 793621, hp := Block63232.hp793621, r := 479707, t := 561731, hrt := by decide, hc1 := Block63232.hc1793621, hpExp := Block63232.hpExp793621, ht := by decide },
  { original := ⟨63289, by norm_num⟩, p := 793669, hp := Block63232.hp793669, r := 536983, t := 98291, hrt := by decide, hc1 := Block63232.hc1793669, hpExp := Block63232.hpExp793669, ht := by decide },
  { original := ⟨63290, by norm_num⟩, p := 793673, hp := Block63232.hp793673, r := 563723, t := 365413, hrt := by decide, hc1 := Block63232.hc1793673, hpExp := Block63232.hpExp793673, ht := by decide },
  { original := ⟨63291, by norm_num⟩, p := 793691, hp := Block63232.hp793691, r := 654689, t := 308195, hrt := by decide, hc1 := Block63232.hc1793691, hpExp := Block63232.hpExp793691, ht := by decide },
  { original := ⟨63292, by norm_num⟩, p := 793699, hp := Block63232.hp793699, r := 179218, t := 598940, hrt := by decide, hc1 := Block63232.hc1793699, hpExp := Block63232.hpExp793699, ht := by decide },
  { original := ⟨63293, by norm_num⟩, p := 793699, hp := Block63232.hp793699, r := 183222, t := 165735, hrt := by decide, hc1 := Block63232.hc1793699, hpExp := Block63232.hpExp793699, ht := by decide },
  { original := ⟨63294, by norm_num⟩, p := 793699, hp := Block63232.hp793699, r := 776325, t := 29024, hrt := by decide, hc1 := Block63232.hc1793699, hpExp := Block63232.hpExp793699, ht := by decide },
  { original := ⟨63295, by norm_num⟩, p := 793711, hp := Block63232.hp793711, r := 20866, t := 657103, hrt := by decide, hc1 := Block63232.hc1793711, hpExp := Block63232.hpExp793711, ht := by decide },
  { original := ⟨63296, by norm_num⟩, p := 793711, hp := Block63232.hp793711, r := 104444, t := 342035, hrt := by decide, hc1 := Block63232.hc1793711, hpExp := Block63232.hpExp793711, ht := by decide },
  { original := ⟨63297, by norm_num⟩, p := 793711, hp := Block63232.hp793711, r := 525045, t := 588284, hrt := by decide, hc1 := Block63232.hc1793711, hpExp := Block63232.hpExp793711, ht := by decide },
  { original := ⟨63298, by norm_num⟩, p := 793717, hp := Block63232.hp793717, r := 271529, t := 133284, hrt := by decide, hc1 := Block63232.hc1793717, hpExp := Block63232.hpExp793717, ht := by decide },
  { original := ⟨63299, by norm_num⟩, p := 793721, hp := Block63232.hp793721, r := 700487, t := 776140, hrt := by decide, hc1 := Block63232.hc1793721, hpExp := Block63232.hpExp793721, ht := by decide },
  { original := ⟨63300, by norm_num⟩, p := 793733, hp := Block63232.hp793733, r := 241735, t := 723202, hrt := by decide, hc1 := Block63232.hc1793733, hpExp := Block63232.hpExp793733, ht := by decide },
  { original := ⟨63301, by norm_num⟩, p := 793739, hp := Block63232.hp793739, r := 30578, t := 527338, hrt := by decide, hc1 := Block63232.hc1793739, hpExp := Block63232.hpExp793739, ht := by decide },
  { original := ⟨63302, by norm_num⟩, p := 793739, hp := Block63232.hp793739, r := 520533, t := 268202, hrt := by decide, hc1 := Block63232.hc1793739, hpExp := Block63232.hpExp793739, ht := by decide },
  { original := ⟨63303, by norm_num⟩, p := 793739, hp := Block63232.hp793739, r := 579340, t := 791938, hrt := by decide, hc1 := Block63232.hc1793739, hpExp := Block63232.hpExp793739, ht := by decide },
  { original := ⟨63304, by norm_num⟩, p := 793769, hp := Block63232.hp793769, r := 56393, t := 329557, hrt := by decide, hc1 := Block63232.hc1793769, hpExp := Block63232.hpExp793769, ht := by decide },
  { original := ⟨63305, by norm_num⟩, p := 793769, hp := Block63232.hp793769, r := 232968, t := 457758, hrt := by decide, hc1 := Block63232.hc1793769, hpExp := Block63232.hpExp793769, ht := by decide },
  { original := ⟨63306, by norm_num⟩, p := 793769, hp := Block63232.hp793769, r := 324200, t := 6454, hrt := by decide, hc1 := Block63232.hc1793769, hpExp := Block63232.hpExp793769, ht := by decide },
  { original := ⟨63307, by norm_num⟩, p := 793787, hp := Block63232.hp793787, r := 431305, t := 738600, hrt := by decide, hc1 := Block63232.hc1793787, hpExp := Block63232.hpExp793787, ht := by decide },
  { original := ⟨63308, by norm_num⟩, p := 793787, hp := Block63232.hp793787, r := 471464, t := 530195, hrt := by decide, hc1 := Block63232.hc1793787, hpExp := Block63232.hpExp793787, ht := by decide },
  { original := ⟨63309, by norm_num⟩, p := 793787, hp := Block63232.hp793787, r := 707381, t := 318779, hrt := by decide, hc1 := Block63232.hc1793787, hpExp := Block63232.hpExp793787, ht := by decide },
  { original := ⟨63310, by norm_num⟩, p := 793789, hp := Block63232.hp793789, r := 97400, t := 728107, hrt := by decide, hc1 := Block63232.hc1793789, hpExp := Block63232.hpExp793789, ht := by decide },
  { original := ⟨63311, by norm_num⟩, p := 793813, hp := Block63232.hp793813, r := 356352, t := 169178, hrt := by decide, hc1 := Block63232.hc1793813, hpExp := Block63232.hpExp793813, ht := by decide },
  { original := ⟨63312, by norm_num⟩, p := 793841, hp := Block63232.hp793841, r := 18180, t := 276076, hrt := by decide, hc1 := Block63232.hc1793841, hpExp := Block63232.hpExp793841, ht := by decide },
  { original := ⟨63313, by norm_num⟩, p := 793843, hp := Block63232.hp793843, r := 686426, t := 178143, hrt := by decide, hc1 := Block63232.hc1793843, hpExp := Block63232.hpExp793843, ht := by decide },
  { original := ⟨63314, by norm_num⟩, p := 793853, hp := Block63232.hp793853, r := 578073, t := 539725, hrt := by decide, hc1 := Block63232.hc1793853, hpExp := Block63232.hpExp793853, ht := by decide },
  { original := ⟨63315, by norm_num⟩, p := 793889, hp := Block63232.hp793889, r := 264530, t := 476406, hrt := by decide, hc1 := Block63232.hc1793889, hpExp := Block63232.hpExp793889, ht := by decide },
  { original := ⟨63316, by norm_num⟩, p := 793931, hp := Block63232.hp793931, r := 673235, t := 195326, hrt := by decide, hc1 := Block63232.hc1793931, hpExp := Block63232.hpExp793931, ht := by decide },
  { original := ⟨63317, by norm_num⟩, p := 793967, hp := Block63232.hp793967, r := 93029, t := 623993, hrt := by decide, hc1 := Block63232.hc1793967, hpExp := Block63232.hpExp793967, ht := by decide },
  { original := ⟨63318, by norm_num⟩, p := 793979, hp := Block63232.hp793979, r := 148903, t := 235743, hrt := by decide, hc1 := Block63232.hc1793979, hpExp := Block63232.hpExp793979, ht := by decide },
  { original := ⟨63319, by norm_num⟩, p := 793979, hp := Block63232.hp793979, r := 232449, t := 592834, hrt := by decide, hc1 := Block63232.hc1793979, hpExp := Block63232.hpExp793979, ht := by decide },
  { original := ⟨63320, by norm_num⟩, p := 793979, hp := Block63232.hp793979, r := 589488, t := 759381, hrt := by decide, hc1 := Block63232.hc1793979, hpExp := Block63232.hpExp793979, ht := by decide },
  { original := ⟨63321, by norm_num⟩, p := 793981, hp := Block63232.hp793981, r := 624486, t := 56586, hrt := by decide, hc1 := Block63232.hc1793981, hpExp := Block63232.hpExp793981, ht := by decide },
  { original := ⟨63322, by norm_num⟩, p := 794009, hp := Block63232.hp794009, r := 96813, t := 110724, hrt := by decide, hc1 := Block63232.hc1794009, hpExp := Block63232.hpExp794009, ht := by decide },
  { original := ⟨63323, by norm_num⟩, p := 794011, hp := Block63232.hp794011, r := 723134, t := 506856, hrt := by decide, hc1 := Block63232.hc1794011, hpExp := Block63232.hpExp794011, ht := by decide },
  { original := ⟨63324, by norm_num⟩, p := 794033, hp := Block63232.hp794033, r := 726544, t := 686846, hrt := by decide, hc1 := Block63232.hc1794033, hpExp := Block63232.hpExp794033, ht := by decide },
  { original := ⟨63325, by norm_num⟩, p := 794063, hp := Block63232.hp794063, r := 88631, t := 491810, hrt := by decide, hc1 := Block63232.hc1794063, hpExp := Block63232.hpExp794063, ht := by decide },
  { original := ⟨63326, by norm_num⟩, p := 794063, hp := Block63232.hp794063, r := 397154, t := 296585, hrt := by decide, hc1 := Block63232.hc1794063, hpExp := Block63232.hpExp794063, ht := by decide },
  { original := ⟨63327, by norm_num⟩, p := 794063, hp := Block63232.hp794063, r := 676383, t := 5668, hrt := by decide, hc1 := Block63232.hc1794063, hpExp := Block63232.hpExp794063, ht := by decide },
  { original := ⟨63328, by norm_num⟩, p := 794071, hp := Block63232.hp794071, r := 680119, t := 68142, hrt := by decide, hc1 := Block63232.hc1794071, hpExp := Block63232.hpExp794071, ht := by decide },
  { original := ⟨63329, by norm_num⟩, p := 794077, hp := Block63232.hp794077, r := 675946, t := 527711, hrt := by decide, hc1 := Block63232.hc1794077, hpExp := Block63232.hpExp794077, ht := by decide },
  { original := ⟨63330, by norm_num⟩, p := 794089, hp := Block63232.hp794089, r := 63273, t := 191430, hrt := by decide, hc1 := Block63232.hc1794089, hpExp := Block63232.hpExp794089, ht := by decide },
  { original := ⟨63331, by norm_num⟩, p := 794089, hp := Block63232.hp794089, r := 196875, t := 555954, hrt := by decide, hc1 := Block63232.hc1794089, hpExp := Block63232.hpExp794089, ht := by decide },
  { original := ⟨63332, by norm_num⟩, p := 794089, hp := Block63232.hp794089, r := 281091, t := 46705, hrt := by decide, hc1 := Block63232.hc1794089, hpExp := Block63232.hpExp794089, ht := by decide },
  { original := ⟨63333, by norm_num⟩, p := 794111, hp := Block63232.hp794111, r := 214561, t := 548804, hrt := by decide, hc1 := Block63232.hc1794111, hpExp := Block63232.hpExp794111, ht := by decide },
  { original := ⟨63334, by norm_num⟩, p := 794113, hp := Block63232.hp794113, r := 126509, t := 317124, hrt := by decide, hc1 := Block63232.hc1794113, hpExp := Block63232.hpExp794113, ht := by decide },
  { original := ⟨63335, by norm_num⟩, p := 794119, hp := Block63232.hp794119, r := 321661, t := 311562, hrt := by decide, hc1 := Block63232.hc1794119, hpExp := Block63232.hpExp794119, ht := by decide },
  { original := ⟨63336, by norm_num⟩, p := 794137, hp := Block63232.hp794137, r := 352648, t := 10130, hrt := by decide, hc1 := Block63232.hc1794137, hpExp := Block63232.hpExp794137, ht := by decide },
  { original := ⟨63337, by norm_num⟩, p := 794149, hp := Block63232.hp794149, r := 184250, t := 495451, hrt := by decide, hc1 := Block63232.hc1794149, hpExp := Block63232.hpExp794149, ht := by decide },
  { original := ⟨63338, by norm_num⟩, p := 794153, hp := Block63232.hp794153, r := 55628, t := 394106, hrt := by decide, hc1 := Block63232.hc1794153, hpExp := Block63232.hpExp794153, ht := by decide },
  { original := ⟨63339, by norm_num⟩, p := 794153, hp := Block63232.hp794153, r := 72246, t := 315082, hrt := by decide, hc1 := Block63232.hc1794153, hpExp := Block63232.hpExp794153, ht := by decide },
  { original := ⟨63340, by norm_num⟩, p := 794153, hp := Block63232.hp794153, r := 177377, t := 84965, hrt := by decide, hc1 := Block63232.hc1794153, hpExp := Block63232.hpExp794153, ht := by decide },
  { original := ⟨63341, by norm_num⟩, p := 794161, hp := Block63232.hp794161, r := 598500, t := 466476, hrt := by decide, hc1 := Block63232.hc1794161, hpExp := Block63232.hpExp794161, ht := by decide },
  { original := ⟨63342, by norm_num⟩, p := 794173, hp := Block63232.hp794173, r := 28692, t := 406318, hrt := by decide, hc1 := Block63232.hc1794173, hpExp := Block63232.hpExp794173, ht := by decide },
  { original := ⟨63343, by norm_num⟩, p := 794173, hp := Block63232.hp794173, r := 105592, t := 381918, hrt := by decide, hc1 := Block63232.hc1794173, hpExp := Block63232.hpExp794173, ht := by decide },
  { original := ⟨63344, by norm_num⟩, p := 794173, hp := Block63232.hp794173, r := 623313, t := 5937, hrt := by decide, hc1 := Block63232.hc1794173, hpExp := Block63232.hpExp794173, ht := by decide },
  { original := ⟨63345, by norm_num⟩, p := 794179, hp := Block63232.hp794179, r := 373301, t := 238776, hrt := by decide, hc1 := Block63232.hc1794179, hpExp := Block63232.hpExp794179, ht := by decide },
  { original := ⟨63346, by norm_num⟩, p := 794179, hp := Block63232.hp794179, r := 380340, t := 256766, hrt := by decide, hc1 := Block63232.hc1794179, hpExp := Block63232.hpExp794179, ht := by decide },
  { original := ⟨63347, by norm_num⟩, p := 794179, hp := Block63232.hp794179, r := 514989, t := 298637, hrt := by decide, hc1 := Block63232.hc1794179, hpExp := Block63232.hpExp794179, ht := by decide },
  { original := ⟨63348, by norm_num⟩, p := 794191, hp := Block63232.hp794191, r := 619785, t := 201643, hrt := by decide, hc1 := Block63232.hc1794191, hpExp := Block63232.hpExp794191, ht := by decide },
  { original := ⟨63349, by norm_num⟩, p := 794201, hp := Block63232.hp794201, r := 489045, t := 132602, hrt := by decide, hc1 := Block63232.hc1794201, hpExp := Block63232.hpExp794201, ht := by decide },
  { original := ⟨63350, by norm_num⟩, p := 794203, hp := Block63232.hp794203, r := 184140, t := 132215, hrt := by decide, hc1 := Block63232.hc1794203, hpExp := Block63232.hpExp794203, ht := by decide },
  { original := ⟨63351, by norm_num⟩, p := 794203, hp := Block63232.hp794203, r := 239557, t := 1441, hrt := by decide, hc1 := Block63232.hc1794203, hpExp := Block63232.hpExp794203, ht := by decide },
  { original := ⟨63352, by norm_num⟩, p := 794203, hp := Block63232.hp794203, r := 371256, t := 660547, hrt := by decide, hc1 := Block63232.hc1794203, hpExp := Block63232.hpExp794203, ht := by decide },
  { original := ⟨63353, by norm_num⟩, p := 794221, hp := Block63232.hp794221, r := 165108, t := 391059, hrt := by decide, hc1 := Block63232.hc1794221, hpExp := Block63232.hpExp794221, ht := by decide },
  { original := ⟨63354, by norm_num⟩, p := 794239, hp := Block63232.hp794239, r := 372324, t := 275851, hrt := by decide, hc1 := Block63232.hc1794239, hpExp := Block63232.hpExp794239, ht := by decide },
  { original := ⟨63355, by norm_num⟩, p := 794239, hp := Block63232.hp794239, r := 444304, t := 749509, hrt := by decide, hc1 := Block63232.hc1794239, hpExp := Block63232.hpExp794239, ht := by decide },
  { original := ⟨63356, by norm_num⟩, p := 794239, hp := Block63232.hp794239, r := 446279, t := 563118, hrt := by decide, hc1 := Block63232.hc1794239, hpExp := Block63232.hpExp794239, ht := by decide },
  { original := ⟨63357, by norm_num⟩, p := 794249, hp := Block63232.hp794249, r := 28058, t := 493730, hrt := by decide, hc1 := Block63232.hc1794249, hpExp := Block63232.hpExp794249, ht := by decide },
  { original := ⟨63358, by norm_num⟩, p := 794249, hp := Block63232.hp794249, r := 165948, t := 298014, hrt := by decide, hc1 := Block63232.hc1794249, hpExp := Block63232.hpExp794249, ht := by decide },
  { original := ⟨63359, by norm_num⟩, p := 794249, hp := Block63232.hp794249, r := 370080, t := 2505, hrt := by decide, hc1 := Block63232.hc1794249, hpExp := Block63232.hpExp794249, ht := by decide },
  { original := ⟨63360, by norm_num⟩, p := 794327, hp := Block63232.hp794327, r := 24998, t := 87167, hrt := by decide, hc1 := Block63232.hc1794327, hpExp := Block63232.hpExp794327, ht := by decide },
  { original := ⟨63361, by norm_num⟩, p := 794327, hp := Block63232.hp794327, r := 159560, t := 753735, hrt := by decide, hc1 := Block63232.hc1794327, hpExp := Block63232.hpExp794327, ht := by decide },
  { original := ⟨63362, by norm_num⟩, p := 794327, hp := Block63232.hp794327, r := 687121, t := 747752, hrt := by decide, hc1 := Block63232.hc1794327, hpExp := Block63232.hpExp794327, ht := by decide },
  { original := ⟨63363, by norm_num⟩, p := 794341, hp := Block63232.hp794341, r := 184589, t := 94628, hrt := by decide, hc1 := Block63232.hc1794341, hpExp := Block63232.hpExp794341, ht := by decide },
  { original := ⟨63364, by norm_num⟩, p := 794363, hp := Block63232.hp794363, r := 708560, t := 433521, hrt := by decide, hc1 := Block63232.hc1794363, hpExp := Block63232.hpExp794363, ht := by decide },
  { original := ⟨63365, by norm_num⟩, p := 794383, hp := Block63232.hp794383, r := 679392, t := 174281, hrt := by decide, hc1 := Block63232.hc1794383, hpExp := Block63232.hpExp794383, ht := by decide },
  { original := ⟨63366, by norm_num⟩, p := 794389, hp := Block63232.hp794389, r := 788090, t := 601952, hrt := by decide, hc1 := Block63232.hc1794389, hpExp := Block63232.hpExp794389, ht := by decide },
  { original := ⟨63367, by norm_num⟩, p := 794407, hp := Block63232.hp794407, r := 307699, t := 651893, hrt := by decide, hc1 := Block63232.hc1794407, hpExp := Block63232.hpExp794407, ht := by decide },
  { original := ⟨63368, by norm_num⟩, p := 794407, hp := Block63232.hp794407, r := 347275, t := 246001, hrt := by decide, hc1 := Block63232.hc1794407, hpExp := Block63232.hpExp794407, ht := by decide },
  { original := ⟨63369, by norm_num⟩, p := 794407, hp := Block63232.hp794407, r := 377758, t := 690920, hrt := by decide, hc1 := Block63232.hc1794407, hpExp := Block63232.hpExp794407, ht := by decide },
  { original := ⟨63370, by norm_num⟩, p := 794413, hp := Block63232.hp794413, r := 387848, t := 356714, hrt := by decide, hc1 := Block63232.hc1794413, hpExp := Block63232.hpExp794413, ht := by decide },
  { original := ⟨63371, by norm_num⟩, p := 794449, hp := Block63232.hp794449, r := 736334, t := 269545, hrt := by decide, hc1 := Block63232.hc1794449, hpExp := Block63232.hpExp794449, ht := by decide },
  { original := ⟨63372, by norm_num⟩, p := 794471, hp := Block63232.hp794471, r := 470213, t := 295786, hrt := by decide, hc1 := Block63232.hc1794471, hpExp := Block63232.hpExp794471, ht := by decide },
  { original := ⟨63373, by norm_num⟩, p := 794471, hp := Block63232.hp794471, r := 547115, t := 90124, hrt := by decide, hc1 := Block63232.hc1794471, hpExp := Block63232.hpExp794471, ht := by decide },
  { original := ⟨63374, by norm_num⟩, p := 794471, hp := Block63232.hp794471, r := 583591, t := 408561, hrt := by decide, hc1 := Block63232.hc1794471, hpExp := Block63232.hpExp794471, ht := by decide },
  { original := ⟨63375, by norm_num⟩, p := 794477, hp := Block63232.hp794477, r := 26621, t := 307729, hrt := by decide, hc1 := Block63232.hc1794477, hpExp := Block63232.hpExp794477, ht := by decide },
  { original := ⟨63376, by norm_num⟩, p := 794477, hp := Block63232.hp794477, r := 544795, t := 551501, hrt := by decide, hc1 := Block63232.hc1794477, hpExp := Block63232.hpExp794477, ht := by decide },
  { original := ⟨63377, by norm_num⟩, p := 794477, hp := Block63232.hp794477, r := 724745, t := 729724, hrt := by decide, hc1 := Block63232.hc1794477, hpExp := Block63232.hpExp794477, ht := by decide },
  { original := ⟨63378, by norm_num⟩, p := 794483, hp := Block63232.hp794483, r := 416369, t := 463963, hrt := by decide, hc1 := Block63232.hc1794483, hpExp := Block63232.hpExp794483, ht := by decide },
  { original := ⟨63379, by norm_num⟩, p := 794491, hp := Block63232.hp794491, r := 625843, t := 555266, hrt := by decide, hc1 := Block63232.hc1794491, hpExp := Block63232.hpExp794491, ht := by decide },
  { original := ⟨63380, by norm_num⟩, p := 794509, hp := Block63232.hp794509, r := 736178, t := 365311, hrt := by decide, hc1 := Block63232.hc1794509, hpExp := Block63232.hpExp794509, ht := by decide },
  { original := ⟨63381, by norm_num⟩, p := 794531, hp := Block63232.hp794531, r := 11291, t := 460240, hrt := by decide, hc1 := Block63232.hc1794531, hpExp := Block63232.hpExp794531, ht := by decide },
  { original := ⟨63382, by norm_num⟩, p := 794531, hp := Block63232.hp794531, r := 56424, t := 281790, hrt := by decide, hc1 := Block63232.hc1794531, hpExp := Block63232.hpExp794531, ht := by decide },
  { original := ⟨63383, by norm_num⟩, p := 794531, hp := Block63232.hp794531, r := 686651, t := 52501, hrt := by decide, hc1 := Block63232.hc1794531, hpExp := Block63232.hpExp794531, ht := by decide },
  { original := ⟨63384, by norm_num⟩, p := 794537, hp := Block63232.hp794537, r := 267523, t := 253932, hrt := by decide, hc1 := Block63232.hc1794537, hpExp := Block63232.hpExp794537, ht := by decide },
  { original := ⟨63385, by norm_num⟩, p := 794543, hp := Block63232.hp794543, r := 780841, t := 279466, hrt := by decide, hc1 := Block63232.hc1794543, hpExp := Block63232.hpExp794543, ht := by decide },
  { original := ⟨63386, by norm_num⟩, p := 794551, hp := Block63232.hp794551, r := 1874, t := 567374, hrt := by decide, hc1 := Block63232.hc1794551, hpExp := Block63232.hpExp794551, ht := by decide },
  { original := ⟨63387, by norm_num⟩, p := 794551, hp := Block63232.hp794551, r := 726052, t := 618393, hrt := by decide, hc1 := Block63232.hc1794551, hpExp := Block63232.hpExp794551, ht := by decide },
  { original := ⟨63388, by norm_num⟩, p := 794551, hp := Block63232.hp794551, r := 773950, t := 403335, hrt := by decide, hc1 := Block63232.hc1794551, hpExp := Block63232.hpExp794551, ht := by decide },
  { original := ⟨63389, by norm_num⟩, p := 794557, hp := Block63232.hp794557, r := 87044, t := 250609, hrt := by decide, hc1 := Block63232.hc1794557, hpExp := Block63232.hpExp794557, ht := by decide },
  { original := ⟨63390, by norm_num⟩, p := 794557, hp := Block63232.hp794557, r := 122489, t := 473381, hrt := by decide, hc1 := Block63232.hc1794557, hpExp := Block63232.hpExp794557, ht := by decide },
  { original := ⟨63391, by norm_num⟩, p := 794557, hp := Block63232.hp794557, r := 735618, t := 70567, hrt := by decide, hc1 := Block63232.hc1794557, hpExp := Block63232.hpExp794557, ht := by decide },
  { original := ⟨63392, by norm_num⟩, p := 794569, hp := Block63232.hp794569, r := 751968, t := 658603, hrt := by decide, hc1 := Block63232.hc1794569, hpExp := Block63232.hpExp794569, ht := by decide },
  { original := ⟨63393, by norm_num⟩, p := 794579, hp := Block63232.hp794579, r := 575214, t := 395889, hrt := by decide, hc1 := Block63232.hc1794579, hpExp := Block63232.hpExp794579, ht := by decide },
  { original := ⟨63394, by norm_num⟩, p := 794593, hp := Block63232.hp794593, r := 3702, t := 483277, hrt := by decide, hc1 := Block63232.hc1794593, hpExp := Block63232.hpExp794593, ht := by decide },
  { original := ⟨63395, by norm_num⟩, p := 794593, hp := Block63232.hp794593, r := 721919, t := 552335, hrt := by decide, hc1 := Block63232.hc1794593, hpExp := Block63232.hpExp794593, ht := by decide },
  { original := ⟨63396, by norm_num⟩, p := 794593, hp := Block63232.hp794593, r := 791979, t := 553574, hrt := by decide, hc1 := Block63232.hc1794593, hpExp := Block63232.hpExp794593, ht := by decide },
  { original := ⟨63397, by norm_num⟩, p := 794653, hp := Block63232.hp794653, r := 337213, t := 616915, hrt := by decide, hc1 := Block63232.hc1794653, hpExp := Block63232.hpExp794653, ht := by decide },
  { original := ⟨63398, by norm_num⟩, p := 794659, hp := Block63232.hp794659, r := 449970, t := 604775, hrt := by decide, hc1 := Block63232.hc1794659, hpExp := Block63232.hpExp794659, ht := by decide },
  { original := ⟨63399, by norm_num⟩, p := 794669, hp := Block63232.hp794669, r := 318498, t := 768907, hrt := by decide, hc1 := Block63232.hc1794669, hpExp := Block63232.hpExp794669, ht := by decide },
  { original := ⟨63400, by norm_num⟩, p := 794693, hp := Block63232.hp794693, r := 672683, t := 630410, hrt := by decide, hc1 := Block63232.hc1794693, hpExp := Block63232.hpExp794693, ht := by decide },
  { original := ⟨63401, by norm_num⟩, p := 794711, hp := Block63232.hp794711, r := 73879, t := 585109, hrt := by decide, hc1 := Block63232.hc1794711, hpExp := Block63232.hpExp794711, ht := by decide },
  { original := ⟨63402, by norm_num⟩, p := 794741, hp := Block63232.hp794741, r := 379793, t := 420263, hrt := by decide, hc1 := Block63232.hc1794741, hpExp := Block63232.hpExp794741, ht := by decide },
  { original := ⟨63403, by norm_num⟩, p := 794743, hp := Block63232.hp794743, r := 276788, t := 84224, hrt := by decide, hc1 := Block63232.hc1794743, hpExp := Block63232.hpExp794743, ht := by decide },
  { original := ⟨63404, by norm_num⟩, p := 794749, hp := Block63232.hp794749, r := 267942, t := 617623, hrt := by decide, hc1 := Block63232.hc1794749, hpExp := Block63232.hpExp794749, ht := by decide },
  { original := ⟨63405, by norm_num⟩, p := 794831, hp := Block63232.hp794831, r := 175624, t := 466979, hrt := by decide, hc1 := Block63232.hc1794831, hpExp := Block63232.hpExp794831, ht := by decide },
  { original := ⟨63406, by norm_num⟩, p := 794831, hp := Block63232.hp794831, r := 430963, t := 636341, hrt := by decide, hc1 := Block63232.hc1794831, hpExp := Block63232.hpExp794831, ht := by decide },
  { original := ⟨63407, by norm_num⟩, p := 794831, hp := Block63232.hp794831, r := 585506, t := 486342, hrt := by decide, hc1 := Block63232.hc1794831, hpExp := Block63232.hpExp794831, ht := by decide },
  { original := ⟨63408, by norm_num⟩, p := 794879, hp := Block63232.hp794879, r := 149496, t := 368310, hrt := by decide, hc1 := Block63232.hc1794879, hpExp := Block63232.hpExp794879, ht := by decide },
  { original := ⟨63409, by norm_num⟩, p := 794879, hp := Block63232.hp794879, r := 558879, t := 500506, hrt := by decide, hc1 := Block63232.hc1794879, hpExp := Block63232.hpExp794879, ht := by decide },
  { original := ⟨63410, by norm_num⟩, p := 794879, hp := Block63232.hp794879, r := 689083, t := 720942, hrt := by decide, hc1 := Block63232.hc1794879, hpExp := Block63232.hpExp794879, ht := by decide },
  { original := ⟨63411, by norm_num⟩, p := 794887, hp := Block63232.hp794887, r := 418749, t := 521678, hrt := by decide, hc1 := Block63232.hc1794887, hpExp := Block63232.hpExp794887, ht := by decide },
  { original := ⟨63412, by norm_num⟩, p := 794921, hp := Block63232.hp794921, r := 189323, t := 113460, hrt := by decide, hc1 := Block63232.hc1794921, hpExp := Block63232.hpExp794921, ht := by decide },
  { original := ⟨63413, by norm_num⟩, p := 794923, hp := Block63232.hp794923, r := 488409, t := 333228, hrt := by decide, hc1 := Block63232.hc1794923, hpExp := Block63232.hpExp794923, ht := by decide },
  { original := ⟨63414, by norm_num⟩, p := 794953, hp := Block63232.hp794953, r := 88453, t := 444972, hrt := by decide, hc1 := Block63232.hc1794953, hpExp := Block63232.hpExp794953, ht := by decide },
  { original := ⟨63415, by norm_num⟩, p := 794957, hp := Block63232.hp794957, r := 507965, t := 272981, hrt := by decide, hc1 := Block63232.hc1794957, hpExp := Block63232.hpExp794957, ht := by decide },
  { original := ⟨63416, by norm_num⟩, p := 794993, hp := Block63232.hp794993, r := 211806, t := 729633, hrt := by decide, hc1 := Block63232.hc1794993, hpExp := Block63232.hpExp794993, ht := by decide },
  { original := ⟨63417, by norm_num⟩, p := 794999, hp := Block63232.hp794999, r := 704619, t := 702622, hrt := by decide, hc1 := Block63232.hc1794999, hpExp := Block63232.hpExp794999, ht := by decide },
  { original := ⟨63418, by norm_num⟩, p := 795007, hp := Block63232.hp795007, r := 132721, t := 673119, hrt := by decide, hc1 := Block63232.hc1795007, hpExp := Block63232.hpExp795007, ht := by decide },
  { original := ⟨63419, by norm_num⟩, p := 795007, hp := Block63232.hp795007, r := 255302, t := 459674, hrt := by decide, hc1 := Block63232.hc1795007, hpExp := Block63232.hpExp795007, ht := by decide },
  { original := ⟨63420, by norm_num⟩, p := 795007, hp := Block63232.hp795007, r := 493006, t := 457221, hrt := by decide, hc1 := Block63232.hc1795007, hpExp := Block63232.hpExp795007, ht := by decide },
  { original := ⟨63421, by norm_num⟩, p := 795023, hp := Block63232.hp795023, r := 106448, t := 668345, hrt := by decide, hc1 := Block63232.hc1795023, hpExp := Block63232.hpExp795023, ht := by decide },
  { original := ⟨63422, by norm_num⟩, p := 795077, hp := Block63232.hp795077, r := 350898, t := 44343, hrt := by decide, hc1 := Block63232.hc1795077, hpExp := Block63232.hpExp795077, ht := by decide },
  { original := ⟨63423, by norm_num⟩, p := 795079, hp := Block63232.hp795079, r := 148006, t := 183552, hrt := by decide, hc1 := Block63232.hc1795079, hpExp := Block63232.hpExp795079, ht := by decide },
  { original := ⟨63424, by norm_num⟩, p := 795079, hp := Block63232.hp795079, r := 631235, t := 366607, hrt := by decide, hc1 := Block63232.hc1795079, hpExp := Block63232.hpExp795079, ht := by decide },
  { original := ⟨63425, by norm_num⟩, p := 795079, hp := Block63232.hp795079, r := 715730, t := 244920, hrt := by decide, hc1 := Block63232.hc1795079, hpExp := Block63232.hpExp795079, ht := by decide },
  { original := ⟨63426, by norm_num⟩, p := 795083, hp := Block63232.hp795083, r := 438660, t := 22113, hrt := by decide, hc1 := Block63232.hc1795083, hpExp := Block63232.hpExp795083, ht := by decide },
  { original := ⟨63427, by norm_num⟩, p := 795097, hp := Block63232.hp795097, r := 353165, t := 79059, hrt := by decide, hc1 := Block63232.hc1795097, hpExp := Block63232.hpExp795097, ht := by decide },
  { original := ⟨63428, by norm_num⟩, p := 795103, hp := Block63232.hp795103, r := 287522, t := 781780, hrt := by decide, hc1 := Block63232.hc1795103, hpExp := Block63232.hpExp795103, ht := by decide },
  { original := ⟨63429, by norm_num⟩, p := 795127, hp := Block63232.hp795127, r := 415454, t := 439297, hrt := by decide, hc1 := Block63232.hc1795127, hpExp := Block63232.hpExp795127, ht := by decide },
  { original := ⟨63430, by norm_num⟩, p := 795161, hp := Block63232.hp795161, r := 95136, t := 65557, hrt := by decide, hc1 := Block63232.hc1795161, hpExp := Block63232.hpExp795161, ht := by decide },
  { original := ⟨63431, by norm_num⟩, p := 795187, hp := Block63232.hp795187, r := 299623, t := 545939, hrt := by decide, hc1 := Block63232.hc1795187, hpExp := Block63232.hpExp795187, ht := by decide },
  { original := ⟨63432, by norm_num⟩, p := 795187, hp := Block63232.hp795187, r := 409334, t := 112771, hrt := by decide, hc1 := Block63232.hc1795187, hpExp := Block63232.hpExp795187, ht := by decide },
  { original := ⟨63433, by norm_num⟩, p := 795187, hp := Block63232.hp795187, r := 660485, t := 136477, hrt := by decide, hc1 := Block63232.hc1795187, hpExp := Block63232.hpExp795187, ht := by decide },
  { original := ⟨63434, by norm_num⟩, p := 795203, hp := Block63232.hp795203, r := 97453, t := 317053, hrt := by decide, hc1 := Block63232.hc1795203, hpExp := Block63232.hpExp795203, ht := by decide },
  { original := ⟨63435, by norm_num⟩, p := 795203, hp := Block63232.hp795203, r := 534536, t := 303778, hrt := by decide, hc1 := Block63232.hc1795203, hpExp := Block63232.hpExp795203, ht := by decide },
  { original := ⟨63436, by norm_num⟩, p := 795203, hp := Block63232.hp795203, r := 637086, t := 174372, hrt := by decide, hc1 := Block63232.hc1795203, hpExp := Block63232.hpExp795203, ht := by decide },
  { original := ⟨63437, by norm_num⟩, p := 795217, hp := Block63232.hp795217, r := 204580, t := 215239, hrt := by decide, hc1 := Block63232.hc1795217, hpExp := Block63232.hpExp795217, ht := by decide },
  { original := ⟨63438, by norm_num⟩, p := 795217, hp := Block63232.hp795217, r := 295977, t := 287862, hrt := by decide, hc1 := Block63232.hc1795217, hpExp := Block63232.hpExp795217, ht := by decide },
  { original := ⟨63439, by norm_num⟩, p := 795217, hp := Block63232.hp795217, r := 549719, t := 292116, hrt := by decide, hc1 := Block63232.hc1795217, hpExp := Block63232.hpExp795217, ht := by decide },
  { original := ⟨63440, by norm_num⟩, p := 795233, hp := Block63232.hp795233, r := 581030, t := 169368, hrt := by decide, hc1 := Block63232.hc1795233, hpExp := Block63232.hpExp795233, ht := by decide },
  { original := ⟨63441, by norm_num⟩, p := 795239, hp := Block63232.hp795239, r := 392739, t := 344532, hrt := by decide, hc1 := Block63232.hc1795239, hpExp := Block63232.hpExp795239, ht := by decide },
  { original := ⟨63442, by norm_num⟩, p := 795251, hp := Block63232.hp795251, r := 632343, t := 57665, hrt := by decide, hc1 := Block63232.hc1795251, hpExp := Block63232.hpExp795251, ht := by decide },
  { original := ⟨63443, by norm_num⟩, p := 795253, hp := Block63232.hp795253, r := 447754, t := 448473, hrt := by decide, hc1 := Block63232.hc1795253, hpExp := Block63232.hpExp795253, ht := by decide },
  { original := ⟨63444, by norm_num⟩, p := 795299, hp := Block63232.hp795299, r := 247853, t := 410286, hrt := by decide, hc1 := Block63232.hc1795299, hpExp := Block63232.hpExp795299, ht := by decide },
  { original := ⟨63445, by norm_num⟩, p := 795299, hp := Block63232.hp795299, r := 690948, t := 234594, hrt := by decide, hc1 := Block63232.hc1795299, hpExp := Block63232.hpExp795299, ht := by decide },
  { original := ⟨63446, by norm_num⟩, p := 795299, hp := Block63232.hp795299, r := 700085, t := 150419, hrt := by decide, hc1 := Block63232.hc1795299, hpExp := Block63232.hpExp795299, ht := by decide },
  { original := ⟨63447, by norm_num⟩, p := 795323, hp := Block63232.hp795323, r := 57193, t := 398757, hrt := by decide, hc1 := Block63232.hc1795323, hpExp := Block63232.hpExp795323, ht := by decide },
  { original := ⟨63448, by norm_num⟩, p := 795329, hp := Block63232.hp795329, r := 67936, t := 27941, hrt := by decide, hc1 := Block63232.hc1795329, hpExp := Block63232.hpExp795329, ht := by decide },
  { original := ⟨63449, by norm_num⟩, p := 795337, hp := Block63232.hp795337, r := 168416, t := 226114, hrt := by decide, hc1 := Block63232.hc1795337, hpExp := Block63232.hpExp795337, ht := by decide },
  { original := ⟨63450, by norm_num⟩, p := 795343, hp := Block63232.hp795343, r := 624857, t := 597961, hrt := by decide, hc1 := Block63232.hc1795343, hpExp := Block63232.hpExp795343, ht := by decide },
  { original := ⟨63451, by norm_num⟩, p := 795349, hp := Block63232.hp795349, r := 390771, t := 63390, hrt := by decide, hc1 := Block63232.hc1795349, hpExp := Block63232.hpExp795349, ht := by decide },
  { original := ⟨63452, by norm_num⟩, p := 795449, hp := Block63232.hp795449, r := 335724, t := 591882, hrt := by decide, hc1 := Block63232.hc1795449, hpExp := Block63232.hpExp795449, ht := by decide },
  { original := ⟨63453, by norm_num⟩, p := 795461, hp := Block63232.hp795461, r := 253655, t := 160192, hrt := by decide, hc1 := Block63232.hc1795461, hpExp := Block63232.hpExp795461, ht := by decide },
  { original := ⟨63454, by norm_num⟩, p := 795467, hp := Block63232.hp795467, r := 34619, t := 550024, hrt := by decide, hc1 := Block63232.hc1795467, hpExp := Block63232.hpExp795467, ht := by decide },
  { original := ⟨63455, by norm_num⟩, p := 795479, hp := Block63232.hp795479, r := 532135, t := 194736, hrt := by decide, hc1 := Block63232.hc1795479, hpExp := Block63232.hpExp795479, ht := by decide },
  { original := ⟨63456, by norm_num⟩, p := 795503, hp := Block63232.hp795503, r := 700635, t := 31864, hrt := by decide, hc1 := Block63232.hc1795503, hpExp := Block63232.hpExp795503, ht := by decide },
  { original := ⟨63457, by norm_num⟩, p := 795517, hp := Block63232.hp795517, r := 409664, t := 667759, hrt := by decide, hc1 := Block63232.hc1795517, hpExp := Block63232.hpExp795517, ht := by decide },
  { original := ⟨63458, by norm_num⟩, p := 795527, hp := Block63232.hp795527, r := 210630, t := 35313, hrt := by decide, hc1 := Block63232.hc1795527, hpExp := Block63232.hpExp795527, ht := by decide },
  { original := ⟨63459, by norm_num⟩, p := 795527, hp := Block63232.hp795527, r := 236602, t := 233203, hrt := by decide, hc1 := Block63232.hc1795527, hpExp := Block63232.hpExp795527, ht := by decide },
  { original := ⟨63460, by norm_num⟩, p := 795527, hp := Block63232.hp795527, r := 503228, t := 527011, hrt := by decide, hc1 := Block63232.hc1795527, hpExp := Block63232.hpExp795527, ht := by decide },
  { original := ⟨63461, by norm_num⟩, p := 795539, hp := Block63232.hp795539, r := 382144, t := 29307, hrt := by decide, hc1 := Block63232.hc1795539, hpExp := Block63232.hpExp795539, ht := by decide },
  { original := ⟨63462, by norm_num⟩, p := 795551, hp := Block63232.hp795551, r := 470874, t := 269429, hrt := by decide, hc1 := Block63232.hc1795551, hpExp := Block63232.hpExp795551, ht := by decide },
  { original := ⟨63463, by norm_num⟩, p := 795581, hp := Block63232.hp795581, r := 452000, t := 20031, hrt := by decide, hc1 := Block63232.hc1795581, hpExp := Block63232.hpExp795581, ht := by decide },
  { original := ⟨63464, by norm_num⟩, p := 795581, hp := Block63232.hp795581, r := 538510, t := 19867, hrt := by decide, hc1 := Block63232.hc1795581, hpExp := Block63232.hpExp795581, ht := by decide },
  { original := ⟨63465, by norm_num⟩, p := 795581, hp := Block63232.hp795581, r := 639098, t := 755683, hrt := by decide, hc1 := Block63232.hc1795581, hpExp := Block63232.hpExp795581, ht := by decide },
  { original := ⟨63466, by norm_num⟩, p := 795589, hp := Block63232.hp795589, r := 194042, t := 453135, hrt := by decide, hc1 := Block63232.hc1795589, hpExp := Block63232.hpExp795589, ht := by decide },
  { original := ⟨63467, by norm_num⟩, p := 795601, hp := Block63232.hp795601, r := 69049, t := 295813, hrt := by decide, hc1 := Block63232.hc1795601, hpExp := Block63232.hpExp795601, ht := by decide },
  { original := ⟨63468, by norm_num⟩, p := 795601, hp := Block63232.hp795601, r := 588755, t := 266965, hrt := by decide, hc1 := Block63232.hc1795601, hpExp := Block63232.hpExp795601, ht := by decide },
  { original := ⟨63469, by norm_num⟩, p := 795601, hp := Block63232.hp795601, r := 643979, t := 232823, hrt := by decide, hc1 := Block63232.hc1795601, hpExp := Block63232.hpExp795601, ht := by decide },
  { original := ⟨63470, by norm_num⟩, p := 795643, hp := Block63232.hp795643, r := 340121, t := 31311, hrt := by decide, hc1 := Block63232.hc1795643, hpExp := Block63232.hpExp795643, ht := by decide },
  { original := ⟨63471, by norm_num⟩, p := 795647, hp := Block63232.hp795647, r := 11698, t := 276973, hrt := by decide, hc1 := Block63232.hc1795647, hpExp := Block63232.hpExp795647, ht := by decide },
  { original := ⟨63472, by norm_num⟩, p := 795647, hp := Block63232.hp795647, r := 371255, t := 764470, hrt := by decide, hc1 := Block63232.hc1795647, hpExp := Block63232.hpExp795647, ht := by decide },
  { original := ⟨63473, by norm_num⟩, p := 795647, hp := Block63232.hp795647, r := 615122, t := 549851, hrt := by decide, hc1 := Block63232.hc1795647, hpExp := Block63232.hpExp795647, ht := by decide },
  { original := ⟨63474, by norm_num⟩, p := 795659, hp := Block63232.hp795659, r := 699814, t := 452501, hrt := by decide, hc1 := Block63232.hc1795659, hpExp := Block63232.hpExp795659, ht := by decide },
  { original := ⟨63475, by norm_num⟩, p := 795661, hp := Block63232.hp795661, r := 701919, t := 747035, hrt := by decide, hc1 := Block63232.hc1795661, hpExp := Block63232.hpExp795661, ht := by decide },
  { original := ⟨63476, by norm_num⟩, p := 795667, hp := Block63232.hp795667, r := 29633, t := 725928, hrt := by decide, hc1 := Block63232.hc1795667, hpExp := Block63232.hpExp795667, ht := by decide },
  { original := ⟨63477, by norm_num⟩, p := 795679, hp := Block63232.hp795679, r := 478827, t := 78868, hrt := by decide, hc1 := Block63232.hc1795679, hpExp := Block63232.hpExp795679, ht := by decide },
  { original := ⟨63478, by norm_num⟩, p := 795703, hp := Block63232.hp795703, r := 454031, t := 105068, hrt := by decide, hc1 := Block63232.hc1795703, hpExp := Block63232.hpExp795703, ht := by decide },
  { original := ⟨63479, by norm_num⟩, p := 795703, hp := Block63232.hp795703, r := 650725, t := 563235, hrt := by decide, hc1 := Block63232.hc1795703, hpExp := Block63232.hpExp795703, ht := by decide },
  { original := ⟨63480, by norm_num⟩, p := 795703, hp := Block63232.hp795703, r := 758812, t := 127400, hrt := by decide, hc1 := Block63232.hc1795703, hpExp := Block63232.hpExp795703, ht := by decide },
  { original := ⟨63481, by norm_num⟩, p := 795709, hp := Block63232.hp795709, r := 519087, t := 216878, hrt := by decide, hc1 := Block63232.hc1795709, hpExp := Block63232.hpExp795709, ht := by decide },
  { original := ⟨63482, by norm_num⟩, p := 795713, hp := Block63232.hp795713, r := 124100, t := 37944, hrt := by decide, hc1 := Block63232.hc1795713, hpExp := Block63232.hpExp795713, ht := by decide },
  { original := ⟨63483, by norm_num⟩, p := 795761, hp := Block63232.hp795761, r := 32079, t := 535401, hrt := by decide, hc1 := Block63232.hc1795761, hpExp := Block63232.hpExp795761, ht := by decide },
  { original := ⟨63484, by norm_num⟩, p := 795763, hp := Block63232.hp795763, r := 143411, t := 453881, hrt := by decide, hc1 := Block63232.hc1795763, hpExp := Block63232.hpExp795763, ht := by decide },
  { original := ⟨63485, by norm_num⟩, p := 795763, hp := Block63232.hp795763, r := 304173, t := 462390, hrt := by decide, hc1 := Block63232.hc1795763, hpExp := Block63232.hpExp795763, ht := by decide },
  { original := ⟨63486, by norm_num⟩, p := 795763, hp := Block63232.hp795763, r := 465169, t := 675255, hrt := by decide, hc1 := Block63232.hc1795763, hpExp := Block63232.hpExp795763, ht := by decide },
  { original := ⟨63487, by norm_num⟩, p := 795791, hp := Block63232.hp795791, r := 118125, t := 318564, hrt := by decide, hc1 := Block63232.hc1795791, hpExp := Block63232.hpExp795791, ht := by decide },
  { original := ⟨63488, by norm_num⟩, p := 795797, hp := Block63232.hp795797, r := 397820, t := 24126, hrt := by decide, hc1 := Block63232.hc1795797, hpExp := Block63232.hpExp795797, ht := by decide },
  { original := ⟨63489, by norm_num⟩, p := 795799, hp := Block63232.hp795799, r := 210189, t := 237949, hrt := by decide, hc1 := Block63232.hc1795799, hpExp := Block63232.hpExp795799, ht := by decide },
  { original := ⟨63490, by norm_num⟩, p := 795803, hp := Block63232.hp795803, r := 13839, t := 602910, hrt := by decide, hc1 := Block63232.hc1795803, hpExp := Block63232.hpExp795803, ht := by decide },
  { original := ⟨63491, by norm_num⟩, p := 795803, hp := Block63232.hp795803, r := 158129, t := 313245, hrt := by decide, hc1 := Block63232.hc1795803, hpExp := Block63232.hpExp795803, ht := by decide },
  { original := ⟨63492, by norm_num⟩, p := 795803, hp := Block63232.hp795803, r := 225815, t := 675451, hrt := by decide, hc1 := Block63232.hc1795803, hpExp := Block63232.hpExp795803, ht := by decide },
  { original := ⟨63493, by norm_num⟩, p := 795827, hp := Block63232.hp795827, r := 789788, t := 679151, hrt := by decide, hc1 := Block63232.hc1795827, hpExp := Block63232.hpExp795827, ht := by decide },
  { original := ⟨63494, by norm_num⟩, p := 795829, hp := Block63232.hp795829, r := 411952, t := 425865, hrt := by decide, hc1 := Block63232.hc1795829, hpExp := Block63232.hpExp795829, ht := by decide },
  { original := ⟨63495, by norm_num⟩, p := 795877, hp := Block63232.hp795877, r := 417971, t := 303528, hrt := by decide, hc1 := Block63232.hc1795877, hpExp := Block63232.hpExp795877, ht := by decide },
  { original := ⟨63496, by norm_num⟩, p := 795913, hp := Block63232.hp795913, r := 175541, t := 210082, hrt := by decide, hc1 := Block63232.hc1795913, hpExp := Block63232.hpExp795913, ht := by decide },
  { original := ⟨63497, by norm_num⟩, p := 795913, hp := Block63232.hp795913, r := 278741, t := 780738, hrt := by decide, hc1 := Block63232.hc1795913, hpExp := Block63232.hpExp795913, ht := by decide },
  { original := ⟨63498, by norm_num⟩, p := 795913, hp := Block63232.hp795913, r := 346569, t := 601006, hrt := by decide, hc1 := Block63232.hc1795913, hpExp := Block63232.hpExp795913, ht := by decide },
  { original := ⟨63499, by norm_num⟩, p := 795937, hp := Block63232.hp795937, r := 624142, t := 345123, hrt := by decide, hc1 := Block63232.hc1795937, hpExp := Block63232.hpExp795937, ht := by decide },
  { original := ⟨63500, by norm_num⟩, p := 795941, hp := Block63232.hp795941, r := 587088, t := 290391, hrt := by decide, hc1 := Block63232.hc1795941, hpExp := Block63232.hpExp795941, ht := by decide },
  { original := ⟨63501, by norm_num⟩, p := 795941, hp := Block63232.hp795941, r := 598801, t := 184924, hrt := by decide, hc1 := Block63232.hc1795941, hpExp := Block63232.hpExp795941, ht := by decide },
  { original := ⟨63502, by norm_num⟩, p := 795941, hp := Block63232.hp795941, r := 634475, t := 320626, hrt := by decide, hc1 := Block63232.hc1795941, hpExp := Block63232.hpExp795941, ht := by decide },
  { original := ⟨63503, by norm_num⟩, p := 795943, hp := Block63232.hp795943, r := 699721, t := 139211, hrt := by decide, hc1 := Block63232.hc1795943, hpExp := Block63232.hpExp795943, ht := by decide },
  { original := ⟨63504, by norm_num⟩, p := 795947, hp := Block63232.hp795947, r := 417562, t := 180854, hrt := by decide, hc1 := Block63232.hc1795947, hpExp := Block63232.hpExp795947, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime63232 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert63232 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert63232_original : CertSeq 63232 cert63232 := by intro i; fin_cases i <;> rfl

theorem cert63232_rawRoot (i : Fin 256) : rawEval (cert63232 i).p (cert63232 i).r = 0 := by
  exact cert_rawRoot (cert63232 i)

@[simp] theorem prime63232_absNorm (i : Fin 256) :
    (prime63232 i).asIdeal.absNorm = (cert63232 i).p := by
  simp [prime63232]

@[simp] theorem prime63232_inertiaDeg (i : Fin 256) :
    (prime63232 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime63232]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert63232_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert63232_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime63232_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime63232_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
