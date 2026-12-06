import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block50944
theorem hp626623 : Nat.Prime 626623 := by norm_num
theorem hc1626623 : (K28Cubic.c1 : ZMod 626623) ≠ 0 := by decide
theorem hpExp626623 : ¬ 626623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 626623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp626627 : Nat.Prime 626627 := by norm_num
theorem hc1626627 : (K28Cubic.c1 : ZMod 626627) ≠ 0 := by decide
theorem hpExp626627 : ¬ 626627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 626627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp626629 : Nat.Prime 626629 := by norm_num
theorem hc1626629 : (K28Cubic.c1 : ZMod 626629) ≠ 0 := by decide
theorem hpExp626629 : ¬ 626629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 626629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp626663 : Nat.Prime 626663 := by norm_num
theorem hc1626663 : (K28Cubic.c1 : ZMod 626663) ≠ 0 := by decide
theorem hpExp626663 : ¬ 626663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 626663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp626683 : Nat.Prime 626683 := by norm_num
theorem hc1626683 : (K28Cubic.c1 : ZMod 626683) ≠ 0 := by decide
theorem hpExp626683 : ¬ 626683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 626683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp626693 : Nat.Prime 626693 := by norm_num
theorem hc1626693 : (K28Cubic.c1 : ZMod 626693) ≠ 0 := by decide
theorem hpExp626693 : ¬ 626693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 626693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp626701 : Nat.Prime 626701 := by norm_num
theorem hc1626701 : (K28Cubic.c1 : ZMod 626701) ≠ 0 := by decide
theorem hpExp626701 : ¬ 626701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 626701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp626711 : Nat.Prime 626711 := by norm_num
theorem hc1626711 : (K28Cubic.c1 : ZMod 626711) ≠ 0 := by decide
theorem hpExp626711 : ¬ 626711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 626711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp626713 : Nat.Prime 626713 := by norm_num
theorem hc1626713 : (K28Cubic.c1 : ZMod 626713) ≠ 0 := by decide
theorem hpExp626713 : ¬ 626713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 626713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp626723 : Nat.Prime 626723 := by norm_num
theorem hc1626723 : (K28Cubic.c1 : ZMod 626723) ≠ 0 := by decide
theorem hpExp626723 : ¬ 626723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 626723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp626741 : Nat.Prime 626741 := by norm_num
theorem hc1626741 : (K28Cubic.c1 : ZMod 626741) ≠ 0 := by decide
theorem hpExp626741 : ¬ 626741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 626741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp626749 : Nat.Prime 626749 := by norm_num
theorem hc1626749 : (K28Cubic.c1 : ZMod 626749) ≠ 0 := by decide
theorem hpExp626749 : ¬ 626749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 626749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp626761 : Nat.Prime 626761 := by norm_num
theorem hc1626761 : (K28Cubic.c1 : ZMod 626761) ≠ 0 := by decide
theorem hpExp626761 : ¬ 626761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 626761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp626809 : Nat.Prime 626809 := by norm_num
theorem hc1626809 : (K28Cubic.c1 : ZMod 626809) ≠ 0 := by decide
theorem hpExp626809 : ¬ 626809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 626809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp626833 : Nat.Prime 626833 := by norm_num
theorem hc1626833 : (K28Cubic.c1 : ZMod 626833) ≠ 0 := by decide
theorem hpExp626833 : ¬ 626833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 626833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp626837 : Nat.Prime 626837 := by norm_num
theorem hc1626837 : (K28Cubic.c1 : ZMod 626837) ≠ 0 := by decide
theorem hpExp626837 : ¬ 626837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 626837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp626921 : Nat.Prime 626921 := by norm_num
theorem hc1626921 : (K28Cubic.c1 : ZMod 626921) ≠ 0 := by decide
theorem hpExp626921 : ¬ 626921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 626921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp626963 : Nat.Prime 626963 := by norm_num
theorem hc1626963 : (K28Cubic.c1 : ZMod 626963) ≠ 0 := by decide
theorem hpExp626963 : ¬ 626963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 626963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp626987 : Nat.Prime 626987 := by norm_num
theorem hc1626987 : (K28Cubic.c1 : ZMod 626987) ≠ 0 := by decide
theorem hpExp626987 : ¬ 626987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 626987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp627017 : Nat.Prime 627017 := by norm_num
theorem hc1627017 : (K28Cubic.c1 : ZMod 627017) ≠ 0 := by decide
theorem hpExp627017 : ¬ 627017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 627017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp627041 : Nat.Prime 627041 := by norm_num
theorem hc1627041 : (K28Cubic.c1 : ZMod 627041) ≠ 0 := by decide
theorem hpExp627041 : ¬ 627041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 627041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp627059 : Nat.Prime 627059 := by norm_num
theorem hc1627059 : (K28Cubic.c1 : ZMod 627059) ≠ 0 := by decide
theorem hpExp627059 : ¬ 627059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 627059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp627073 : Nat.Prime 627073 := by norm_num
theorem hc1627073 : (K28Cubic.c1 : ZMod 627073) ≠ 0 := by decide
theorem hpExp627073 : ¬ 627073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 627073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp627083 : Nat.Prime 627083 := by norm_num
theorem hc1627083 : (K28Cubic.c1 : ZMod 627083) ≠ 0 := by decide
theorem hpExp627083 : ¬ 627083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 627083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp627089 : Nat.Prime 627089 := by norm_num
theorem hc1627089 : (K28Cubic.c1 : ZMod 627089) ≠ 0 := by decide
theorem hpExp627089 : ¬ 627089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 627089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp627091 : Nat.Prime 627091 := by norm_num
theorem hc1627091 : (K28Cubic.c1 : ZMod 627091) ≠ 0 := by decide
theorem hpExp627091 : ¬ 627091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 627091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp627101 : Nat.Prime 627101 := by norm_num
theorem hc1627101 : (K28Cubic.c1 : ZMod 627101) ≠ 0 := by decide
theorem hpExp627101 : ¬ 627101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 627101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp627119 : Nat.Prime 627119 := by norm_num
theorem hc1627119 : (K28Cubic.c1 : ZMod 627119) ≠ 0 := by decide
theorem hpExp627119 : ¬ 627119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 627119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp627131 : Nat.Prime 627131 := by norm_num
theorem hc1627131 : (K28Cubic.c1 : ZMod 627131) ≠ 0 := by decide
theorem hpExp627131 : ¬ 627131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 627131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp627139 : Nat.Prime 627139 := by norm_num
theorem hc1627139 : (K28Cubic.c1 : ZMod 627139) ≠ 0 := by decide
theorem hpExp627139 : ¬ 627139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 627139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp627197 : Nat.Prime 627197 := by norm_num
theorem hc1627197 : (K28Cubic.c1 : ZMod 627197) ≠ 0 := by decide
theorem hpExp627197 : ¬ 627197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 627197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp627217 : Nat.Prime 627217 := by norm_num
theorem hc1627217 : (K28Cubic.c1 : ZMod 627217) ≠ 0 := by decide
theorem hpExp627217 : ¬ 627217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 627217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp627227 : Nat.Prime 627227 := by norm_num
theorem hc1627227 : (K28Cubic.c1 : ZMod 627227) ≠ 0 := by decide
theorem hpExp627227 : ¬ 627227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 627227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp627251 : Nat.Prime 627251 := by norm_num
theorem hc1627251 : (K28Cubic.c1 : ZMod 627251) ≠ 0 := by decide
theorem hpExp627251 : ¬ 627251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 627251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp627257 : Nat.Prime 627257 := by norm_num
theorem hc1627257 : (K28Cubic.c1 : ZMod 627257) ≠ 0 := by decide
theorem hpExp627257 : ¬ 627257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 627257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp627269 : Nat.Prime 627269 := by norm_num
theorem hc1627269 : (K28Cubic.c1 : ZMod 627269) ≠ 0 := by decide
theorem hpExp627269 : ¬ 627269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 627269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp627271 : Nat.Prime 627271 := by norm_num
theorem hc1627271 : (K28Cubic.c1 : ZMod 627271) ≠ 0 := by decide
theorem hpExp627271 : ¬ 627271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 627271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp627301 : Nat.Prime 627301 := by norm_num
theorem hc1627301 : (K28Cubic.c1 : ZMod 627301) ≠ 0 := by decide
theorem hpExp627301 : ¬ 627301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 627301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp627377 : Nat.Prime 627377 := by norm_num
theorem hc1627377 : (K28Cubic.c1 : ZMod 627377) ≠ 0 := by decide
theorem hpExp627377 : ¬ 627377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 627377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp627379 : Nat.Prime 627379 := by norm_num
theorem hc1627379 : (K28Cubic.c1 : ZMod 627379) ≠ 0 := by decide
theorem hpExp627379 : ¬ 627379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 627379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp627383 : Nat.Prime 627383 := by norm_num
theorem hc1627383 : (K28Cubic.c1 : ZMod 627383) ≠ 0 := by decide
theorem hpExp627383 : ¬ 627383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 627383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp627433 : Nat.Prime 627433 := by norm_num
theorem hc1627433 : (K28Cubic.c1 : ZMod 627433) ≠ 0 := by decide
theorem hpExp627433 : ¬ 627433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 627433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp627449 : Nat.Prime 627449 := by norm_num
theorem hc1627449 : (K28Cubic.c1 : ZMod 627449) ≠ 0 := by decide
theorem hpExp627449 : ¬ 627449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 627449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp627479 : Nat.Prime 627479 := by norm_num
theorem hc1627479 : (K28Cubic.c1 : ZMod 627479) ≠ 0 := by decide
theorem hpExp627479 : ¬ 627479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 627479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp627481 : Nat.Prime 627481 := by norm_num
theorem hc1627481 : (K28Cubic.c1 : ZMod 627481) ≠ 0 := by decide
theorem hpExp627481 : ¬ 627481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 627481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp627491 : Nat.Prime 627491 := by norm_num
theorem hc1627491 : (K28Cubic.c1 : ZMod 627491) ≠ 0 := by decide
theorem hpExp627491 : ¬ 627491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 627491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp627611 : Nat.Prime 627611 := by norm_num
theorem hc1627611 : (K28Cubic.c1 : ZMod 627611) ≠ 0 := by decide
theorem hpExp627611 : ¬ 627611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 627611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp627637 : Nat.Prime 627637 := by norm_num
theorem hc1627637 : (K28Cubic.c1 : ZMod 627637) ≠ 0 := by decide
theorem hpExp627637 : ¬ 627637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 627637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp627643 : Nat.Prime 627643 := by norm_num
theorem hc1627643 : (K28Cubic.c1 : ZMod 627643) ≠ 0 := by decide
theorem hpExp627643 : ¬ 627643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 627643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp627659 : Nat.Prime 627659 := by norm_num
theorem hc1627659 : (K28Cubic.c1 : ZMod 627659) ≠ 0 := by decide
theorem hpExp627659 : ¬ 627659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 627659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp627661 : Nat.Prime 627661 := by norm_num
theorem hc1627661 : (K28Cubic.c1 : ZMod 627661) ≠ 0 := by decide
theorem hpExp627661 : ¬ 627661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 627661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp627673 : Nat.Prime 627673 := by norm_num
theorem hc1627673 : (K28Cubic.c1 : ZMod 627673) ≠ 0 := by decide
theorem hpExp627673 : ¬ 627673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 627673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp627709 : Nat.Prime 627709 := by norm_num
theorem hc1627709 : (K28Cubic.c1 : ZMod 627709) ≠ 0 := by decide
theorem hpExp627709 : ¬ 627709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 627709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp627721 : Nat.Prime 627721 := by norm_num
theorem hc1627721 : (K28Cubic.c1 : ZMod 627721) ≠ 0 := by decide
theorem hpExp627721 : ¬ 627721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 627721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp627749 : Nat.Prime 627749 := by norm_num
theorem hc1627749 : (K28Cubic.c1 : ZMod 627749) ≠ 0 := by decide
theorem hpExp627749 : ¬ 627749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 627749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp627773 : Nat.Prime 627773 := by norm_num
theorem hc1627773 : (K28Cubic.c1 : ZMod 627773) ≠ 0 := by decide
theorem hpExp627773 : ¬ 627773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 627773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp627787 : Nat.Prime 627787 := by norm_num
theorem hc1627787 : (K28Cubic.c1 : ZMod 627787) ≠ 0 := by decide
theorem hpExp627787 : ¬ 627787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 627787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp627791 : Nat.Prime 627791 := by norm_num
theorem hc1627791 : (K28Cubic.c1 : ZMod 627791) ≠ 0 := by decide
theorem hpExp627791 : ¬ 627791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 627791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp627797 : Nat.Prime 627797 := by norm_num
theorem hc1627797 : (K28Cubic.c1 : ZMod 627797) ≠ 0 := by decide
theorem hpExp627797 : ¬ 627797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 627797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp627841 : Nat.Prime 627841 := by norm_num
theorem hc1627841 : (K28Cubic.c1 : ZMod 627841) ≠ 0 := by decide
theorem hpExp627841 : ¬ 627841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 627841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp627901 : Nat.Prime 627901 := by norm_num
theorem hc1627901 : (K28Cubic.c1 : ZMod 627901) ≠ 0 := by decide
theorem hpExp627901 : ¬ 627901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 627901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp627911 : Nat.Prime 627911 := by norm_num
theorem hc1627911 : (K28Cubic.c1 : ZMod 627911) ≠ 0 := by decide
theorem hpExp627911 : ¬ 627911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 627911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp627947 : Nat.Prime 627947 := by norm_num
theorem hc1627947 : (K28Cubic.c1 : ZMod 627947) ≠ 0 := by decide
theorem hpExp627947 : ¬ 627947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 627947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp627961 : Nat.Prime 627961 := by norm_num
theorem hc1627961 : (K28Cubic.c1 : ZMod 627961) ≠ 0 := by decide
theorem hpExp627961 : ¬ 627961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 627961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp627973 : Nat.Prime 627973 := by norm_num
theorem hc1627973 : (K28Cubic.c1 : ZMod 627973) ≠ 0 := by decide
theorem hpExp627973 : ¬ 627973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 627973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp628021 : Nat.Prime 628021 := by norm_num
theorem hc1628021 : (K28Cubic.c1 : ZMod 628021) ≠ 0 := by decide
theorem hpExp628021 : ¬ 628021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 628021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp628037 : Nat.Prime 628037 := by norm_num
theorem hc1628037 : (K28Cubic.c1 : ZMod 628037) ≠ 0 := by decide
theorem hpExp628037 : ¬ 628037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 628037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp628049 : Nat.Prime 628049 := by norm_num
theorem hc1628049 : (K28Cubic.c1 : ZMod 628049) ≠ 0 := by decide
theorem hpExp628049 : ¬ 628049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 628049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp628051 : Nat.Prime 628051 := by norm_num
theorem hc1628051 : (K28Cubic.c1 : ZMod 628051) ≠ 0 := by decide
theorem hpExp628051 : ¬ 628051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 628051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp628057 : Nat.Prime 628057 := by norm_num
theorem hc1628057 : (K28Cubic.c1 : ZMod 628057) ≠ 0 := by decide
theorem hpExp628057 : ¬ 628057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 628057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp628063 : Nat.Prime 628063 := by norm_num
theorem hc1628063 : (K28Cubic.c1 : ZMod 628063) ≠ 0 := by decide
theorem hpExp628063 : ¬ 628063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 628063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp628093 : Nat.Prime 628093 := by norm_num
theorem hc1628093 : (K28Cubic.c1 : ZMod 628093) ≠ 0 := by decide
theorem hpExp628093 : ¬ 628093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 628093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp628127 : Nat.Prime 628127 := by norm_num
theorem hc1628127 : (K28Cubic.c1 : ZMod 628127) ≠ 0 := by decide
theorem hpExp628127 : ¬ 628127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 628127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp628139 : Nat.Prime 628139 := by norm_num
theorem hc1628139 : (K28Cubic.c1 : ZMod 628139) ≠ 0 := by decide
theorem hpExp628139 : ¬ 628139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 628139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp628171 : Nat.Prime 628171 := by norm_num
theorem hc1628171 : (K28Cubic.c1 : ZMod 628171) ≠ 0 := by decide
theorem hpExp628171 : ¬ 628171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 628171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp628193 : Nat.Prime 628193 := by norm_num
theorem hc1628193 : (K28Cubic.c1 : ZMod 628193) ≠ 0 := by decide
theorem hpExp628193 : ¬ 628193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 628193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp628217 : Nat.Prime 628217 := by norm_num
theorem hc1628217 : (K28Cubic.c1 : ZMod 628217) ≠ 0 := by decide
theorem hpExp628217 : ¬ 628217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 628217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp628219 : Nat.Prime 628219 := by norm_num
theorem hc1628219 : (K28Cubic.c1 : ZMod 628219) ≠ 0 := by decide
theorem hpExp628219 : ¬ 628219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 628219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp628267 : Nat.Prime 628267 := by norm_num
theorem hc1628267 : (K28Cubic.c1 : ZMod 628267) ≠ 0 := by decide
theorem hpExp628267 : ¬ 628267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 628267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp628289 : Nat.Prime 628289 := by norm_num
theorem hc1628289 : (K28Cubic.c1 : ZMod 628289) ≠ 0 := by decide
theorem hpExp628289 : ¬ 628289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 628289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp628301 : Nat.Prime 628301 := by norm_num
theorem hc1628301 : (K28Cubic.c1 : ZMod 628301) ≠ 0 := by decide
theorem hpExp628301 : ¬ 628301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 628301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp628319 : Nat.Prime 628319 := by norm_num
theorem hc1628319 : (K28Cubic.c1 : ZMod 628319) ≠ 0 := by decide
theorem hpExp628319 : ¬ 628319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 628319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp628357 : Nat.Prime 628357 := by norm_num
theorem hc1628357 : (K28Cubic.c1 : ZMod 628357) ≠ 0 := by decide
theorem hpExp628357 : ¬ 628357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 628357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp628363 : Nat.Prime 628363 := by norm_num
theorem hc1628363 : (K28Cubic.c1 : ZMod 628363) ≠ 0 := by decide
theorem hpExp628363 : ¬ 628363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 628363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp628373 : Nat.Prime 628373 := by norm_num
theorem hc1628373 : (K28Cubic.c1 : ZMod 628373) ≠ 0 := by decide
theorem hpExp628373 : ¬ 628373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 628373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp628379 : Nat.Prime 628379 := by norm_num
theorem hc1628379 : (K28Cubic.c1 : ZMod 628379) ≠ 0 := by decide
theorem hpExp628379 : ¬ 628379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 628379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp628391 : Nat.Prime 628391 := by norm_num
theorem hc1628391 : (K28Cubic.c1 : ZMod 628391) ≠ 0 := by decide
theorem hpExp628391 : ¬ 628391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 628391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp628423 : Nat.Prime 628423 := by norm_num
theorem hc1628423 : (K28Cubic.c1 : ZMod 628423) ≠ 0 := by decide
theorem hpExp628423 : ¬ 628423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 628423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp628427 : Nat.Prime 628427 := by norm_num
theorem hc1628427 : (K28Cubic.c1 : ZMod 628427) ≠ 0 := by decide
theorem hpExp628427 : ¬ 628427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 628427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp628447 : Nat.Prime 628447 := by norm_num
theorem hc1628447 : (K28Cubic.c1 : ZMod 628447) ≠ 0 := by decide
theorem hpExp628447 : ¬ 628447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 628447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp628487 : Nat.Prime 628487 := by norm_num
theorem hc1628487 : (K28Cubic.c1 : ZMod 628487) ≠ 0 := by decide
theorem hpExp628487 : ¬ 628487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 628487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp628493 : Nat.Prime 628493 := by norm_num
theorem hc1628493 : (K28Cubic.c1 : ZMod 628493) ≠ 0 := by decide
theorem hpExp628493 : ¬ 628493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 628493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp628499 : Nat.Prime 628499 := by norm_num
theorem hc1628499 : (K28Cubic.c1 : ZMod 628499) ≠ 0 := by decide
theorem hpExp628499 : ¬ 628499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 628499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp628547 : Nat.Prime 628547 := by norm_num
theorem hc1628547 : (K28Cubic.c1 : ZMod 628547) ≠ 0 := by decide
theorem hpExp628547 : ¬ 628547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 628547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp628561 : Nat.Prime 628561 := by norm_num
theorem hc1628561 : (K28Cubic.c1 : ZMod 628561) ≠ 0 := by decide
theorem hpExp628561 : ¬ 628561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 628561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp628583 : Nat.Prime 628583 := by norm_num
theorem hc1628583 : (K28Cubic.c1 : ZMod 628583) ≠ 0 := by decide
theorem hpExp628583 : ¬ 628583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 628583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp628651 : Nat.Prime 628651 := by norm_num
theorem hc1628651 : (K28Cubic.c1 : ZMod 628651) ≠ 0 := by decide
theorem hpExp628651 : ¬ 628651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 628651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp628673 : Nat.Prime 628673 := by norm_num
theorem hc1628673 : (K28Cubic.c1 : ZMod 628673) ≠ 0 := by decide
theorem hpExp628673 : ¬ 628673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 628673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp628679 : Nat.Prime 628679 := by norm_num
theorem hc1628679 : (K28Cubic.c1 : ZMod 628679) ≠ 0 := by decide
theorem hpExp628679 : ¬ 628679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 628679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp628687 : Nat.Prime 628687 := by norm_num
theorem hc1628687 : (K28Cubic.c1 : ZMod 628687) ≠ 0 := by decide
theorem hpExp628687 : ¬ 628687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 628687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp628699 : Nat.Prime 628699 := by norm_num
theorem hc1628699 : (K28Cubic.c1 : ZMod 628699) ≠ 0 := by decide
theorem hpExp628699 : ¬ 628699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 628699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp628753 : Nat.Prime 628753 := by norm_num
theorem hc1628753 : (K28Cubic.c1 : ZMod 628753) ≠ 0 := by decide
theorem hpExp628753 : ¬ 628753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 628753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp628757 : Nat.Prime 628757 := by norm_num
theorem hc1628757 : (K28Cubic.c1 : ZMod 628757) ≠ 0 := by decide
theorem hpExp628757 : ¬ 628757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 628757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp628781 : Nat.Prime 628781 := by norm_num
theorem hc1628781 : (K28Cubic.c1 : ZMod 628781) ≠ 0 := by decide
theorem hpExp628781 : ¬ 628781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 628781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp628783 : Nat.Prime 628783 := by norm_num
theorem hc1628783 : (K28Cubic.c1 : ZMod 628783) ≠ 0 := by decide
theorem hpExp628783 : ¬ 628783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 628783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp628787 : Nat.Prime 628787 := by norm_num
theorem hc1628787 : (K28Cubic.c1 : ZMod 628787) ≠ 0 := by decide
theorem hpExp628787 : ¬ 628787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 628787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp628799 : Nat.Prime 628799 := by norm_num
theorem hc1628799 : (K28Cubic.c1 : ZMod 628799) ≠ 0 := by decide
theorem hpExp628799 : ¬ 628799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 628799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp628801 : Nat.Prime 628801 := by norm_num
theorem hc1628801 : (K28Cubic.c1 : ZMod 628801) ≠ 0 := by decide
theorem hpExp628801 : ¬ 628801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 628801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp628841 : Nat.Prime 628841 := by norm_num
theorem hc1628841 : (K28Cubic.c1 : ZMod 628841) ≠ 0 := by decide
theorem hpExp628841 : ¬ 628841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 628841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp628861 : Nat.Prime 628861 := by norm_num
theorem hc1628861 : (K28Cubic.c1 : ZMod 628861) ≠ 0 := by decide
theorem hpExp628861 : ¬ 628861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 628861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp628877 : Nat.Prime 628877 := by norm_num
theorem hc1628877 : (K28Cubic.c1 : ZMod 628877) ≠ 0 := by decide
theorem hpExp628877 : ¬ 628877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 628877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp628909 : Nat.Prime 628909 := by norm_num
theorem hc1628909 : (K28Cubic.c1 : ZMod 628909) ≠ 0 := by decide
theorem hpExp628909 : ¬ 628909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 628909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp628913 : Nat.Prime 628913 := by norm_num
theorem hc1628913 : (K28Cubic.c1 : ZMod 628913) ≠ 0 := by decide
theorem hpExp628913 : ¬ 628913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 628913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp628921 : Nat.Prime 628921 := by norm_num
theorem hc1628921 : (K28Cubic.c1 : ZMod 628921) ≠ 0 := by decide
theorem hpExp628921 : ¬ 628921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 628921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp628939 : Nat.Prime 628939 := by norm_num
theorem hc1628939 : (K28Cubic.c1 : ZMod 628939) ≠ 0 := by decide
theorem hpExp628939 : ¬ 628939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 628939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp628973 : Nat.Prime 628973 := by norm_num
theorem hc1628973 : (K28Cubic.c1 : ZMod 628973) ≠ 0 := by decide
theorem hpExp628973 : ¬ 628973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 628973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp628997 : Nat.Prime 628997 := by norm_num
theorem hc1628997 : (K28Cubic.c1 : ZMod 628997) ≠ 0 := by decide
theorem hpExp628997 : ¬ 628997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 628997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp629003 : Nat.Prime 629003 := by norm_num
theorem hc1629003 : (K28Cubic.c1 : ZMod 629003) ≠ 0 := by decide
theorem hpExp629003 : ¬ 629003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 629003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp629009 : Nat.Prime 629009 := by norm_num
theorem hc1629009 : (K28Cubic.c1 : ZMod 629009) ≠ 0 := by decide
theorem hpExp629009 : ¬ 629009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 629009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp629011 : Nat.Prime 629011 := by norm_num
theorem hc1629011 : (K28Cubic.c1 : ZMod 629011) ≠ 0 := by decide
theorem hpExp629011 : ¬ 629011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 629011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp629023 : Nat.Prime 629023 := by norm_num
theorem hc1629023 : (K28Cubic.c1 : ZMod 629023) ≠ 0 := by decide
theorem hpExp629023 : ¬ 629023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 629023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp629029 : Nat.Prime 629029 := by norm_num
theorem hc1629029 : (K28Cubic.c1 : ZMod 629029) ≠ 0 := by decide
theorem hpExp629029 : ¬ 629029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 629029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp629059 : Nat.Prime 629059 := by norm_num
theorem hc1629059 : (K28Cubic.c1 : ZMod 629059) ≠ 0 := by decide
theorem hpExp629059 : ¬ 629059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 629059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp629081 : Nat.Prime 629081 := by norm_num
theorem hc1629081 : (K28Cubic.c1 : ZMod 629081) ≠ 0 := by decide
theorem hpExp629081 : ¬ 629081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 629081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp629113 : Nat.Prime 629113 := by norm_num
theorem hc1629113 : (K28Cubic.c1 : ZMod 629113) ≠ 0 := by decide
theorem hpExp629113 : ¬ 629113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 629113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp629137 : Nat.Prime 629137 := by norm_num
theorem hc1629137 : (K28Cubic.c1 : ZMod 629137) ≠ 0 := by decide
theorem hpExp629137 : ¬ 629137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 629137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp629143 : Nat.Prime 629143 := by norm_num
theorem hc1629143 : (K28Cubic.c1 : ZMod 629143) ≠ 0 := by decide
theorem hpExp629143 : ¬ 629143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 629143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp629171 : Nat.Prime 629171 := by norm_num
theorem hc1629171 : (K28Cubic.c1 : ZMod 629171) ≠ 0 := by decide
theorem hpExp629171 : ¬ 629171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 629171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp629203 : Nat.Prime 629203 := by norm_num
theorem hc1629203 : (K28Cubic.c1 : ZMod 629203) ≠ 0 := by decide
theorem hpExp629203 : ¬ 629203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 629203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp629371 : Nat.Prime 629371 := by norm_num
theorem hc1629371 : (K28Cubic.c1 : ZMod 629371) ≠ 0 := by decide
theorem hpExp629371 : ¬ 629371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 629371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp629381 : Nat.Prime 629381 := by norm_num
theorem hc1629381 : (K28Cubic.c1 : ZMod 629381) ≠ 0 := by decide
theorem hpExp629381 : ¬ 629381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 629381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp629383 : Nat.Prime 629383 := by norm_num
theorem hc1629383 : (K28Cubic.c1 : ZMod 629383) ≠ 0 := by decide
theorem hpExp629383 : ¬ 629383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 629383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp629401 : Nat.Prime 629401 := by norm_num
theorem hc1629401 : (K28Cubic.c1 : ZMod 629401) ≠ 0 := by decide
theorem hpExp629401 : ¬ 629401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 629401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp629417 : Nat.Prime 629417 := by norm_num
theorem hc1629417 : (K28Cubic.c1 : ZMod 629417) ≠ 0 := by decide
theorem hpExp629417 : ¬ 629417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 629417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp629467 : Nat.Prime 629467 := by norm_num
theorem hc1629467 : (K28Cubic.c1 : ZMod 629467) ≠ 0 := by decide
theorem hpExp629467 : ¬ 629467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 629467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp629491 : Nat.Prime 629491 := by norm_num
theorem hc1629491 : (K28Cubic.c1 : ZMod 629491) ≠ 0 := by decide
theorem hpExp629491 : ¬ 629491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 629491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp629509 : Nat.Prime 629509 := by norm_num
theorem hc1629509 : (K28Cubic.c1 : ZMod 629509) ≠ 0 := by decide
theorem hpExp629509 : ¬ 629509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 629509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp629513 : Nat.Prime 629513 := by norm_num
theorem hc1629513 : (K28Cubic.c1 : ZMod 629513) ≠ 0 := by decide
theorem hpExp629513 : ¬ 629513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 629513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp629537 : Nat.Prime 629537 := by norm_num
theorem hc1629537 : (K28Cubic.c1 : ZMod 629537) ≠ 0 := by decide
theorem hpExp629537 : ¬ 629537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 629537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp629567 : Nat.Prime 629567 := by norm_num
theorem hc1629567 : (K28Cubic.c1 : ZMod 629567) ≠ 0 := by decide
theorem hpExp629567 : ¬ 629567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 629567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp629569 : Nat.Prime 629569 := by norm_num
theorem hc1629569 : (K28Cubic.c1 : ZMod 629569) ≠ 0 := by decide
theorem hpExp629569 : ¬ 629569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 629569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp629591 : Nat.Prime 629591 := by norm_num
theorem hc1629591 : (K28Cubic.c1 : ZMod 629591) ≠ 0 := by decide
theorem hpExp629591 : ¬ 629591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 629591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp629593 : Nat.Prime 629593 := by norm_num
theorem hc1629593 : (K28Cubic.c1 : ZMod 629593) ≠ 0 := by decide
theorem hpExp629593 : ¬ 629593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 629593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp629609 : Nat.Prime 629609 := by norm_num
theorem hc1629609 : (K28Cubic.c1 : ZMod 629609) ≠ 0 := by decide
theorem hpExp629609 : ¬ 629609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 629609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp629623 : Nat.Prime 629623 := by norm_num
theorem hc1629623 : (K28Cubic.c1 : ZMod 629623) ≠ 0 := by decide
theorem hpExp629623 : ¬ 629623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 629623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp629653 : Nat.Prime 629653 := by norm_num
theorem hc1629653 : (K28Cubic.c1 : ZMod 629653) ≠ 0 := by decide
theorem hpExp629653 : ¬ 629653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 629653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp629683 : Nat.Prime 629683 := by norm_num
theorem hc1629683 : (K28Cubic.c1 : ZMod 629683) ≠ 0 := by decide
theorem hpExp629683 : ¬ 629683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 629683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp629687 : Nat.Prime 629687 := by norm_num
theorem hc1629687 : (K28Cubic.c1 : ZMod 629687) ≠ 0 := by decide
theorem hpExp629687 : ¬ 629687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 629687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp629689 : Nat.Prime 629689 := by norm_num
theorem hc1629689 : (K28Cubic.c1 : ZMod 629689) ≠ 0 := by decide
theorem hpExp629689 : ¬ 629689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 629689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp629711 : Nat.Prime 629711 := by norm_num
theorem hc1629711 : (K28Cubic.c1 : ZMod 629711) ≠ 0 := by decide
theorem hpExp629711 : ¬ 629711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 629711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp629743 : Nat.Prime 629743 := by norm_num
theorem hc1629743 : (K28Cubic.c1 : ZMod 629743) ≠ 0 := by decide
theorem hpExp629743 : ¬ 629743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 629743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp629747 : Nat.Prime 629747 := by norm_num
theorem hc1629747 : (K28Cubic.c1 : ZMod 629747) ≠ 0 := by decide
theorem hpExp629747 : ¬ 629747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 629747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp629767 : Nat.Prime 629767 := by norm_num
theorem hc1629767 : (K28Cubic.c1 : ZMod 629767) ≠ 0 := by decide
theorem hpExp629767 : ¬ 629767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 629767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp629773 : Nat.Prime 629773 := by norm_num
theorem hc1629773 : (K28Cubic.c1 : ZMod 629773) ≠ 0 := by decide
theorem hpExp629773 : ¬ 629773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 629773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp629779 : Nat.Prime 629779 := by norm_num
theorem hc1629779 : (K28Cubic.c1 : ZMod 629779) ≠ 0 := by decide
theorem hpExp629779 : ¬ 629779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 629779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp629803 : Nat.Prime 629803 := by norm_num
theorem hc1629803 : (K28Cubic.c1 : ZMod 629803) ≠ 0 := by decide
theorem hpExp629803 : ¬ 629803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 629803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp629843 : Nat.Prime 629843 := by norm_num
theorem hc1629843 : (K28Cubic.c1 : ZMod 629843) ≠ 0 := by decide
theorem hpExp629843 : ¬ 629843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 629843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp629873 : Nat.Prime 629873 := by norm_num
theorem hc1629873 : (K28Cubic.c1 : ZMod 629873) ≠ 0 := by decide
theorem hpExp629873 : ¬ 629873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 629873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp629897 : Nat.Prime 629897 := by norm_num
theorem hc1629897 : (K28Cubic.c1 : ZMod 629897) ≠ 0 := by decide
theorem hpExp629897 : ¬ 629897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 629897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp629921 : Nat.Prime 629921 := by norm_num
theorem hc1629921 : (K28Cubic.c1 : ZMod 629921) ≠ 0 := by decide
theorem hpExp629921 : ¬ 629921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 629921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp629927 : Nat.Prime 629927 := by norm_num
theorem hc1629927 : (K28Cubic.c1 : ZMod 629927) ≠ 0 := by decide
theorem hpExp629927 : ¬ 629927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 629927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp629963 : Nat.Prime 629963 := by norm_num
theorem hc1629963 : (K28Cubic.c1 : ZMod 629963) ≠ 0 := by decide
theorem hpExp629963 : ¬ 629963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 629963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp629977 : Nat.Prime 629977 := by norm_num
theorem hc1629977 : (K28Cubic.c1 : ZMod 629977) ≠ 0 := by decide
theorem hpExp629977 : ¬ 629977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 629977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp629987 : Nat.Prime 629987 := by norm_num
theorem hc1629987 : (K28Cubic.c1 : ZMod 629987) ≠ 0 := by decide
theorem hpExp629987 : ¬ 629987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 629987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp629989 : Nat.Prime 629989 := by norm_num
theorem hc1629989 : (K28Cubic.c1 : ZMod 629989) ≠ 0 := by decide
theorem hpExp629989 : ¬ 629989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 629989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp630017 : Nat.Prime 630017 := by norm_num
theorem hc1630017 : (K28Cubic.c1 : ZMod 630017) ≠ 0 := by decide
theorem hpExp630017 : ¬ 630017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 630017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block50944

/-- Raw-root certificates 50944 through 51199; original columns are stored explicitly. -/
def cert50944 : Fin 256 → RootCert := ![
  { original := ⟨50961, by norm_num⟩, p := 626623, hp := Block50944.hp626623, r := 573845, t := 503617, hrt := by decide, hc1 := Block50944.hc1626623, hpExp := Block50944.hpExp626623, ht := by decide },
  { original := ⟨50962, by norm_num⟩, p := 626627, hp := Block50944.hp626627, r := 199357, t := 620167, hrt := by decide, hc1 := Block50944.hc1626627, hpExp := Block50944.hpExp626627, ht := by decide },
  { original := ⟨50963, by norm_num⟩, p := 626629, hp := Block50944.hp626629, r := 170707, t := 591785, hrt := by decide, hc1 := Block50944.hc1626629, hpExp := Block50944.hpExp626629, ht := by decide },
  { original := ⟨50964, by norm_num⟩, p := 626663, hp := Block50944.hp626663, r := 63441, t := 463985, hrt := by decide, hc1 := Block50944.hc1626663, hpExp := Block50944.hpExp626663, ht := by decide },
  { original := ⟨50965, by norm_num⟩, p := 626663, hp := Block50944.hp626663, r := 215943, t := 125516, hrt := by decide, hc1 := Block50944.hc1626663, hpExp := Block50944.hpExp626663, ht := by decide },
  { original := ⟨50966, by norm_num⟩, p := 626663, hp := Block50944.hp626663, r := 519719, t := 37162, hrt := by decide, hc1 := Block50944.hc1626663, hpExp := Block50944.hpExp626663, ht := by decide },
  { original := ⟨50967, by norm_num⟩, p := 626683, hp := Block50944.hp626683, r := 24771, t := 449430, hrt := by decide, hc1 := Block50944.hc1626683, hpExp := Block50944.hpExp626683, ht := by decide },
  { original := ⟨50968, by norm_num⟩, p := 626693, hp := Block50944.hp626693, r := 589773, t := 503596, hrt := by decide, hc1 := Block50944.hc1626693, hpExp := Block50944.hpExp626693, ht := by decide },
  { original := ⟨50969, by norm_num⟩, p := 626701, hp := Block50944.hp626701, r := 214717, t := 433335, hrt := by decide, hc1 := Block50944.hc1626701, hpExp := Block50944.hpExp626701, ht := by decide },
  { original := ⟨50970, by norm_num⟩, p := 626701, hp := Block50944.hp626701, r := 234275, t := 296796, hrt := by decide, hc1 := Block50944.hc1626701, hpExp := Block50944.hpExp626701, ht := by decide },
  { original := ⟨50971, by norm_num⟩, p := 626701, hp := Block50944.hp626701, r := 398186, t := 523271, hrt := by decide, hc1 := Block50944.hc1626701, hpExp := Block50944.hpExp626701, ht := by decide },
  { original := ⟨50972, by norm_num⟩, p := 626711, hp := Block50944.hp626711, r := 581592, t := 471590, hrt := by decide, hc1 := Block50944.hc1626711, hpExp := Block50944.hpExp626711, ht := by decide },
  { original := ⟨50973, by norm_num⟩, p := 626713, hp := Block50944.hp626713, r := 413829, t := 91093, hrt := by decide, hc1 := Block50944.hc1626713, hpExp := Block50944.hpExp626713, ht := by decide },
  { original := ⟨50974, by norm_num⟩, p := 626723, hp := Block50944.hp626723, r := 240221, t := 604123, hrt := by decide, hc1 := Block50944.hc1626723, hpExp := Block50944.hpExp626723, ht := by decide },
  { original := ⟨50975, by norm_num⟩, p := 626723, hp := Block50944.hp626723, r := 256058, t := 547029, hrt := by decide, hc1 := Block50944.hc1626723, hpExp := Block50944.hpExp626723, ht := by decide },
  { original := ⟨50976, by norm_num⟩, p := 626723, hp := Block50944.hp626723, r := 541321, t := 102294, hrt := by decide, hc1 := Block50944.hc1626723, hpExp := Block50944.hpExp626723, ht := by decide },
  { original := ⟨50977, by norm_num⟩, p := 626741, hp := Block50944.hp626741, r := 597299, t := 79800, hrt := by decide, hc1 := Block50944.hc1626741, hpExp := Block50944.hpExp626741, ht := by decide },
  { original := ⟨50978, by norm_num⟩, p := 626749, hp := Block50944.hp626749, r := 558379, t := 229495, hrt := by decide, hc1 := Block50944.hc1626749, hpExp := Block50944.hpExp626749, ht := by decide },
  { original := ⟨50979, by norm_num⟩, p := 626761, hp := Block50944.hp626761, r := 67615, t := 508525, hrt := by decide, hc1 := Block50944.hc1626761, hpExp := Block50944.hpExp626761, ht := by decide },
  { original := ⟨50980, by norm_num⟩, p := 626761, hp := Block50944.hp626761, r := 457139, t := 258197, hrt := by decide, hc1 := Block50944.hc1626761, hpExp := Block50944.hpExp626761, ht := by decide },
  { original := ⟨50981, by norm_num⟩, p := 626761, hp := Block50944.hp626761, r := 480219, t := 486800, hrt := by decide, hc1 := Block50944.hc1626761, hpExp := Block50944.hpExp626761, ht := by decide },
  { original := ⟨50982, by norm_num⟩, p := 626809, hp := Block50944.hp626809, r := 261141, t := 445504, hrt := by decide, hc1 := Block50944.hc1626809, hpExp := Block50944.hpExp626809, ht := by decide },
  { original := ⟨50983, by norm_num⟩, p := 626833, hp := Block50944.hp626833, r := 337726, t := 179126, hrt := by decide, hc1 := Block50944.hc1626833, hpExp := Block50944.hpExp626833, ht := by decide },
  { original := ⟨50984, by norm_num⟩, p := 626837, hp := Block50944.hp626837, r := 119398, t := 41730, hrt := by decide, hc1 := Block50944.hc1626837, hpExp := Block50944.hpExp626837, ht := by decide },
  { original := ⟨50985, by norm_num⟩, p := 626837, hp := Block50944.hp626837, r := 240381, t := 355692, hrt := by decide, hc1 := Block50944.hc1626837, hpExp := Block50944.hpExp626837, ht := by decide },
  { original := ⟨50986, by norm_num⟩, p := 626837, hp := Block50944.hp626837, r := 274799, t := 229415, hrt := by decide, hc1 := Block50944.hc1626837, hpExp := Block50944.hpExp626837, ht := by decide },
  { original := ⟨50987, by norm_num⟩, p := 626921, hp := Block50944.hp626921, r := 598034, t := 16976, hrt := by decide, hc1 := Block50944.hc1626921, hpExp := Block50944.hpExp626921, ht := by decide },
  { original := ⟨50988, by norm_num⟩, p := 626963, hp := Block50944.hp626963, r := 8620, t := 18441, hrt := by decide, hc1 := Block50944.hc1626963, hpExp := Block50944.hpExp626963, ht := by decide },
  { original := ⟨50989, by norm_num⟩, p := 626987, hp := Block50944.hp626987, r := 516886, t := 531523, hrt := by decide, hc1 := Block50944.hc1626987, hpExp := Block50944.hpExp626987, ht := by decide },
  { original := ⟨50990, by norm_num⟩, p := 627017, hp := Block50944.hp627017, r := 213644, t := 102320, hrt := by decide, hc1 := Block50944.hc1627017, hpExp := Block50944.hpExp627017, ht := by decide },
  { original := ⟨50991, by norm_num⟩, p := 627017, hp := Block50944.hp627017, r := 231625, t := 464463, hrt := by decide, hc1 := Block50944.hc1627017, hpExp := Block50944.hpExp627017, ht := by decide },
  { original := ⟨50992, by norm_num⟩, p := 627017, hp := Block50944.hp627017, r := 424140, t := 60234, hrt := by decide, hc1 := Block50944.hc1627017, hpExp := Block50944.hpExp627017, ht := by decide },
  { original := ⟨50993, by norm_num⟩, p := 627041, hp := Block50944.hp627041, r := 340956, t := 576791, hrt := by decide, hc1 := Block50944.hc1627041, hpExp := Block50944.hpExp627041, ht := by decide },
  { original := ⟨50994, by norm_num⟩, p := 627059, hp := Block50944.hp627059, r := 581805, t := 67403, hrt := by decide, hc1 := Block50944.hc1627059, hpExp := Block50944.hpExp627059, ht := by decide },
  { original := ⟨50995, by norm_num⟩, p := 627073, hp := Block50944.hp627073, r := 567468, t := 590662, hrt := by decide, hc1 := Block50944.hc1627073, hpExp := Block50944.hpExp627073, ht := by decide },
  { original := ⟨50996, by norm_num⟩, p := 627083, hp := Block50944.hp627083, r := 541090, t := 430515, hrt := by decide, hc1 := Block50944.hc1627083, hpExp := Block50944.hpExp627083, ht := by decide },
  { original := ⟨50997, by norm_num⟩, p := 627089, hp := Block50944.hp627089, r := 518176, t := 85823, hrt := by decide, hc1 := Block50944.hc1627089, hpExp := Block50944.hpExp627089, ht := by decide },
  { original := ⟨50998, by norm_num⟩, p := 627091, hp := Block50944.hp627091, r := 11473, t := 308558, hrt := by decide, hc1 := Block50944.hc1627091, hpExp := Block50944.hpExp627091, ht := by decide },
  { original := ⟨50999, by norm_num⟩, p := 627091, hp := Block50944.hp627091, r := 100105, t := 514068, hrt := by decide, hc1 := Block50944.hc1627091, hpExp := Block50944.hpExp627091, ht := by decide },
  { original := ⟨51000, by norm_num⟩, p := 627091, hp := Block50944.hp627091, r := 419103, t := 431556, hrt := by decide, hc1 := Block50944.hc1627091, hpExp := Block50944.hpExp627091, ht := by decide },
  { original := ⟨51001, by norm_num⟩, p := 627101, hp := Block50944.hp627101, r := 60523, t := 225436, hrt := by decide, hc1 := Block50944.hc1627101, hpExp := Block50944.hpExp627101, ht := by decide },
  { original := ⟨51002, by norm_num⟩, p := 627119, hp := Block50944.hp627119, r := 394548, t := 562746, hrt := by decide, hc1 := Block50944.hc1627119, hpExp := Block50944.hpExp627119, ht := by decide },
  { original := ⟨51003, by norm_num⟩, p := 627131, hp := Block50944.hp627131, r := 180072, t := 225604, hrt := by decide, hc1 := Block50944.hc1627131, hpExp := Block50944.hpExp627131, ht := by decide },
  { original := ⟨51004, by norm_num⟩, p := 627139, hp := Block50944.hp627139, r := 132031, t := 451576, hrt := by decide, hc1 := Block50944.hc1627139, hpExp := Block50944.hpExp627139, ht := by decide },
  { original := ⟨51005, by norm_num⟩, p := 627197, hp := Block50944.hp627197, r := 301599, t := 227173, hrt := by decide, hc1 := Block50944.hc1627197, hpExp := Block50944.hpExp627197, ht := by decide },
  { original := ⟨51006, by norm_num⟩, p := 627217, hp := Block50944.hp627217, r := 509350, t := 434370, hrt := by decide, hc1 := Block50944.hc1627217, hpExp := Block50944.hpExp627217, ht := by decide },
  { original := ⟨51007, by norm_num⟩, p := 627227, hp := Block50944.hp627227, r := 57849, t := 211723, hrt := by decide, hc1 := Block50944.hc1627227, hpExp := Block50944.hpExp627227, ht := by decide },
  { original := ⟨51008, by norm_num⟩, p := 627251, hp := Block50944.hp627251, r := 323665, t := 206115, hrt := by decide, hc1 := Block50944.hc1627251, hpExp := Block50944.hpExp627251, ht := by decide },
  { original := ⟨51009, by norm_num⟩, p := 627257, hp := Block50944.hp627257, r := 194841, t := 386149, hrt := by decide, hc1 := Block50944.hc1627257, hpExp := Block50944.hpExp627257, ht := by decide },
  { original := ⟨51010, by norm_num⟩, p := 627269, hp := Block50944.hp627269, r := 374235, t := 223039, hrt := by decide, hc1 := Block50944.hc1627269, hpExp := Block50944.hpExp627269, ht := by decide },
  { original := ⟨51011, by norm_num⟩, p := 627271, hp := Block50944.hp627271, r := 226516, t := 186675, hrt := by decide, hc1 := Block50944.hc1627271, hpExp := Block50944.hpExp627271, ht := by decide },
  { original := ⟨51012, by norm_num⟩, p := 627271, hp := Block50944.hp627271, r := 449397, t := 458929, hrt := by decide, hc1 := Block50944.hc1627271, hpExp := Block50944.hpExp627271, ht := by decide },
  { original := ⟨51013, by norm_num⟩, p := 627271, hp := Block50944.hp627271, r := 455779, t := 608938, hrt := by decide, hc1 := Block50944.hc1627271, hpExp := Block50944.hpExp627271, ht := by decide },
  { original := ⟨51014, by norm_num⟩, p := 627301, hp := Block50944.hp627301, r := 567904, t := 602090, hrt := by decide, hc1 := Block50944.hc1627301, hpExp := Block50944.hpExp627301, ht := by decide },
  { original := ⟨51015, by norm_num⟩, p := 627377, hp := Block50944.hp627377, r := 53685, t := 582480, hrt := by decide, hc1 := Block50944.hc1627377, hpExp := Block50944.hpExp627377, ht := by decide },
  { original := ⟨51016, by norm_num⟩, p := 627379, hp := Block50944.hp627379, r := 25771, t := 143705, hrt := by decide, hc1 := Block50944.hc1627379, hpExp := Block50944.hpExp627379, ht := by decide },
  { original := ⟨51017, by norm_num⟩, p := 627379, hp := Block50944.hp627379, r := 82254, t := 73817, hrt := by decide, hc1 := Block50944.hc1627379, hpExp := Block50944.hpExp627379, ht := by decide },
  { original := ⟨51018, by norm_num⟩, p := 627379, hp := Block50944.hp627379, r := 592379, t := 409857, hrt := by decide, hc1 := Block50944.hc1627379, hpExp := Block50944.hpExp627379, ht := by decide },
  { original := ⟨51019, by norm_num⟩, p := 627383, hp := Block50944.hp627383, r := 326608, t := 469386, hrt := by decide, hc1 := Block50944.hc1627383, hpExp := Block50944.hpExp627383, ht := by decide },
  { original := ⟨51020, by norm_num⟩, p := 627383, hp := Block50944.hp627383, r := 414186, t := 313672, hrt := by decide, hc1 := Block50944.hc1627383, hpExp := Block50944.hpExp627383, ht := by decide },
  { original := ⟨51021, by norm_num⟩, p := 627383, hp := Block50944.hp627383, r := 520011, t := 471708, hrt := by decide, hc1 := Block50944.hc1627383, hpExp := Block50944.hpExp627383, ht := by decide },
  { original := ⟨51022, by norm_num⟩, p := 627433, hp := Block50944.hp627433, r := 288884, t := 511098, hrt := by decide, hc1 := Block50944.hc1627433, hpExp := Block50944.hpExp627433, ht := by decide },
  { original := ⟨51023, by norm_num⟩, p := 627449, hp := Block50944.hp627449, r := 77791, t := 3, hrt := by decide, hc1 := Block50944.hc1627449, hpExp := Block50944.hpExp627449, ht := by decide },
  { original := ⟨51024, by norm_num⟩, p := 627479, hp := Block50944.hp627479, r := 478583, t := 68625, hrt := by decide, hc1 := Block50944.hc1627479, hpExp := Block50944.hpExp627479, ht := by decide },
  { original := ⟨51025, by norm_num⟩, p := 627481, hp := Block50944.hp627481, r := 387809, t := 519692, hrt := by decide, hc1 := Block50944.hc1627481, hpExp := Block50944.hpExp627481, ht := by decide },
  { original := ⟨51026, by norm_num⟩, p := 627491, hp := Block50944.hp627491, r := 98030, t := 539187, hrt := by decide, hc1 := Block50944.hc1627491, hpExp := Block50944.hpExp627491, ht := by decide },
  { original := ⟨51027, by norm_num⟩, p := 627491, hp := Block50944.hp627491, r := 316483, t := 396049, hrt := by decide, hc1 := Block50944.hc1627491, hpExp := Block50944.hpExp627491, ht := by decide },
  { original := ⟨51028, by norm_num⟩, p := 627491, hp := Block50944.hp627491, r := 565409, t := 319746, hrt := by decide, hc1 := Block50944.hc1627491, hpExp := Block50944.hpExp627491, ht := by decide },
  { original := ⟨51029, by norm_num⟩, p := 627611, hp := Block50944.hp627611, r := 436383, t := 35971, hrt := by decide, hc1 := Block50944.hc1627611, hpExp := Block50944.hpExp627611, ht := by decide },
  { original := ⟨51030, by norm_num⟩, p := 627637, hp := Block50944.hp627637, r := 353324, t := 130476, hrt := by decide, hc1 := Block50944.hc1627637, hpExp := Block50944.hpExp627637, ht := by decide },
  { original := ⟨51031, by norm_num⟩, p := 627643, hp := Block50944.hp627643, r := 135648, t := 299274, hrt := by decide, hc1 := Block50944.hc1627643, hpExp := Block50944.hpExp627643, ht := by decide },
  { original := ⟨51032, by norm_num⟩, p := 627659, hp := Block50944.hp627659, r := 348961, t := 543004, hrt := by decide, hc1 := Block50944.hc1627659, hpExp := Block50944.hpExp627659, ht := by decide },
  { original := ⟨51033, by norm_num⟩, p := 627659, hp := Block50944.hp627659, r := 419914, t := 606392, hrt := by decide, hc1 := Block50944.hc1627659, hpExp := Block50944.hpExp627659, ht := by decide },
  { original := ⟨51034, by norm_num⟩, p := 627659, hp := Block50944.hp627659, r := 497336, t := 105922, hrt := by decide, hc1 := Block50944.hc1627659, hpExp := Block50944.hpExp627659, ht := by decide },
  { original := ⟨51035, by norm_num⟩, p := 627661, hp := Block50944.hp627661, r := 49653, t := 71719, hrt := by decide, hc1 := Block50944.hc1627661, hpExp := Block50944.hpExp627661, ht := by decide },
  { original := ⟨51036, by norm_num⟩, p := 627673, hp := Block50944.hp627673, r := 107681, t := 416086, hrt := by decide, hc1 := Block50944.hc1627673, hpExp := Block50944.hpExp627673, ht := by decide },
  { original := ⟨51037, by norm_num⟩, p := 627709, hp := Block50944.hp627709, r := 109509, t := 58222, hrt := by decide, hc1 := Block50944.hc1627709, hpExp := Block50944.hpExp627709, ht := by decide },
  { original := ⟨51038, by norm_num⟩, p := 627721, hp := Block50944.hp627721, r := 24645, t := 324553, hrt := by decide, hc1 := Block50944.hc1627721, hpExp := Block50944.hpExp627721, ht := by decide },
  { original := ⟨51039, by norm_num⟩, p := 627749, hp := Block50944.hp627749, r := 265503, t := 202914, hrt := by decide, hc1 := Block50944.hc1627749, hpExp := Block50944.hpExp627749, ht := by decide },
  { original := ⟨51040, by norm_num⟩, p := 627773, hp := Block50944.hp627773, r := 116285, t := 600650, hrt := by decide, hc1 := Block50944.hc1627773, hpExp := Block50944.hpExp627773, ht := by decide },
  { original := ⟨51041, by norm_num⟩, p := 627787, hp := Block50944.hp627787, r := 105181, t := 465164, hrt := by decide, hc1 := Block50944.hc1627787, hpExp := Block50944.hpExp627787, ht := by decide },
  { original := ⟨51042, by norm_num⟩, p := 627787, hp := Block50944.hp627787, r := 454867, t := 136640, hrt := by decide, hc1 := Block50944.hc1627787, hpExp := Block50944.hpExp627787, ht := by decide },
  { original := ⟨51043, by norm_num⟩, p := 627787, hp := Block50944.hp627787, r := 466859, t := 25983, hrt := by decide, hc1 := Block50944.hc1627787, hpExp := Block50944.hpExp627787, ht := by decide },
  { original := ⟨51044, by norm_num⟩, p := 627791, hp := Block50944.hp627791, r := 175186, t := 217687, hrt := by decide, hc1 := Block50944.hc1627791, hpExp := Block50944.hpExp627791, ht := by decide },
  { original := ⟨51045, by norm_num⟩, p := 627797, hp := Block50944.hp627797, r := 592771, t := 293396, hrt := by decide, hc1 := Block50944.hc1627797, hpExp := Block50944.hpExp627797, ht := by decide },
  { original := ⟨51046, by norm_num⟩, p := 627841, hp := Block50944.hp627841, r := 308354, t := 103793, hrt := by decide, hc1 := Block50944.hc1627841, hpExp := Block50944.hpExp627841, ht := by decide },
  { original := ⟨51047, by norm_num⟩, p := 627901, hp := Block50944.hp627901, r := 531431, t := 145401, hrt := by decide, hc1 := Block50944.hc1627901, hpExp := Block50944.hpExp627901, ht := by decide },
  { original := ⟨51048, by norm_num⟩, p := 627901, hp := Block50944.hp627901, r := 573389, t := 78091, hrt := by decide, hc1 := Block50944.hc1627901, hpExp := Block50944.hpExp627901, ht := by decide },
  { original := ⟨51049, by norm_num⟩, p := 627901, hp := Block50944.hp627901, r := 620298, t := 404409, hrt := by decide, hc1 := Block50944.hc1627901, hpExp := Block50944.hpExp627901, ht := by decide },
  { original := ⟨51050, by norm_num⟩, p := 627911, hp := Block50944.hp627911, r := 20772, t := 442102, hrt := by decide, hc1 := Block50944.hc1627911, hpExp := Block50944.hpExp627911, ht := by decide },
  { original := ⟨51051, by norm_num⟩, p := 627911, hp := Block50944.hp627911, r := 458421, t := 59533, hrt := by decide, hc1 := Block50944.hc1627911, hpExp := Block50944.hpExp627911, ht := by decide },
  { original := ⟨51052, by norm_num⟩, p := 627911, hp := Block50944.hp627911, r := 582836, t := 126276, hrt := by decide, hc1 := Block50944.hc1627911, hpExp := Block50944.hpExp627911, ht := by decide },
  { original := ⟨51053, by norm_num⟩, p := 627947, hp := Block50944.hp627947, r := 224197, t := 344607, hrt := by decide, hc1 := Block50944.hc1627947, hpExp := Block50944.hpExp627947, ht := by decide },
  { original := ⟨51054, by norm_num⟩, p := 627961, hp := Block50944.hp627961, r := 15874, t := 199194, hrt := by decide, hc1 := Block50944.hc1627961, hpExp := Block50944.hpExp627961, ht := by decide },
  { original := ⟨51055, by norm_num⟩, p := 627973, hp := Block50944.hp627973, r := 583312, t := 39344, hrt := by decide, hc1 := Block50944.hc1627973, hpExp := Block50944.hpExp627973, ht := by decide },
  { original := ⟨51056, by norm_num⟩, p := 628021, hp := Block50944.hp628021, r := 46263, t := 331152, hrt := by decide, hc1 := Block50944.hc1628021, hpExp := Block50944.hpExp628021, ht := by decide },
  { original := ⟨51057, by norm_num⟩, p := 628021, hp := Block50944.hp628021, r := 334082, t := 368504, hrt := by decide, hc1 := Block50944.hc1628021, hpExp := Block50944.hpExp628021, ht := by decide },
  { original := ⟨51058, by norm_num⟩, p := 628021, hp := Block50944.hp628021, r := 373954, t := 556386, hrt := by decide, hc1 := Block50944.hc1628021, hpExp := Block50944.hpExp628021, ht := by decide },
  { original := ⟨51059, by norm_num⟩, p := 628037, hp := Block50944.hp628037, r := 532574, t := 477753, hrt := by decide, hc1 := Block50944.hc1628037, hpExp := Block50944.hpExp628037, ht := by decide },
  { original := ⟨51060, by norm_num⟩, p := 628049, hp := Block50944.hp628049, r := 232583, t := 479409, hrt := by decide, hc1 := Block50944.hc1628049, hpExp := Block50944.hpExp628049, ht := by decide },
  { original := ⟨51061, by norm_num⟩, p := 628049, hp := Block50944.hp628049, r := 333966, t := 475782, hrt := by decide, hc1 := Block50944.hc1628049, hpExp := Block50944.hpExp628049, ht := by decide },
  { original := ⟨51062, by norm_num⟩, p := 628049, hp := Block50944.hp628049, r := 415221, t := 300907, hrt := by decide, hc1 := Block50944.hc1628049, hpExp := Block50944.hpExp628049, ht := by decide },
  { original := ⟨51063, by norm_num⟩, p := 628051, hp := Block50944.hp628051, r := 32183, t := 469353, hrt := by decide, hc1 := Block50944.hc1628051, hpExp := Block50944.hpExp628051, ht := by decide },
  { original := ⟨51064, by norm_num⟩, p := 628057, hp := Block50944.hp628057, r := 90536, t := 69499, hrt := by decide, hc1 := Block50944.hc1628057, hpExp := Block50944.hpExp628057, ht := by decide },
  { original := ⟨51065, by norm_num⟩, p := 628057, hp := Block50944.hp628057, r := 230724, t := 187646, hrt := by decide, hc1 := Block50944.hc1628057, hpExp := Block50944.hpExp628057, ht := by decide },
  { original := ⟨51066, by norm_num⟩, p := 628057, hp := Block50944.hp628057, r := 620813, t := 370912, hrt := by decide, hc1 := Block50944.hc1628057, hpExp := Block50944.hpExp628057, ht := by decide },
  { original := ⟨51067, by norm_num⟩, p := 628063, hp := Block50944.hp628063, r := 372035, t := 164045, hrt := by decide, hc1 := Block50944.hc1628063, hpExp := Block50944.hpExp628063, ht := by decide },
  { original := ⟨51068, by norm_num⟩, p := 628093, hp := Block50944.hp628093, r := 136023, t := 22766, hrt := by decide, hc1 := Block50944.hc1628093, hpExp := Block50944.hpExp628093, ht := by decide },
  { original := ⟨51069, by norm_num⟩, p := 628127, hp := Block50944.hp628127, r := 397810, t := 346285, hrt := by decide, hc1 := Block50944.hc1628127, hpExp := Block50944.hpExp628127, ht := by decide },
  { original := ⟨51070, by norm_num⟩, p := 628139, hp := Block50944.hp628139, r := 178249, t := 122203, hrt := by decide, hc1 := Block50944.hc1628139, hpExp := Block50944.hpExp628139, ht := by decide },
  { original := ⟨51071, by norm_num⟩, p := 628139, hp := Block50944.hp628139, r := 354792, t := 244180, hrt := by decide, hc1 := Block50944.hc1628139, hpExp := Block50944.hpExp628139, ht := by decide },
  { original := ⟨51072, by norm_num⟩, p := 628139, hp := Block50944.hp628139, r := 561282, t := 261756, hrt := by decide, hc1 := Block50944.hc1628139, hpExp := Block50944.hpExp628139, ht := by decide },
  { original := ⟨51073, by norm_num⟩, p := 628171, hp := Block50944.hp628171, r := 256155, t := 371146, hrt := by decide, hc1 := Block50944.hc1628171, hpExp := Block50944.hpExp628171, ht := by decide },
  { original := ⟨51074, by norm_num⟩, p := 628193, hp := Block50944.hp628193, r := 140036, t := 501335, hrt := by decide, hc1 := Block50944.hc1628193, hpExp := Block50944.hpExp628193, ht := by decide },
  { original := ⟨51075, by norm_num⟩, p := 628217, hp := Block50944.hp628217, r := 279633, t := 46639, hrt := by decide, hc1 := Block50944.hc1628217, hpExp := Block50944.hpExp628217, ht := by decide },
  { original := ⟨51076, by norm_num⟩, p := 628217, hp := Block50944.hp628217, r := 364141, t := 140670, hrt := by decide, hc1 := Block50944.hc1628217, hpExp := Block50944.hpExp628217, ht := by decide },
  { original := ⟨51077, by norm_num⟩, p := 628217, hp := Block50944.hp628217, r := 517697, t := 440908, hrt := by decide, hc1 := Block50944.hc1628217, hpExp := Block50944.hpExp628217, ht := by decide },
  { original := ⟨51078, by norm_num⟩, p := 628219, hp := Block50944.hp628219, r := 434810, t := 522216, hrt := by decide, hc1 := Block50944.hc1628219, hpExp := Block50944.hpExp628219, ht := by decide },
  { original := ⟨51079, by norm_num⟩, p := 628267, hp := Block50944.hp628267, r := 490096, t := 253108, hrt := by decide, hc1 := Block50944.hc1628267, hpExp := Block50944.hpExp628267, ht := by decide },
  { original := ⟨51080, by norm_num⟩, p := 628289, hp := Block50944.hp628289, r := 140817, t := 100923, hrt := by decide, hc1 := Block50944.hc1628289, hpExp := Block50944.hpExp628289, ht := by decide },
  { original := ⟨51081, by norm_num⟩, p := 628301, hp := Block50944.hp628301, r := 60858, t := 426478, hrt := by decide, hc1 := Block50944.hc1628301, hpExp := Block50944.hpExp628301, ht := by decide },
  { original := ⟨51082, by norm_num⟩, p := 628301, hp := Block50944.hp628301, r := 464824, t := 262790, hrt := by decide, hc1 := Block50944.hc1628301, hpExp := Block50944.hpExp628301, ht := by decide },
  { original := ⟨51083, by norm_num⟩, p := 628301, hp := Block50944.hp628301, r := 482425, t := 567334, hrt := by decide, hc1 := Block50944.hc1628301, hpExp := Block50944.hpExp628301, ht := by decide },
  { original := ⟨51084, by norm_num⟩, p := 628319, hp := Block50944.hp628319, r := 299670, t := 89296, hrt := by decide, hc1 := Block50944.hc1628319, hpExp := Block50944.hpExp628319, ht := by decide },
  { original := ⟨51085, by norm_num⟩, p := 628319, hp := Block50944.hp628319, r := 372024, t := 27025, hrt := by decide, hc1 := Block50944.hc1628319, hpExp := Block50944.hpExp628319, ht := by decide },
  { original := ⟨51086, by norm_num⟩, p := 628319, hp := Block50944.hp628319, r := 477556, t := 511998, hrt := by decide, hc1 := Block50944.hc1628319, hpExp := Block50944.hpExp628319, ht := by decide },
  { original := ⟨51087, by norm_num⟩, p := 628357, hp := Block50944.hp628357, r := 4641, t := 354090, hrt := by decide, hc1 := Block50944.hc1628357, hpExp := Block50944.hpExp628357, ht := by decide },
  { original := ⟨51088, by norm_num⟩, p := 628357, hp := Block50944.hp628357, r := 408513, t := 164988, hrt := by decide, hc1 := Block50944.hc1628357, hpExp := Block50944.hpExp628357, ht := by decide },
  { original := ⟨51089, by norm_num⟩, p := 628357, hp := Block50944.hp628357, r := 425375, t := 109279, hrt := by decide, hc1 := Block50944.hc1628357, hpExp := Block50944.hpExp628357, ht := by decide },
  { original := ⟨51090, by norm_num⟩, p := 628363, hp := Block50944.hp628363, r := 14792, t := 623020, hrt := by decide, hc1 := Block50944.hc1628363, hpExp := Block50944.hpExp628363, ht := by decide },
  { original := ⟨51091, by norm_num⟩, p := 628363, hp := Block50944.hp628363, r := 330862, t := 110615, hrt := by decide, hc1 := Block50944.hc1628363, hpExp := Block50944.hpExp628363, ht := by decide },
  { original := ⟨51092, by norm_num⟩, p := 628363, hp := Block50944.hp628363, r := 433819, t := 523091, hrt := by decide, hc1 := Block50944.hc1628363, hpExp := Block50944.hpExp628363, ht := by decide },
  { original := ⟨51093, by norm_num⟩, p := 628373, hp := Block50944.hp628373, r := 44614, t := 365875, hrt := by decide, hc1 := Block50944.hc1628373, hpExp := Block50944.hpExp628373, ht := by decide },
  { original := ⟨51094, by norm_num⟩, p := 628373, hp := Block50944.hp628373, r := 546678, t := 48860, hrt := by decide, hc1 := Block50944.hc1628373, hpExp := Block50944.hpExp628373, ht := by decide },
  { original := ⟨51095, by norm_num⟩, p := 628373, hp := Block50944.hp628373, r := 582214, t := 213638, hrt := by decide, hc1 := Block50944.hc1628373, hpExp := Block50944.hpExp628373, ht := by decide },
  { original := ⟨51096, by norm_num⟩, p := 628379, hp := Block50944.hp628379, r := 175487, t := 557347, hrt := by decide, hc1 := Block50944.hc1628379, hpExp := Block50944.hpExp628379, ht := by decide },
  { original := ⟨51097, by norm_num⟩, p := 628391, hp := Block50944.hp628391, r := 164466, t := 394681, hrt := by decide, hc1 := Block50944.hc1628391, hpExp := Block50944.hpExp628391, ht := by decide },
  { original := ⟨51098, by norm_num⟩, p := 628391, hp := Block50944.hp628391, r := 511054, t := 142170, hrt := by decide, hc1 := Block50944.hc1628391, hpExp := Block50944.hpExp628391, ht := by decide },
  { original := ⟨51099, by norm_num⟩, p := 628391, hp := Block50944.hp628391, r := 531241, t := 91540, hrt := by decide, hc1 := Block50944.hc1628391, hpExp := Block50944.hpExp628391, ht := by decide },
  { original := ⟨51100, by norm_num⟩, p := 628423, hp := Block50944.hp628423, r := 24147, t := 435795, hrt := by decide, hc1 := Block50944.hc1628423, hpExp := Block50944.hpExp628423, ht := by decide },
  { original := ⟨51101, by norm_num⟩, p := 628427, hp := Block50944.hp628427, r := 26715, t := 473486, hrt := by decide, hc1 := Block50944.hc1628427, hpExp := Block50944.hpExp628427, ht := by decide },
  { original := ⟨51102, by norm_num⟩, p := 628447, hp := Block50944.hp628447, r := 148503, t := 115027, hrt := by decide, hc1 := Block50944.hc1628447, hpExp := Block50944.hpExp628447, ht := by decide },
  { original := ⟨51103, by norm_num⟩, p := 628487, hp := Block50944.hp628487, r := 206010, t := 331552, hrt := by decide, hc1 := Block50944.hc1628487, hpExp := Block50944.hpExp628487, ht := by decide },
  { original := ⟨51104, by norm_num⟩, p := 628493, hp := Block50944.hp628493, r := 72216, t := 188550, hrt := by decide, hc1 := Block50944.hc1628493, hpExp := Block50944.hpExp628493, ht := by decide },
  { original := ⟨51105, by norm_num⟩, p := 628499, hp := Block50944.hp628499, r := 416061, t := 89164, hrt := by decide, hc1 := Block50944.hc1628499, hpExp := Block50944.hpExp628499, ht := by decide },
  { original := ⟨51106, by norm_num⟩, p := 628547, hp := Block50944.hp628547, r := 202220, t := 371130, hrt := by decide, hc1 := Block50944.hc1628547, hpExp := Block50944.hpExp628547, ht := by decide },
  { original := ⟨51107, by norm_num⟩, p := 628561, hp := Block50944.hp628561, r := 341201, t := 265577, hrt := by decide, hc1 := Block50944.hc1628561, hpExp := Block50944.hpExp628561, ht := by decide },
  { original := ⟨51108, by norm_num⟩, p := 628583, hp := Block50944.hp628583, r := 104051, t := 44409, hrt := by decide, hc1 := Block50944.hc1628583, hpExp := Block50944.hpExp628583, ht := by decide },
  { original := ⟨51109, by norm_num⟩, p := 628651, hp := Block50944.hp628651, r := 65508, t := 487961, hrt := by decide, hc1 := Block50944.hc1628651, hpExp := Block50944.hpExp628651, ht := by decide },
  { original := ⟨51110, by norm_num⟩, p := 628651, hp := Block50944.hp628651, r := 437126, t := 564683, hrt := by decide, hc1 := Block50944.hc1628651, hpExp := Block50944.hpExp628651, ht := by decide },
  { original := ⟨51111, by norm_num⟩, p := 628651, hp := Block50944.hp628651, r := 568723, t := 204658, hrt := by decide, hc1 := Block50944.hc1628651, hpExp := Block50944.hpExp628651, ht := by decide },
  { original := ⟨51112, by norm_num⟩, p := 628673, hp := Block50944.hp628673, r := 157273, t := 306317, hrt := by decide, hc1 := Block50944.hc1628673, hpExp := Block50944.hpExp628673, ht := by decide },
  { original := ⟨51113, by norm_num⟩, p := 628673, hp := Block50944.hp628673, r := 270483, t := 585373, hrt := by decide, hc1 := Block50944.hc1628673, hpExp := Block50944.hpExp628673, ht := by decide },
  { original := ⟨51114, by norm_num⟩, p := 628673, hp := Block50944.hp628673, r := 273880, t := 365656, hrt := by decide, hc1 := Block50944.hc1628673, hpExp := Block50944.hpExp628673, ht := by decide },
  { original := ⟨51115, by norm_num⟩, p := 628679, hp := Block50944.hp628679, r := 343776, t := 474021, hrt := by decide, hc1 := Block50944.hc1628679, hpExp := Block50944.hpExp628679, ht := by decide },
  { original := ⟨51116, by norm_num⟩, p := 628679, hp := Block50944.hp628679, r := 538544, t := 327145, hrt := by decide, hc1 := Block50944.hc1628679, hpExp := Block50944.hpExp628679, ht := by decide },
  { original := ⟨51117, by norm_num⟩, p := 628679, hp := Block50944.hp628679, r := 560633, t := 456192, hrt := by decide, hc1 := Block50944.hc1628679, hpExp := Block50944.hpExp628679, ht := by decide },
  { original := ⟨51118, by norm_num⟩, p := 628687, hp := Block50944.hp628687, r := 545907, t := 286764, hrt := by decide, hc1 := Block50944.hc1628687, hpExp := Block50944.hpExp628687, ht := by decide },
  { original := ⟨51119, by norm_num⟩, p := 628699, hp := Block50944.hp628699, r := 386773, t := 618724, hrt := by decide, hc1 := Block50944.hc1628699, hpExp := Block50944.hpExp628699, ht := by decide },
  { original := ⟨51120, by norm_num⟩, p := 628753, hp := Block50944.hp628753, r := 231961, t := 341685, hrt := by decide, hc1 := Block50944.hc1628753, hpExp := Block50944.hpExp628753, ht := by decide },
  { original := ⟨51121, by norm_num⟩, p := 628757, hp := Block50944.hp628757, r := 150645, t := 42498, hrt := by decide, hc1 := Block50944.hc1628757, hpExp := Block50944.hpExp628757, ht := by decide },
  { original := ⟨51122, by norm_num⟩, p := 628781, hp := Block50944.hp628781, r := 415268, t := 124087, hrt := by decide, hc1 := Block50944.hc1628781, hpExp := Block50944.hpExp628781, ht := by decide },
  { original := ⟨51123, by norm_num⟩, p := 628783, hp := Block50944.hp628783, r := 364602, t := 438718, hrt := by decide, hc1 := Block50944.hc1628783, hpExp := Block50944.hpExp628783, ht := by decide },
  { original := ⟨51124, by norm_num⟩, p := 628787, hp := Block50944.hp628787, r := 179203, t := 74633, hrt := by decide, hc1 := Block50944.hc1628787, hpExp := Block50944.hpExp628787, ht := by decide },
  { original := ⟨51125, by norm_num⟩, p := 628799, hp := Block50944.hp628799, r := 34993, t := 617244, hrt := by decide, hc1 := Block50944.hc1628799, hpExp := Block50944.hpExp628799, ht := by decide },
  { original := ⟨51126, by norm_num⟩, p := 628801, hp := Block50944.hp628801, r := 315273, t := 555681, hrt := by decide, hc1 := Block50944.hc1628801, hpExp := Block50944.hpExp628801, ht := by decide },
  { original := ⟨51127, by norm_num⟩, p := 628841, hp := Block50944.hp628841, r := 39521, t := 127006, hrt := by decide, hc1 := Block50944.hc1628841, hpExp := Block50944.hpExp628841, ht := by decide },
  { original := ⟨51128, by norm_num⟩, p := 628861, hp := Block50944.hp628861, r := 185940, t := 118442, hrt := by decide, hc1 := Block50944.hc1628861, hpExp := Block50944.hpExp628861, ht := by decide },
  { original := ⟨51129, by norm_num⟩, p := 628861, hp := Block50944.hp628861, r := 317931, t := 593343, hrt := by decide, hc1 := Block50944.hc1628861, hpExp := Block50944.hpExp628861, ht := by decide },
  { original := ⟨51130, by norm_num⟩, p := 628861, hp := Block50944.hp628861, r := 539658, t := 545937, hrt := by decide, hc1 := Block50944.hc1628861, hpExp := Block50944.hpExp628861, ht := by decide },
  { original := ⟨51131, by norm_num⟩, p := 628877, hp := Block50944.hp628877, r := 24962, t := 65262, hrt := by decide, hc1 := Block50944.hc1628877, hpExp := Block50944.hpExp628877, ht := by decide },
  { original := ⟨51132, by norm_num⟩, p := 628909, hp := Block50944.hp628909, r := 156721, t := 19811, hrt := by decide, hc1 := Block50944.hc1628909, hpExp := Block50944.hpExp628909, ht := by decide },
  { original := ⟨51133, by norm_num⟩, p := 628913, hp := Block50944.hp628913, r := 388306, t := 390573, hrt := by decide, hc1 := Block50944.hc1628913, hpExp := Block50944.hpExp628913, ht := by decide },
  { original := ⟨51134, by norm_num⟩, p := 628921, hp := Block50944.hp628921, r := 254509, t := 620784, hrt := by decide, hc1 := Block50944.hc1628921, hpExp := Block50944.hpExp628921, ht := by decide },
  { original := ⟨51135, by norm_num⟩, p := 628939, hp := Block50944.hp628939, r := 32263, t := 590608, hrt := by decide, hc1 := Block50944.hc1628939, hpExp := Block50944.hpExp628939, ht := by decide },
  { original := ⟨51136, by norm_num⟩, p := 628973, hp := Block50944.hp628973, r := 172935, t := 149613, hrt := by decide, hc1 := Block50944.hc1628973, hpExp := Block50944.hpExp628973, ht := by decide },
  { original := ⟨51137, by norm_num⟩, p := 628997, hp := Block50944.hp628997, r := 73700, t := 292213, hrt := by decide, hc1 := Block50944.hc1628997, hpExp := Block50944.hpExp628997, ht := by decide },
  { original := ⟨51138, by norm_num⟩, p := 629003, hp := Block50944.hp629003, r := 211922, t := 16449, hrt := by decide, hc1 := Block50944.hc1629003, hpExp := Block50944.hpExp629003, ht := by decide },
  { original := ⟨51139, by norm_num⟩, p := 629009, hp := Block50944.hp629009, r := 437640, t := 416896, hrt := by decide, hc1 := Block50944.hc1629009, hpExp := Block50944.hpExp629009, ht := by decide },
  { original := ⟨51140, by norm_num⟩, p := 629011, hp := Block50944.hp629011, r := 62526, t := 145464, hrt := by decide, hc1 := Block50944.hc1629011, hpExp := Block50944.hpExp629011, ht := by decide },
  { original := ⟨51141, by norm_num⟩, p := 629023, hp := Block50944.hp629023, r := 382162, t := 215948, hrt := by decide, hc1 := Block50944.hc1629023, hpExp := Block50944.hpExp629023, ht := by decide },
  { original := ⟨51142, by norm_num⟩, p := 629029, hp := Block50944.hp629029, r := 389277, t := 157189, hrt := by decide, hc1 := Block50944.hc1629029, hpExp := Block50944.hpExp629029, ht := by decide },
  { original := ⟨51143, by norm_num⟩, p := 629059, hp := Block50944.hp629059, r := 360504, t := 316940, hrt := by decide, hc1 := Block50944.hc1629059, hpExp := Block50944.hpExp629059, ht := by decide },
  { original := ⟨51144, by norm_num⟩, p := 629081, hp := Block50944.hp629081, r := 408964, t := 132616, hrt := by decide, hc1 := Block50944.hc1629081, hpExp := Block50944.hpExp629081, ht := by decide },
  { original := ⟨51145, by norm_num⟩, p := 629113, hp := Block50944.hp629113, r := 295755, t := 3740, hrt := by decide, hc1 := Block50944.hc1629113, hpExp := Block50944.hpExp629113, ht := by decide },
  { original := ⟨51146, by norm_num⟩, p := 629113, hp := Block50944.hp629113, r := 375771, t := 235135, hrt := by decide, hc1 := Block50944.hc1629113, hpExp := Block50944.hpExp629113, ht := by decide },
  { original := ⟨51147, by norm_num⟩, p := 629113, hp := Block50944.hp629113, r := 541267, t := 390238, hrt := by decide, hc1 := Block50944.hc1629113, hpExp := Block50944.hpExp629113, ht := by decide },
  { original := ⟨51148, by norm_num⟩, p := 629137, hp := Block50944.hp629137, r := 314051, t := 149069, hrt := by decide, hc1 := Block50944.hc1629137, hpExp := Block50944.hpExp629137, ht := by decide },
  { original := ⟨51149, by norm_num⟩, p := 629137, hp := Block50944.hp629137, r := 505040, t := 571565, hrt := by decide, hc1 := Block50944.hc1629137, hpExp := Block50944.hpExp629137, ht := by decide },
  { original := ⟨51150, by norm_num⟩, p := 629137, hp := Block50944.hp629137, r := 617625, t := 537640, hrt := by decide, hc1 := Block50944.hc1629137, hpExp := Block50944.hpExp629137, ht := by decide },
  { original := ⟨51151, by norm_num⟩, p := 629143, hp := Block50944.hp629143, r := 297516, t := 592091, hrt := by decide, hc1 := Block50944.hc1629143, hpExp := Block50944.hpExp629143, ht := by decide },
  { original := ⟨51152, by norm_num⟩, p := 629171, hp := Block50944.hp629171, r := 539588, t := 282257, hrt := by decide, hc1 := Block50944.hc1629171, hpExp := Block50944.hpExp629171, ht := by decide },
  { original := ⟨51153, by norm_num⟩, p := 629203, hp := Block50944.hp629203, r := 106534, t := 115693, hrt := by decide, hc1 := Block50944.hc1629203, hpExp := Block50944.hpExp629203, ht := by decide },
  { original := ⟨51154, by norm_num⟩, p := 629371, hp := Block50944.hp629371, r := 405886, t := 237401, hrt := by decide, hc1 := Block50944.hc1629371, hpExp := Block50944.hpExp629371, ht := by decide },
  { original := ⟨51155, by norm_num⟩, p := 629371, hp := Block50944.hp629371, r := 526180, t := 453765, hrt := by decide, hc1 := Block50944.hc1629371, hpExp := Block50944.hpExp629371, ht := by decide },
  { original := ⟨51156, by norm_num⟩, p := 629371, hp := Block50944.hp629371, r := 570264, t := 567576, hrt := by decide, hc1 := Block50944.hc1629371, hpExp := Block50944.hpExp629371, ht := by decide },
  { original := ⟨51157, by norm_num⟩, p := 629381, hp := Block50944.hp629381, r := 528830, t := 367289, hrt := by decide, hc1 := Block50944.hc1629381, hpExp := Block50944.hpExp629381, ht := by decide },
  { original := ⟨51158, by norm_num⟩, p := 629383, hp := Block50944.hp629383, r := 10324, t := 5449, hrt := by decide, hc1 := Block50944.hc1629383, hpExp := Block50944.hpExp629383, ht := by decide },
  { original := ⟨51159, by norm_num⟩, p := 629383, hp := Block50944.hp629383, r := 535748, t := 601466, hrt := by decide, hc1 := Block50944.hc1629383, hpExp := Block50944.hpExp629383, ht := by decide },
  { original := ⟨51160, by norm_num⟩, p := 629383, hp := Block50944.hp629383, r := 605077, t := 22468, hrt := by decide, hc1 := Block50944.hc1629383, hpExp := Block50944.hpExp629383, ht := by decide },
  { original := ⟨51161, by norm_num⟩, p := 629401, hp := Block50944.hp629401, r := 337347, t := 321257, hrt := by decide, hc1 := Block50944.hc1629401, hpExp := Block50944.hpExp629401, ht := by decide },
  { original := ⟨51162, by norm_num⟩, p := 629417, hp := Block50944.hp629417, r := 555828, t := 351151, hrt := by decide, hc1 := Block50944.hc1629417, hpExp := Block50944.hpExp629417, ht := by decide },
  { original := ⟨51163, by norm_num⟩, p := 629467, hp := Block50944.hp629467, r := 599685, t := 530407, hrt := by decide, hc1 := Block50944.hc1629467, hpExp := Block50944.hpExp629467, ht := by decide },
  { original := ⟨51164, by norm_num⟩, p := 629491, hp := Block50944.hp629491, r := 192595, t := 141180, hrt := by decide, hc1 := Block50944.hc1629491, hpExp := Block50944.hpExp629491, ht := by decide },
  { original := ⟨51165, by norm_num⟩, p := 629509, hp := Block50944.hp629509, r := 193824, t := 152182, hrt := by decide, hc1 := Block50944.hc1629509, hpExp := Block50944.hpExp629509, ht := by decide },
  { original := ⟨51166, by norm_num⟩, p := 629513, hp := Block50944.hp629513, r := 87899, t := 103478, hrt := by decide, hc1 := Block50944.hc1629513, hpExp := Block50944.hpExp629513, ht := by decide },
  { original := ⟨51167, by norm_num⟩, p := 629537, hp := Block50944.hp629537, r := 259275, t := 367544, hrt := by decide, hc1 := Block50944.hc1629537, hpExp := Block50944.hpExp629537, ht := by decide },
  { original := ⟨51168, by norm_num⟩, p := 629537, hp := Block50944.hp629537, r := 263634, t := 34452, hrt := by decide, hc1 := Block50944.hc1629537, hpExp := Block50944.hpExp629537, ht := by decide },
  { original := ⟨51169, by norm_num⟩, p := 629537, hp := Block50944.hp629537, r := 405288, t := 227541, hrt := by decide, hc1 := Block50944.hc1629537, hpExp := Block50944.hpExp629537, ht := by decide },
  { original := ⟨51170, by norm_num⟩, p := 629567, hp := Block50944.hp629567, r := 136851, t := 501983, hrt := by decide, hc1 := Block50944.hc1629567, hpExp := Block50944.hpExp629567, ht := by decide },
  { original := ⟨51171, by norm_num⟩, p := 629567, hp := Block50944.hp629567, r := 241567, t := 56626, hrt := by decide, hc1 := Block50944.hc1629567, hpExp := Block50944.hpExp629567, ht := by decide },
  { original := ⟨51172, by norm_num⟩, p := 629567, hp := Block50944.hp629567, r := 610120, t := 70958, hrt := by decide, hc1 := Block50944.hc1629567, hpExp := Block50944.hpExp629567, ht := by decide },
  { original := ⟨51173, by norm_num⟩, p := 629569, hp := Block50944.hp629569, r := 269413, t := 29505, hrt := by decide, hc1 := Block50944.hc1629569, hpExp := Block50944.hpExp629569, ht := by decide },
  { original := ⟨51174, by norm_num⟩, p := 629591, hp := Block50944.hp629591, r := 481042, t := 514704, hrt := by decide, hc1 := Block50944.hc1629591, hpExp := Block50944.hpExp629591, ht := by decide },
  { original := ⟨51175, by norm_num⟩, p := 629593, hp := Block50944.hp629593, r := 574698, t := 481702, hrt := by decide, hc1 := Block50944.hc1629593, hpExp := Block50944.hpExp629593, ht := by decide },
  { original := ⟨51176, by norm_num⟩, p := 629609, hp := Block50944.hp629609, r := 189225, t := 368632, hrt := by decide, hc1 := Block50944.hc1629609, hpExp := Block50944.hpExp629609, ht := by decide },
  { original := ⟨51177, by norm_num⟩, p := 629623, hp := Block50944.hp629623, r := 515096, t := 505642, hrt := by decide, hc1 := Block50944.hc1629623, hpExp := Block50944.hpExp629623, ht := by decide },
  { original := ⟨51178, by norm_num⟩, p := 629653, hp := Block50944.hp629653, r := 227413, t := 29832, hrt := by decide, hc1 := Block50944.hc1629653, hpExp := Block50944.hpExp629653, ht := by decide },
  { original := ⟨51179, by norm_num⟩, p := 629653, hp := Block50944.hp629653, r := 336725, t := 37549, hrt := by decide, hc1 := Block50944.hc1629653, hpExp := Block50944.hpExp629653, ht := by decide },
  { original := ⟨51180, by norm_num⟩, p := 629653, hp := Block50944.hp629653, r := 568567, t := 562272, hrt := by decide, hc1 := Block50944.hc1629653, hpExp := Block50944.hpExp629653, ht := by decide },
  { original := ⟨51181, by norm_num⟩, p := 629683, hp := Block50944.hp629683, r := 196571, t := 356065, hrt := by decide, hc1 := Block50944.hc1629683, hpExp := Block50944.hpExp629683, ht := by decide },
  { original := ⟨51182, by norm_num⟩, p := 629687, hp := Block50944.hp629687, r := 600150, t := 333101, hrt := by decide, hc1 := Block50944.hc1629687, hpExp := Block50944.hpExp629687, ht := by decide },
  { original := ⟨51183, by norm_num⟩, p := 629689, hp := Block50944.hp629689, r := 584904, t := 580254, hrt := by decide, hc1 := Block50944.hc1629689, hpExp := Block50944.hpExp629689, ht := by decide },
  { original := ⟨51184, by norm_num⟩, p := 629711, hp := Block50944.hp629711, r := 372714, t := 138349, hrt := by decide, hc1 := Block50944.hc1629711, hpExp := Block50944.hpExp629711, ht := by decide },
  { original := ⟨51185, by norm_num⟩, p := 629743, hp := Block50944.hp629743, r := 62556, t := 622041, hrt := by decide, hc1 := Block50944.hc1629743, hpExp := Block50944.hpExp629743, ht := by decide },
  { original := ⟨51186, by norm_num⟩, p := 629743, hp := Block50944.hp629743, r := 76016, t := 96065, hrt := by decide, hc1 := Block50944.hc1629743, hpExp := Block50944.hpExp629743, ht := by decide },
  { original := ⟨51187, by norm_num⟩, p := 629743, hp := Block50944.hp629743, r := 98465, t := 541380, hrt := by decide, hc1 := Block50944.hc1629743, hpExp := Block50944.hpExp629743, ht := by decide },
  { original := ⟨51188, by norm_num⟩, p := 629747, hp := Block50944.hp629747, r := 98503, t := 27929, hrt := by decide, hc1 := Block50944.hc1629747, hpExp := Block50944.hpExp629747, ht := by decide },
  { original := ⟨51189, by norm_num⟩, p := 629747, hp := Block50944.hp629747, r := 139403, t := 96655, hrt := by decide, hc1 := Block50944.hc1629747, hpExp := Block50944.hpExp629747, ht := by decide },
  { original := ⟨51190, by norm_num⟩, p := 629747, hp := Block50944.hp629747, r := 140679, t := 505163, hrt := by decide, hc1 := Block50944.hc1629747, hpExp := Block50944.hpExp629747, ht := by decide },
  { original := ⟨51191, by norm_num⟩, p := 629767, hp := Block50944.hp629767, r := 391117, t := 363159, hrt := by decide, hc1 := Block50944.hc1629767, hpExp := Block50944.hpExp629767, ht := by decide },
  { original := ⟨51192, by norm_num⟩, p := 629767, hp := Block50944.hp629767, r := 408716, t := 127771, hrt := by decide, hc1 := Block50944.hc1629767, hpExp := Block50944.hpExp629767, ht := by decide },
  { original := ⟨51193, by norm_num⟩, p := 629767, hp := Block50944.hp629767, r := 491432, t := 138837, hrt := by decide, hc1 := Block50944.hc1629767, hpExp := Block50944.hpExp629767, ht := by decide },
  { original := ⟨51194, by norm_num⟩, p := 629773, hp := Block50944.hp629773, r := 139357, t := 238022, hrt := by decide, hc1 := Block50944.hc1629773, hpExp := Block50944.hpExp629773, ht := by decide },
  { original := ⟨51195, by norm_num⟩, p := 629773, hp := Block50944.hp629773, r := 151870, t := 615894, hrt := by decide, hc1 := Block50944.hc1629773, hpExp := Block50944.hpExp629773, ht := by decide },
  { original := ⟨51196, by norm_num⟩, p := 629773, hp := Block50944.hp629773, r := 217239, t := 405630, hrt := by decide, hc1 := Block50944.hc1629773, hpExp := Block50944.hpExp629773, ht := by decide },
  { original := ⟨51197, by norm_num⟩, p := 629779, hp := Block50944.hp629779, r := 461051, t := 502521, hrt := by decide, hc1 := Block50944.hc1629779, hpExp := Block50944.hpExp629779, ht := by decide },
  { original := ⟨51198, by norm_num⟩, p := 629803, hp := Block50944.hp629803, r := 533078, t := 307160, hrt := by decide, hc1 := Block50944.hc1629803, hpExp := Block50944.hpExp629803, ht := by decide },
  { original := ⟨51199, by norm_num⟩, p := 629843, hp := Block50944.hp629843, r := 432411, t := 553924, hrt := by decide, hc1 := Block50944.hc1629843, hpExp := Block50944.hpExp629843, ht := by decide },
  { original := ⟨51200, by norm_num⟩, p := 629873, hp := Block50944.hp629873, r := 98903, t := 616012, hrt := by decide, hc1 := Block50944.hc1629873, hpExp := Block50944.hpExp629873, ht := by decide },
  { original := ⟨51201, by norm_num⟩, p := 629873, hp := Block50944.hp629873, r := 224768, t := 235818, hrt := by decide, hc1 := Block50944.hc1629873, hpExp := Block50944.hpExp629873, ht := by decide },
  { original := ⟨51202, by norm_num⟩, p := 629873, hp := Block50944.hp629873, r := 523070, t := 407916, hrt := by decide, hc1 := Block50944.hc1629873, hpExp := Block50944.hpExp629873, ht := by decide },
  { original := ⟨51203, by norm_num⟩, p := 629897, hp := Block50944.hp629897, r := 190588, t := 54531, hrt := by decide, hc1 := Block50944.hc1629897, hpExp := Block50944.hpExp629897, ht := by decide },
  { original := ⟨51204, by norm_num⟩, p := 629897, hp := Block50944.hp629897, r := 556505, t := 597122, hrt := by decide, hc1 := Block50944.hc1629897, hpExp := Block50944.hpExp629897, ht := by decide },
  { original := ⟨51205, by norm_num⟩, p := 629897, hp := Block50944.hp629897, r := 584541, t := 608141, hrt := by decide, hc1 := Block50944.hc1629897, hpExp := Block50944.hpExp629897, ht := by decide },
  { original := ⟨51206, by norm_num⟩, p := 629921, hp := Block50944.hp629921, r := 296922, t := 320908, hrt := by decide, hc1 := Block50944.hc1629921, hpExp := Block50944.hpExp629921, ht := by decide },
  { original := ⟨51207, by norm_num⟩, p := 629927, hp := Block50944.hp629927, r := 22506, t := 173846, hrt := by decide, hc1 := Block50944.hc1629927, hpExp := Block50944.hpExp629927, ht := by decide },
  { original := ⟨51208, by norm_num⟩, p := 629963, hp := Block50944.hp629963, r := 248604, t := 70269, hrt := by decide, hc1 := Block50944.hc1629963, hpExp := Block50944.hpExp629963, ht := by decide },
  { original := ⟨51209, by norm_num⟩, p := 629963, hp := Block50944.hp629963, r := 261597, t := 392111, hrt := by decide, hc1 := Block50944.hc1629963, hpExp := Block50944.hpExp629963, ht := by decide },
  { original := ⟨51210, by norm_num⟩, p := 629963, hp := Block50944.hp629963, r := 534785, t := 167583, hrt := by decide, hc1 := Block50944.hc1629963, hpExp := Block50944.hpExp629963, ht := by decide },
  { original := ⟨51211, by norm_num⟩, p := 629977, hp := Block50944.hp629977, r := 163742, t := 162267, hrt := by decide, hc1 := Block50944.hc1629977, hpExp := Block50944.hpExp629977, ht := by decide },
  { original := ⟨51212, by norm_num⟩, p := 629977, hp := Block50944.hp629977, r := 240210, t := 102876, hrt := by decide, hc1 := Block50944.hc1629977, hpExp := Block50944.hpExp629977, ht := by decide },
  { original := ⟨51213, by norm_num⟩, p := 629977, hp := Block50944.hp629977, r := 279011, t := 364834, hrt := by decide, hc1 := Block50944.hc1629977, hpExp := Block50944.hpExp629977, ht := by decide },
  { original := ⟨51214, by norm_num⟩, p := 629987, hp := Block50944.hp629987, r := 628949, t := 246071, hrt := by decide, hc1 := Block50944.hc1629987, hpExp := Block50944.hpExp629987, ht := by decide },
  { original := ⟨51215, by norm_num⟩, p := 629989, hp := Block50944.hp629989, r := 25239, t := 16024, hrt := by decide, hc1 := Block50944.hc1629989, hpExp := Block50944.hpExp629989, ht := by decide },
  { original := ⟨51216, by norm_num⟩, p := 630017, hp := Block50944.hp630017, r := 392551, t := 196792, hrt := by decide, hc1 := Block50944.hc1630017, hpExp := Block50944.hpExp630017, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime50944 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert50944 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert50944_original : CertSeq 50944 cert50944 := by intro i; fin_cases i <;> rfl

theorem cert50944_rawRoot (i : Fin 256) : rawEval (cert50944 i).p (cert50944 i).r = 0 := by
  exact cert_rawRoot (cert50944 i)

@[simp] theorem prime50944_absNorm (i : Fin 256) :
    (prime50944 i).asIdeal.absNorm = (cert50944 i).p := by
  simp [prime50944]

@[simp] theorem prime50944_inertiaDeg (i : Fin 256) :
    (prime50944 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime50944]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert50944_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert50944_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime50944_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime50944_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
