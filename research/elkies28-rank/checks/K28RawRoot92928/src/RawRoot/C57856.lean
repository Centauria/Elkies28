import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block57856
theorem hp720299 : Nat.Prime 720299 := by norm_num
theorem hc1720299 : (K28Cubic.c1 : ZMod 720299) ≠ 0 := by decide
theorem hpExp720299 : ¬ 720299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 720299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp720301 : Nat.Prime 720301 := by norm_num
theorem hc1720301 : (K28Cubic.c1 : ZMod 720301) ≠ 0 := by decide
theorem hpExp720301 : ¬ 720301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 720301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp720361 : Nat.Prime 720361 := by norm_num
theorem hc1720361 : (K28Cubic.c1 : ZMod 720361) ≠ 0 := by decide
theorem hpExp720361 : ¬ 720361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 720361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp720367 : Nat.Prime 720367 := by norm_num
theorem hc1720367 : (K28Cubic.c1 : ZMod 720367) ≠ 0 := by decide
theorem hpExp720367 : ¬ 720367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 720367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp720397 : Nat.Prime 720397 := by norm_num
theorem hc1720397 : (K28Cubic.c1 : ZMod 720397) ≠ 0 := by decide
theorem hpExp720397 : ¬ 720397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 720397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp720403 : Nat.Prime 720403 := by norm_num
theorem hc1720403 : (K28Cubic.c1 : ZMod 720403) ≠ 0 := by decide
theorem hpExp720403 : ¬ 720403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 720403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp720407 : Nat.Prime 720407 := by norm_num
theorem hc1720407 : (K28Cubic.c1 : ZMod 720407) ≠ 0 := by decide
theorem hpExp720407 : ¬ 720407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 720407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp720413 : Nat.Prime 720413 := by norm_num
theorem hc1720413 : (K28Cubic.c1 : ZMod 720413) ≠ 0 := by decide
theorem hpExp720413 : ¬ 720413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 720413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp720439 : Nat.Prime 720439 := by norm_num
theorem hc1720439 : (K28Cubic.c1 : ZMod 720439) ≠ 0 := by decide
theorem hpExp720439 : ¬ 720439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 720439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp720481 : Nat.Prime 720481 := by norm_num
theorem hc1720481 : (K28Cubic.c1 : ZMod 720481) ≠ 0 := by decide
theorem hpExp720481 : ¬ 720481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 720481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp720491 : Nat.Prime 720491 := by norm_num
theorem hc1720491 : (K28Cubic.c1 : ZMod 720491) ≠ 0 := by decide
theorem hpExp720491 : ¬ 720491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 720491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp720497 : Nat.Prime 720497 := by norm_num
theorem hc1720497 : (K28Cubic.c1 : ZMod 720497) ≠ 0 := by decide
theorem hpExp720497 : ¬ 720497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 720497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp720527 : Nat.Prime 720527 := by norm_num
theorem hc1720527 : (K28Cubic.c1 : ZMod 720527) ≠ 0 := by decide
theorem hpExp720527 : ¬ 720527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 720527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp720569 : Nat.Prime 720569 := by norm_num
theorem hc1720569 : (K28Cubic.c1 : ZMod 720569) ≠ 0 := by decide
theorem hpExp720569 : ¬ 720569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 720569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp720607 : Nat.Prime 720607 := by norm_num
theorem hc1720607 : (K28Cubic.c1 : ZMod 720607) ≠ 0 := by decide
theorem hpExp720607 : ¬ 720607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 720607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp720611 : Nat.Prime 720611 := by norm_num
theorem hc1720611 : (K28Cubic.c1 : ZMod 720611) ≠ 0 := by decide
theorem hpExp720611 : ¬ 720611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 720611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp720617 : Nat.Prime 720617 := by norm_num
theorem hc1720617 : (K28Cubic.c1 : ZMod 720617) ≠ 0 := by decide
theorem hpExp720617 : ¬ 720617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 720617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp720619 : Nat.Prime 720619 := by norm_num
theorem hc1720619 : (K28Cubic.c1 : ZMod 720619) ≠ 0 := by decide
theorem hpExp720619 : ¬ 720619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 720619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp720653 : Nat.Prime 720653 := by norm_num
theorem hc1720653 : (K28Cubic.c1 : ZMod 720653) ≠ 0 := by decide
theorem hpExp720653 : ¬ 720653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 720653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp720661 : Nat.Prime 720661 := by norm_num
theorem hc1720661 : (K28Cubic.c1 : ZMod 720661) ≠ 0 := by decide
theorem hpExp720661 : ¬ 720661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 720661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp720683 : Nat.Prime 720683 := by norm_num
theorem hc1720683 : (K28Cubic.c1 : ZMod 720683) ≠ 0 := by decide
theorem hpExp720683 : ¬ 720683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 720683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp720697 : Nat.Prime 720697 := by norm_num
theorem hc1720697 : (K28Cubic.c1 : ZMod 720697) ≠ 0 := by decide
theorem hpExp720697 : ¬ 720697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 720697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp720703 : Nat.Prime 720703 := by norm_num
theorem hc1720703 : (K28Cubic.c1 : ZMod 720703) ≠ 0 := by decide
theorem hpExp720703 : ¬ 720703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 720703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp720763 : Nat.Prime 720763 := by norm_num
theorem hc1720763 : (K28Cubic.c1 : ZMod 720763) ≠ 0 := by decide
theorem hpExp720763 : ¬ 720763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 720763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp720767 : Nat.Prime 720767 := by norm_num
theorem hc1720767 : (K28Cubic.c1 : ZMod 720767) ≠ 0 := by decide
theorem hpExp720767 : ¬ 720767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 720767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp720779 : Nat.Prime 720779 := by norm_num
theorem hc1720779 : (K28Cubic.c1 : ZMod 720779) ≠ 0 := by decide
theorem hpExp720779 : ¬ 720779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 720779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp720791 : Nat.Prime 720791 := by norm_num
theorem hc1720791 : (K28Cubic.c1 : ZMod 720791) ≠ 0 := by decide
theorem hpExp720791 : ¬ 720791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 720791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp720793 : Nat.Prime 720793 := by norm_num
theorem hc1720793 : (K28Cubic.c1 : ZMod 720793) ≠ 0 := by decide
theorem hpExp720793 : ¬ 720793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 720793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp720829 : Nat.Prime 720829 := by norm_num
theorem hc1720829 : (K28Cubic.c1 : ZMod 720829) ≠ 0 := by decide
theorem hpExp720829 : ¬ 720829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 720829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp720847 : Nat.Prime 720847 := by norm_num
theorem hc1720847 : (K28Cubic.c1 : ZMod 720847) ≠ 0 := by decide
theorem hpExp720847 : ¬ 720847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 720847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp720857 : Nat.Prime 720857 := by norm_num
theorem hc1720857 : (K28Cubic.c1 : ZMod 720857) ≠ 0 := by decide
theorem hpExp720857 : ¬ 720857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 720857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp720899 : Nat.Prime 720899 := by norm_num
theorem hc1720899 : (K28Cubic.c1 : ZMod 720899) ≠ 0 := by decide
theorem hpExp720899 : ¬ 720899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 720899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp720901 : Nat.Prime 720901 := by norm_num
theorem hc1720901 : (K28Cubic.c1 : ZMod 720901) ≠ 0 := by decide
theorem hpExp720901 : ¬ 720901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 720901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp720947 : Nat.Prime 720947 := by norm_num
theorem hc1720947 : (K28Cubic.c1 : ZMod 720947) ≠ 0 := by decide
theorem hpExp720947 : ¬ 720947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 720947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp720971 : Nat.Prime 720971 := by norm_num
theorem hc1720971 : (K28Cubic.c1 : ZMod 720971) ≠ 0 := by decide
theorem hpExp720971 : ¬ 720971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 720971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp720983 : Nat.Prime 720983 := by norm_num
theorem hc1720983 : (K28Cubic.c1 : ZMod 720983) ≠ 0 := by decide
theorem hpExp720983 : ¬ 720983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 720983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp720991 : Nat.Prime 720991 := by norm_num
theorem hc1720991 : (K28Cubic.c1 : ZMod 720991) ≠ 0 := by decide
theorem hpExp720991 : ¬ 720991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 720991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp720997 : Nat.Prime 720997 := by norm_num
theorem hc1720997 : (K28Cubic.c1 : ZMod 720997) ≠ 0 := by decide
theorem hpExp720997 : ¬ 720997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 720997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp721013 : Nat.Prime 721013 := by norm_num
theorem hc1721013 : (K28Cubic.c1 : ZMod 721013) ≠ 0 := by decide
theorem hpExp721013 : ¬ 721013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 721013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp721057 : Nat.Prime 721057 := by norm_num
theorem hc1721057 : (K28Cubic.c1 : ZMod 721057) ≠ 0 := by decide
theorem hpExp721057 : ¬ 721057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 721057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp721079 : Nat.Prime 721079 := by norm_num
theorem hc1721079 : (K28Cubic.c1 : ZMod 721079) ≠ 0 := by decide
theorem hpExp721079 : ¬ 721079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 721079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp721087 : Nat.Prime 721087 := by norm_num
theorem hc1721087 : (K28Cubic.c1 : ZMod 721087) ≠ 0 := by decide
theorem hpExp721087 : ¬ 721087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 721087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp721109 : Nat.Prime 721109 := by norm_num
theorem hc1721109 : (K28Cubic.c1 : ZMod 721109) ≠ 0 := by decide
theorem hpExp721109 : ¬ 721109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 721109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp721111 : Nat.Prime 721111 := by norm_num
theorem hc1721111 : (K28Cubic.c1 : ZMod 721111) ≠ 0 := by decide
theorem hpExp721111 : ¬ 721111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 721111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp721117 : Nat.Prime 721117 := by norm_num
theorem hc1721117 : (K28Cubic.c1 : ZMod 721117) ≠ 0 := by decide
theorem hpExp721117 : ¬ 721117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 721117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp721159 : Nat.Prime 721159 := by norm_num
theorem hc1721159 : (K28Cubic.c1 : ZMod 721159) ≠ 0 := by decide
theorem hpExp721159 : ¬ 721159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 721159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp721169 : Nat.Prime 721169 := by norm_num
theorem hc1721169 : (K28Cubic.c1 : ZMod 721169) ≠ 0 := by decide
theorem hpExp721169 : ¬ 721169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 721169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp721177 : Nat.Prime 721177 := by norm_num
theorem hc1721177 : (K28Cubic.c1 : ZMod 721177) ≠ 0 := by decide
theorem hpExp721177 : ¬ 721177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 721177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp721181 : Nat.Prime 721181 := by norm_num
theorem hc1721181 : (K28Cubic.c1 : ZMod 721181) ≠ 0 := by decide
theorem hpExp721181 : ¬ 721181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 721181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp721199 : Nat.Prime 721199 := by norm_num
theorem hc1721199 : (K28Cubic.c1 : ZMod 721199) ≠ 0 := by decide
theorem hpExp721199 : ¬ 721199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 721199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp721207 : Nat.Prime 721207 := by norm_num
theorem hc1721207 : (K28Cubic.c1 : ZMod 721207) ≠ 0 := by decide
theorem hpExp721207 : ¬ 721207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 721207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp721213 : Nat.Prime 721213 := by norm_num
theorem hc1721213 : (K28Cubic.c1 : ZMod 721213) ≠ 0 := by decide
theorem hpExp721213 : ¬ 721213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 721213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp721219 : Nat.Prime 721219 := by norm_num
theorem hc1721219 : (K28Cubic.c1 : ZMod 721219) ≠ 0 := by decide
theorem hpExp721219 : ¬ 721219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 721219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp721223 : Nat.Prime 721223 := by norm_num
theorem hc1721223 : (K28Cubic.c1 : ZMod 721223) ≠ 0 := by decide
theorem hpExp721223 : ¬ 721223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 721223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp721283 : Nat.Prime 721283 := by norm_num
theorem hc1721283 : (K28Cubic.c1 : ZMod 721283) ≠ 0 := by decide
theorem hpExp721283 : ¬ 721283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 721283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp721321 : Nat.Prime 721321 := by norm_num
theorem hc1721321 : (K28Cubic.c1 : ZMod 721321) ≠ 0 := by decide
theorem hpExp721321 : ¬ 721321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 721321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp721333 : Nat.Prime 721333 := by norm_num
theorem hc1721333 : (K28Cubic.c1 : ZMod 721333) ≠ 0 := by decide
theorem hpExp721333 : ¬ 721333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 721333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp721337 : Nat.Prime 721337 := by norm_num
theorem hc1721337 : (K28Cubic.c1 : ZMod 721337) ≠ 0 := by decide
theorem hpExp721337 : ¬ 721337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 721337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp721363 : Nat.Prime 721363 := by norm_num
theorem hc1721363 : (K28Cubic.c1 : ZMod 721363) ≠ 0 := by decide
theorem hpExp721363 : ¬ 721363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 721363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp721379 : Nat.Prime 721379 := by norm_num
theorem hc1721379 : (K28Cubic.c1 : ZMod 721379) ≠ 0 := by decide
theorem hpExp721379 : ¬ 721379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 721379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp721381 : Nat.Prime 721381 := by norm_num
theorem hc1721381 : (K28Cubic.c1 : ZMod 721381) ≠ 0 := by decide
theorem hpExp721381 : ¬ 721381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 721381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp721397 : Nat.Prime 721397 := by norm_num
theorem hc1721397 : (K28Cubic.c1 : ZMod 721397) ≠ 0 := by decide
theorem hpExp721397 : ¬ 721397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 721397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp721439 : Nat.Prime 721439 := by norm_num
theorem hc1721439 : (K28Cubic.c1 : ZMod 721439) ≠ 0 := by decide
theorem hpExp721439 : ¬ 721439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 721439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp721451 : Nat.Prime 721451 := by norm_num
theorem hc1721451 : (K28Cubic.c1 : ZMod 721451) ≠ 0 := by decide
theorem hpExp721451 : ¬ 721451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 721451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp721499 : Nat.Prime 721499 := by norm_num
theorem hc1721499 : (K28Cubic.c1 : ZMod 721499) ≠ 0 := by decide
theorem hpExp721499 : ¬ 721499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 721499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp721571 : Nat.Prime 721571 := by norm_num
theorem hc1721571 : (K28Cubic.c1 : ZMod 721571) ≠ 0 := by decide
theorem hpExp721571 : ¬ 721571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 721571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp721577 : Nat.Prime 721577 := by norm_num
theorem hc1721577 : (K28Cubic.c1 : ZMod 721577) ≠ 0 := by decide
theorem hpExp721577 : ¬ 721577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 721577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp721597 : Nat.Prime 721597 := by norm_num
theorem hc1721597 : (K28Cubic.c1 : ZMod 721597) ≠ 0 := by decide
theorem hpExp721597 : ¬ 721597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 721597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp721613 : Nat.Prime 721613 := by norm_num
theorem hc1721613 : (K28Cubic.c1 : ZMod 721613) ≠ 0 := by decide
theorem hpExp721613 : ¬ 721613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 721613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp721621 : Nat.Prime 721621 := by norm_num
theorem hc1721621 : (K28Cubic.c1 : ZMod 721621) ≠ 0 := by decide
theorem hpExp721621 : ¬ 721621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 721621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp721631 : Nat.Prime 721631 := by norm_num
theorem hc1721631 : (K28Cubic.c1 : ZMod 721631) ≠ 0 := by decide
theorem hpExp721631 : ¬ 721631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 721631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp721687 : Nat.Prime 721687 := by norm_num
theorem hc1721687 : (K28Cubic.c1 : ZMod 721687) ≠ 0 := by decide
theorem hpExp721687 : ¬ 721687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 721687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp721697 : Nat.Prime 721697 := by norm_num
theorem hc1721697 : (K28Cubic.c1 : ZMod 721697) ≠ 0 := by decide
theorem hpExp721697 : ¬ 721697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 721697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp721733 : Nat.Prime 721733 := by norm_num
theorem hc1721733 : (K28Cubic.c1 : ZMod 721733) ≠ 0 := by decide
theorem hpExp721733 : ¬ 721733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 721733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp721739 : Nat.Prime 721739 := by norm_num
theorem hc1721739 : (K28Cubic.c1 : ZMod 721739) ≠ 0 := by decide
theorem hpExp721739 : ¬ 721739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 721739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp721843 : Nat.Prime 721843 := by norm_num
theorem hc1721843 : (K28Cubic.c1 : ZMod 721843) ≠ 0 := by decide
theorem hpExp721843 : ¬ 721843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 721843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp721891 : Nat.Prime 721891 := by norm_num
theorem hc1721891 : (K28Cubic.c1 : ZMod 721891) ≠ 0 := by decide
theorem hpExp721891 : ¬ 721891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 721891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp721909 : Nat.Prime 721909 := by norm_num
theorem hc1721909 : (K28Cubic.c1 : ZMod 721909) ≠ 0 := by decide
theorem hpExp721909 : ¬ 721909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 721909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp721991 : Nat.Prime 721991 := by norm_num
theorem hc1721991 : (K28Cubic.c1 : ZMod 721991) ≠ 0 := by decide
theorem hpExp721991 : ¬ 721991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 721991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp722023 : Nat.Prime 722023 := by norm_num
theorem hc1722023 : (K28Cubic.c1 : ZMod 722023) ≠ 0 := by decide
theorem hpExp722023 : ¬ 722023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 722023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp722047 : Nat.Prime 722047 := by norm_num
theorem hc1722047 : (K28Cubic.c1 : ZMod 722047) ≠ 0 := by decide
theorem hpExp722047 : ¬ 722047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 722047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp722119 : Nat.Prime 722119 := by norm_num
theorem hc1722119 : (K28Cubic.c1 : ZMod 722119) ≠ 0 := by decide
theorem hpExp722119 : ¬ 722119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 722119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp722123 : Nat.Prime 722123 := by norm_num
theorem hc1722123 : (K28Cubic.c1 : ZMod 722123) ≠ 0 := by decide
theorem hpExp722123 : ¬ 722123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 722123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp722147 : Nat.Prime 722147 := by norm_num
theorem hc1722147 : (K28Cubic.c1 : ZMod 722147) ≠ 0 := by decide
theorem hpExp722147 : ¬ 722147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 722147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp722149 : Nat.Prime 722149 := by norm_num
theorem hc1722149 : (K28Cubic.c1 : ZMod 722149) ≠ 0 := by decide
theorem hpExp722149 : ¬ 722149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 722149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp722153 : Nat.Prime 722153 := by norm_num
theorem hc1722153 : (K28Cubic.c1 : ZMod 722153) ≠ 0 := by decide
theorem hpExp722153 : ¬ 722153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 722153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp722159 : Nat.Prime 722159 := by norm_num
theorem hc1722159 : (K28Cubic.c1 : ZMod 722159) ≠ 0 := by decide
theorem hpExp722159 : ¬ 722159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 722159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp722213 : Nat.Prime 722213 := by norm_num
theorem hc1722213 : (K28Cubic.c1 : ZMod 722213) ≠ 0 := by decide
theorem hpExp722213 : ¬ 722213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 722213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp722237 : Nat.Prime 722237 := by norm_num
theorem hc1722237 : (K28Cubic.c1 : ZMod 722237) ≠ 0 := by decide
theorem hpExp722237 : ¬ 722237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 722237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp722243 : Nat.Prime 722243 := by norm_num
theorem hc1722243 : (K28Cubic.c1 : ZMod 722243) ≠ 0 := by decide
theorem hpExp722243 : ¬ 722243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 722243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp722257 : Nat.Prime 722257 := by norm_num
theorem hc1722257 : (K28Cubic.c1 : ZMod 722257) ≠ 0 := by decide
theorem hpExp722257 : ¬ 722257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 722257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp722287 : Nat.Prime 722287 := by norm_num
theorem hc1722287 : (K28Cubic.c1 : ZMod 722287) ≠ 0 := by decide
theorem hpExp722287 : ¬ 722287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 722287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp722299 : Nat.Prime 722299 := by norm_num
theorem hc1722299 : (K28Cubic.c1 : ZMod 722299) ≠ 0 := by decide
theorem hpExp722299 : ¬ 722299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 722299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp722311 : Nat.Prime 722311 := by norm_num
theorem hc1722311 : (K28Cubic.c1 : ZMod 722311) ≠ 0 := by decide
theorem hpExp722311 : ¬ 722311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 722311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp722317 : Nat.Prime 722317 := by norm_num
theorem hc1722317 : (K28Cubic.c1 : ZMod 722317) ≠ 0 := by decide
theorem hpExp722317 : ¬ 722317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 722317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp722321 : Nat.Prime 722321 := by norm_num
theorem hc1722321 : (K28Cubic.c1 : ZMod 722321) ≠ 0 := by decide
theorem hpExp722321 : ¬ 722321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 722321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp722353 : Nat.Prime 722353 := by norm_num
theorem hc1722353 : (K28Cubic.c1 : ZMod 722353) ≠ 0 := by decide
theorem hpExp722353 : ¬ 722353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 722353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp722363 : Nat.Prime 722363 := by norm_num
theorem hc1722363 : (K28Cubic.c1 : ZMod 722363) ≠ 0 := by decide
theorem hpExp722363 : ¬ 722363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 722363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp722389 : Nat.Prime 722389 := by norm_num
theorem hc1722389 : (K28Cubic.c1 : ZMod 722389) ≠ 0 := by decide
theorem hpExp722389 : ¬ 722389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 722389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp722411 : Nat.Prime 722411 := by norm_num
theorem hc1722411 : (K28Cubic.c1 : ZMod 722411) ≠ 0 := by decide
theorem hpExp722411 : ¬ 722411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 722411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp722417 : Nat.Prime 722417 := by norm_num
theorem hc1722417 : (K28Cubic.c1 : ZMod 722417) ≠ 0 := by decide
theorem hpExp722417 : ¬ 722417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 722417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp722431 : Nat.Prime 722431 := by norm_num
theorem hc1722431 : (K28Cubic.c1 : ZMod 722431) ≠ 0 := by decide
theorem hpExp722431 : ¬ 722431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 722431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp722489 : Nat.Prime 722489 := by norm_num
theorem hc1722489 : (K28Cubic.c1 : ZMod 722489) ≠ 0 := by decide
theorem hpExp722489 : ¬ 722489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 722489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp722509 : Nat.Prime 722509 := by norm_num
theorem hc1722509 : (K28Cubic.c1 : ZMod 722509) ≠ 0 := by decide
theorem hpExp722509 : ¬ 722509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 722509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp722521 : Nat.Prime 722521 := by norm_num
theorem hc1722521 : (K28Cubic.c1 : ZMod 722521) ≠ 0 := by decide
theorem hpExp722521 : ¬ 722521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 722521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp722537 : Nat.Prime 722537 := by norm_num
theorem hc1722537 : (K28Cubic.c1 : ZMod 722537) ≠ 0 := by decide
theorem hpExp722537 : ¬ 722537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 722537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp722581 : Nat.Prime 722581 := by norm_num
theorem hc1722581 : (K28Cubic.c1 : ZMod 722581) ≠ 0 := by decide
theorem hpExp722581 : ¬ 722581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 722581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp722599 : Nat.Prime 722599 := by norm_num
theorem hc1722599 : (K28Cubic.c1 : ZMod 722599) ≠ 0 := by decide
theorem hpExp722599 : ¬ 722599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 722599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp722611 : Nat.Prime 722611 := by norm_num
theorem hc1722611 : (K28Cubic.c1 : ZMod 722611) ≠ 0 := by decide
theorem hpExp722611 : ¬ 722611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 722611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp722639 : Nat.Prime 722639 := by norm_num
theorem hc1722639 : (K28Cubic.c1 : ZMod 722639) ≠ 0 := by decide
theorem hpExp722639 : ¬ 722639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 722639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp722713 : Nat.Prime 722713 := by norm_num
theorem hc1722713 : (K28Cubic.c1 : ZMod 722713) ≠ 0 := by decide
theorem hpExp722713 : ¬ 722713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 722713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp722737 : Nat.Prime 722737 := by norm_num
theorem hc1722737 : (K28Cubic.c1 : ZMod 722737) ≠ 0 := by decide
theorem hpExp722737 : ¬ 722737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 722737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp722749 : Nat.Prime 722749 := by norm_num
theorem hc1722749 : (K28Cubic.c1 : ZMod 722749) ≠ 0 := by decide
theorem hpExp722749 : ¬ 722749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 722749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp722791 : Nat.Prime 722791 := by norm_num
theorem hc1722791 : (K28Cubic.c1 : ZMod 722791) ≠ 0 := by decide
theorem hpExp722791 : ¬ 722791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 722791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp722797 : Nat.Prime 722797 := by norm_num
theorem hc1722797 : (K28Cubic.c1 : ZMod 722797) ≠ 0 := by decide
theorem hpExp722797 : ¬ 722797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 722797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp722807 : Nat.Prime 722807 := by norm_num
theorem hc1722807 : (K28Cubic.c1 : ZMod 722807) ≠ 0 := by decide
theorem hpExp722807 : ¬ 722807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 722807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp722833 : Nat.Prime 722833 := by norm_num
theorem hc1722833 : (K28Cubic.c1 : ZMod 722833) ≠ 0 := by decide
theorem hpExp722833 : ¬ 722833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 722833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp722899 : Nat.Prime 722899 := by norm_num
theorem hc1722899 : (K28Cubic.c1 : ZMod 722899) ≠ 0 := by decide
theorem hpExp722899 : ¬ 722899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 722899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp722921 : Nat.Prime 722921 := by norm_num
theorem hc1722921 : (K28Cubic.c1 : ZMod 722921) ≠ 0 := by decide
theorem hpExp722921 : ¬ 722921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 722921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp722963 : Nat.Prime 722963 := by norm_num
theorem hc1722963 : (K28Cubic.c1 : ZMod 722963) ≠ 0 := by decide
theorem hpExp722963 : ¬ 722963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 722963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp722977 : Nat.Prime 722977 := by norm_num
theorem hc1722977 : (K28Cubic.c1 : ZMod 722977) ≠ 0 := by decide
theorem hpExp722977 : ¬ 722977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 722977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp722983 : Nat.Prime 722983 := by norm_num
theorem hc1722983 : (K28Cubic.c1 : ZMod 722983) ≠ 0 := by decide
theorem hpExp722983 : ¬ 722983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 722983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp723029 : Nat.Prime 723029 := by norm_num
theorem hc1723029 : (K28Cubic.c1 : ZMod 723029) ≠ 0 := by decide
theorem hpExp723029 : ¬ 723029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 723029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp723031 : Nat.Prime 723031 := by norm_num
theorem hc1723031 : (K28Cubic.c1 : ZMod 723031) ≠ 0 := by decide
theorem hpExp723031 : ¬ 723031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 723031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp723043 : Nat.Prime 723043 := by norm_num
theorem hc1723043 : (K28Cubic.c1 : ZMod 723043) ≠ 0 := by decide
theorem hpExp723043 : ¬ 723043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 723043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp723049 : Nat.Prime 723049 := by norm_num
theorem hc1723049 : (K28Cubic.c1 : ZMod 723049) ≠ 0 := by decide
theorem hpExp723049 : ¬ 723049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 723049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp723053 : Nat.Prime 723053 := by norm_num
theorem hc1723053 : (K28Cubic.c1 : ZMod 723053) ≠ 0 := by decide
theorem hpExp723053 : ¬ 723053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 723053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp723067 : Nat.Prime 723067 := by norm_num
theorem hc1723067 : (K28Cubic.c1 : ZMod 723067) ≠ 0 := by decide
theorem hpExp723067 : ¬ 723067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 723067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp723071 : Nat.Prime 723071 := by norm_num
theorem hc1723071 : (K28Cubic.c1 : ZMod 723071) ≠ 0 := by decide
theorem hpExp723071 : ¬ 723071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 723071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp723089 : Nat.Prime 723089 := by norm_num
theorem hc1723089 : (K28Cubic.c1 : ZMod 723089) ≠ 0 := by decide
theorem hpExp723089 : ¬ 723089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 723089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp723101 : Nat.Prime 723101 := by norm_num
theorem hc1723101 : (K28Cubic.c1 : ZMod 723101) ≠ 0 := by decide
theorem hpExp723101 : ¬ 723101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 723101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp723109 : Nat.Prime 723109 := by norm_num
theorem hc1723109 : (K28Cubic.c1 : ZMod 723109) ≠ 0 := by decide
theorem hpExp723109 : ¬ 723109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 723109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp723119 : Nat.Prime 723119 := by norm_num
theorem hc1723119 : (K28Cubic.c1 : ZMod 723119) ≠ 0 := by decide
theorem hpExp723119 : ¬ 723119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 723119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp723157 : Nat.Prime 723157 := by norm_num
theorem hc1723157 : (K28Cubic.c1 : ZMod 723157) ≠ 0 := by decide
theorem hpExp723157 : ¬ 723157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 723157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp723161 : Nat.Prime 723161 := by norm_num
theorem hc1723161 : (K28Cubic.c1 : ZMod 723161) ≠ 0 := by decide
theorem hpExp723161 : ¬ 723161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 723161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp723169 : Nat.Prime 723169 := by norm_num
theorem hc1723169 : (K28Cubic.c1 : ZMod 723169) ≠ 0 := by decide
theorem hpExp723169 : ¬ 723169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 723169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp723227 : Nat.Prime 723227 := by norm_num
theorem hc1723227 : (K28Cubic.c1 : ZMod 723227) ≠ 0 := by decide
theorem hpExp723227 : ¬ 723227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 723227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp723257 : Nat.Prime 723257 := by norm_num
theorem hc1723257 : (K28Cubic.c1 : ZMod 723257) ≠ 0 := by decide
theorem hpExp723257 : ¬ 723257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 723257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp723259 : Nat.Prime 723259 := by norm_num
theorem hc1723259 : (K28Cubic.c1 : ZMod 723259) ≠ 0 := by decide
theorem hpExp723259 : ¬ 723259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 723259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp723271 : Nat.Prime 723271 := by norm_num
theorem hc1723271 : (K28Cubic.c1 : ZMod 723271) ≠ 0 := by decide
theorem hpExp723271 : ¬ 723271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 723271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp723293 : Nat.Prime 723293 := by norm_num
theorem hc1723293 : (K28Cubic.c1 : ZMod 723293) ≠ 0 := by decide
theorem hpExp723293 : ¬ 723293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 723293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp723319 : Nat.Prime 723319 := by norm_num
theorem hc1723319 : (K28Cubic.c1 : ZMod 723319) ≠ 0 := by decide
theorem hpExp723319 : ¬ 723319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 723319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp723337 : Nat.Prime 723337 := by norm_num
theorem hc1723337 : (K28Cubic.c1 : ZMod 723337) ≠ 0 := by decide
theorem hpExp723337 : ¬ 723337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 723337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp723361 : Nat.Prime 723361 := by norm_num
theorem hc1723361 : (K28Cubic.c1 : ZMod 723361) ≠ 0 := by decide
theorem hpExp723361 : ¬ 723361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 723361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp723379 : Nat.Prime 723379 := by norm_num
theorem hc1723379 : (K28Cubic.c1 : ZMod 723379) ≠ 0 := by decide
theorem hpExp723379 : ¬ 723379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 723379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp723391 : Nat.Prime 723391 := by norm_num
theorem hc1723391 : (K28Cubic.c1 : ZMod 723391) ≠ 0 := by decide
theorem hpExp723391 : ¬ 723391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 723391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp723407 : Nat.Prime 723407 := by norm_num
theorem hc1723407 : (K28Cubic.c1 : ZMod 723407) ≠ 0 := by decide
theorem hpExp723407 : ¬ 723407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 723407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp723413 : Nat.Prime 723413 := by norm_num
theorem hc1723413 : (K28Cubic.c1 : ZMod 723413) ≠ 0 := by decide
theorem hpExp723413 : ¬ 723413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 723413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp723421 : Nat.Prime 723421 := by norm_num
theorem hc1723421 : (K28Cubic.c1 : ZMod 723421) ≠ 0 := by decide
theorem hpExp723421 : ¬ 723421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 723421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp723439 : Nat.Prime 723439 := by norm_num
theorem hc1723439 : (K28Cubic.c1 : ZMod 723439) ≠ 0 := by decide
theorem hpExp723439 : ¬ 723439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 723439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp723451 : Nat.Prime 723451 := by norm_num
theorem hc1723451 : (K28Cubic.c1 : ZMod 723451) ≠ 0 := by decide
theorem hpExp723451 : ¬ 723451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 723451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp723467 : Nat.Prime 723467 := by norm_num
theorem hc1723467 : (K28Cubic.c1 : ZMod 723467) ≠ 0 := by decide
theorem hpExp723467 : ¬ 723467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 723467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp723479 : Nat.Prime 723479 := by norm_num
theorem hc1723479 : (K28Cubic.c1 : ZMod 723479) ≠ 0 := by decide
theorem hpExp723479 : ¬ 723479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 723479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp723553 : Nat.Prime 723553 := by norm_num
theorem hc1723553 : (K28Cubic.c1 : ZMod 723553) ≠ 0 := by decide
theorem hpExp723553 : ¬ 723553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 723553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp723601 : Nat.Prime 723601 := by norm_num
theorem hc1723601 : (K28Cubic.c1 : ZMod 723601) ≠ 0 := by decide
theorem hpExp723601 : ¬ 723601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 723601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp723607 : Nat.Prime 723607 := by norm_num
theorem hc1723607 : (K28Cubic.c1 : ZMod 723607) ≠ 0 := by decide
theorem hpExp723607 : ¬ 723607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 723607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp723617 : Nat.Prime 723617 := by norm_num
theorem hc1723617 : (K28Cubic.c1 : ZMod 723617) ≠ 0 := by decide
theorem hpExp723617 : ¬ 723617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 723617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp723623 : Nat.Prime 723623 := by norm_num
theorem hc1723623 : (K28Cubic.c1 : ZMod 723623) ≠ 0 := by decide
theorem hpExp723623 : ¬ 723623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 723623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp723661 : Nat.Prime 723661 := by norm_num
theorem hc1723661 : (K28Cubic.c1 : ZMod 723661) ≠ 0 := by decide
theorem hpExp723661 : ¬ 723661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 723661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp723727 : Nat.Prime 723727 := by norm_num
theorem hc1723727 : (K28Cubic.c1 : ZMod 723727) ≠ 0 := by decide
theorem hpExp723727 : ¬ 723727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 723727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp723761 : Nat.Prime 723761 := by norm_num
theorem hc1723761 : (K28Cubic.c1 : ZMod 723761) ≠ 0 := by decide
theorem hpExp723761 : ¬ 723761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 723761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp723791 : Nat.Prime 723791 := by norm_num
theorem hc1723791 : (K28Cubic.c1 : ZMod 723791) ≠ 0 := by decide
theorem hpExp723791 : ¬ 723791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 723791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp723797 : Nat.Prime 723797 := by norm_num
theorem hc1723797 : (K28Cubic.c1 : ZMod 723797) ≠ 0 := by decide
theorem hpExp723797 : ¬ 723797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 723797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp723799 : Nat.Prime 723799 := by norm_num
theorem hc1723799 : (K28Cubic.c1 : ZMod 723799) ≠ 0 := by decide
theorem hpExp723799 : ¬ 723799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 723799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp723823 : Nat.Prime 723823 := by norm_num
theorem hc1723823 : (K28Cubic.c1 : ZMod 723823) ≠ 0 := by decide
theorem hpExp723823 : ¬ 723823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 723823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp723839 : Nat.Prime 723839 := by norm_num
theorem hc1723839 : (K28Cubic.c1 : ZMod 723839) ≠ 0 := by decide
theorem hpExp723839 : ¬ 723839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 723839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp723851 : Nat.Prime 723851 := by norm_num
theorem hc1723851 : (K28Cubic.c1 : ZMod 723851) ≠ 0 := by decide
theorem hpExp723851 : ¬ 723851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 723851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp723859 : Nat.Prime 723859 := by norm_num
theorem hc1723859 : (K28Cubic.c1 : ZMod 723859) ≠ 0 := by decide
theorem hpExp723859 : ¬ 723859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 723859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp723893 : Nat.Prime 723893 := by norm_num
theorem hc1723893 : (K28Cubic.c1 : ZMod 723893) ≠ 0 := by decide
theorem hpExp723893 : ¬ 723893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 723893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp723901 : Nat.Prime 723901 := by norm_num
theorem hc1723901 : (K28Cubic.c1 : ZMod 723901) ≠ 0 := by decide
theorem hpExp723901 : ¬ 723901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 723901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp723907 : Nat.Prime 723907 := by norm_num
theorem hc1723907 : (K28Cubic.c1 : ZMod 723907) ≠ 0 := by decide
theorem hpExp723907 : ¬ 723907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 723907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp723917 : Nat.Prime 723917 := by norm_num
theorem hc1723917 : (K28Cubic.c1 : ZMod 723917) ≠ 0 := by decide
theorem hpExp723917 : ¬ 723917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 723917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp723923 : Nat.Prime 723923 := by norm_num
theorem hc1723923 : (K28Cubic.c1 : ZMod 723923) ≠ 0 := by decide
theorem hpExp723923 : ¬ 723923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 723923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp723949 : Nat.Prime 723949 := by norm_num
theorem hc1723949 : (K28Cubic.c1 : ZMod 723949) ≠ 0 := by decide
theorem hpExp723949 : ¬ 723949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 723949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block57856

/-- Raw-root certificates 57856 through 58111; original columns are stored explicitly. -/
def cert57856 : Fin 256 → RootCert := ![
  { original := ⟨57873, by norm_num⟩, p := 720299, hp := Block57856.hp720299, r := 562245, t := 279828, hrt := by decide, hc1 := Block57856.hc1720299, hpExp := Block57856.hpExp720299, ht := by decide },
  { original := ⟨57874, by norm_num⟩, p := 720299, hp := Block57856.hp720299, r := 623280, t := 363138, hrt := by decide, hc1 := Block57856.hc1720299, hpExp := Block57856.hpExp720299, ht := by decide },
  { original := ⟨57875, by norm_num⟩, p := 720299, hp := Block57856.hp720299, r := 702712, t := 77333, hrt := by decide, hc1 := Block57856.hc1720299, hpExp := Block57856.hpExp720299, ht := by decide },
  { original := ⟨57876, by norm_num⟩, p := 720301, hp := Block57856.hp720301, r := 276328, t := 131200, hrt := by decide, hc1 := Block57856.hc1720301, hpExp := Block57856.hpExp720301, ht := by decide },
  { original := ⟨57877, by norm_num⟩, p := 720361, hp := Block57856.hp720361, r := 63645, t := 563240, hrt := by decide, hc1 := Block57856.hc1720361, hpExp := Block57856.hpExp720361, ht := by decide },
  { original := ⟨57878, by norm_num⟩, p := 720367, hp := Block57856.hp720367, r := 394038, t := 341476, hrt := by decide, hc1 := Block57856.hc1720367, hpExp := Block57856.hpExp720367, ht := by decide },
  { original := ⟨57879, by norm_num⟩, p := 720397, hp := Block57856.hp720397, r := 127070, t := 660748, hrt := by decide, hc1 := Block57856.hc1720397, hpExp := Block57856.hpExp720397, ht := by decide },
  { original := ⟨57880, by norm_num⟩, p := 720397, hp := Block57856.hp720397, r := 642307, t := 286491, hrt := by decide, hc1 := Block57856.hc1720397, hpExp := Block57856.hpExp720397, ht := by decide },
  { original := ⟨57881, by norm_num⟩, p := 720397, hp := Block57856.hp720397, r := 648365, t := 493555, hrt := by decide, hc1 := Block57856.hc1720397, hpExp := Block57856.hpExp720397, ht := by decide },
  { original := ⟨57882, by norm_num⟩, p := 720403, hp := Block57856.hp720403, r := 113646, t := 504839, hrt := by decide, hc1 := Block57856.hc1720403, hpExp := Block57856.hpExp720403, ht := by decide },
  { original := ⟨57883, by norm_num⟩, p := 720407, hp := Block57856.hp720407, r := 298262, t := 21336, hrt := by decide, hc1 := Block57856.hc1720407, hpExp := Block57856.hpExp720407, ht := by decide },
  { original := ⟨57884, by norm_num⟩, p := 720413, hp := Block57856.hp720413, r := 460894, t := 445005, hrt := by decide, hc1 := Block57856.hc1720413, hpExp := Block57856.hpExp720413, ht := by decide },
  { original := ⟨57885, by norm_num⟩, p := 720413, hp := Block57856.hp720413, r := 670050, t := 260564, hrt := by decide, hc1 := Block57856.hc1720413, hpExp := Block57856.hpExp720413, ht := by decide },
  { original := ⟨57886, by norm_num⟩, p := 720413, hp := Block57856.hp720413, r := 678250, t := 14844, hrt := by decide, hc1 := Block57856.hc1720413, hpExp := Block57856.hpExp720413, ht := by decide },
  { original := ⟨57887, by norm_num⟩, p := 720439, hp := Block57856.hp720439, r := 209723, t := 679213, hrt := by decide, hc1 := Block57856.hc1720439, hpExp := Block57856.hpExp720439, ht := by decide },
  { original := ⟨57888, by norm_num⟩, p := 720439, hp := Block57856.hp720439, r := 612076, t := 261845, hrt := by decide, hc1 := Block57856.hc1720439, hpExp := Block57856.hpExp720439, ht := by decide },
  { original := ⟨57889, by norm_num⟩, p := 720439, hp := Block57856.hp720439, r := 688786, t := 499820, hrt := by decide, hc1 := Block57856.hc1720439, hpExp := Block57856.hpExp720439, ht := by decide },
  { original := ⟨57890, by norm_num⟩, p := 720481, hp := Block57856.hp720481, r := 530434, t := 662564, hrt := by decide, hc1 := Block57856.hc1720481, hpExp := Block57856.hpExp720481, ht := by decide },
  { original := ⟨57891, by norm_num⟩, p := 720481, hp := Block57856.hp720481, r := 638064, t := 41872, hrt := by decide, hc1 := Block57856.hc1720481, hpExp := Block57856.hpExp720481, ht := by decide },
  { original := ⟨57892, by norm_num⟩, p := 720481, hp := Block57856.hp720481, r := 655369, t := 16045, hrt := by decide, hc1 := Block57856.hc1720481, hpExp := Block57856.hpExp720481, ht := by decide },
  { original := ⟨57893, by norm_num⟩, p := 720491, hp := Block57856.hp720491, r := 52778, t := 458403, hrt := by decide, hc1 := Block57856.hc1720491, hpExp := Block57856.hpExp720491, ht := by decide },
  { original := ⟨57894, by norm_num⟩, p := 720497, hp := Block57856.hp720497, r := 75936, t := 479030, hrt := by decide, hc1 := Block57856.hc1720497, hpExp := Block57856.hpExp720497, ht := by decide },
  { original := ⟨57895, by norm_num⟩, p := 720497, hp := Block57856.hp720497, r := 396009, t := 414218, hrt := by decide, hc1 := Block57856.hc1720497, hpExp := Block57856.hpExp720497, ht := by decide },
  { original := ⟨57896, by norm_num⟩, p := 720497, hp := Block57856.hp720497, r := 425064, t := 547746, hrt := by decide, hc1 := Block57856.hc1720497, hpExp := Block57856.hpExp720497, ht := by decide },
  { original := ⟨57897, by norm_num⟩, p := 720527, hp := Block57856.hp720527, r := 345144, t := 677964, hrt := by decide, hc1 := Block57856.hc1720527, hpExp := Block57856.hpExp720527, ht := by decide },
  { original := ⟨57898, by norm_num⟩, p := 720569, hp := Block57856.hp720569, r := 4251, t := 629836, hrt := by decide, hc1 := Block57856.hc1720569, hpExp := Block57856.hpExp720569, ht := by decide },
  { original := ⟨57899, by norm_num⟩, p := 720607, hp := Block57856.hp720607, r := 116518, t := 556977, hrt := by decide, hc1 := Block57856.hc1720607, hpExp := Block57856.hpExp720607, ht := by decide },
  { original := ⟨57900, by norm_num⟩, p := 720611, hp := Block57856.hp720611, r := 542997, t := 185237, hrt := by decide, hc1 := Block57856.hc1720611, hpExp := Block57856.hpExp720611, ht := by decide },
  { original := ⟨57901, by norm_num⟩, p := 720617, hp := Block57856.hp720617, r := 537381, t := 159793, hrt := by decide, hc1 := Block57856.hc1720617, hpExp := Block57856.hpExp720617, ht := by decide },
  { original := ⟨57902, by norm_num⟩, p := 720619, hp := Block57856.hp720619, r := 65970, t := 340497, hrt := by decide, hc1 := Block57856.hc1720619, hpExp := Block57856.hpExp720619, ht := by decide },
  { original := ⟨57903, by norm_num⟩, p := 720619, hp := Block57856.hp720619, r := 506426, t := 428812, hrt := by decide, hc1 := Block57856.hc1720619, hpExp := Block57856.hpExp720619, ht := by decide },
  { original := ⟨57904, by norm_num⟩, p := 720619, hp := Block57856.hp720619, r := 518500, t := 671929, hrt := by decide, hc1 := Block57856.hc1720619, hpExp := Block57856.hpExp720619, ht := by decide },
  { original := ⟨57905, by norm_num⟩, p := 720653, hp := Block57856.hp720653, r := 216053, t := 532185, hrt := by decide, hc1 := Block57856.hc1720653, hpExp := Block57856.hpExp720653, ht := by decide },
  { original := ⟨57906, by norm_num⟩, p := 720661, hp := Block57856.hp720661, r := 335912, t := 329568, hrt := by decide, hc1 := Block57856.hc1720661, hpExp := Block57856.hpExp720661, ht := by decide },
  { original := ⟨57907, by norm_num⟩, p := 720683, hp := Block57856.hp720683, r := 72140, t := 650995, hrt := by decide, hc1 := Block57856.hc1720683, hpExp := Block57856.hpExp720683, ht := by decide },
  { original := ⟨57908, by norm_num⟩, p := 720697, hp := Block57856.hp720697, r := 230238, t := 112838, hrt := by decide, hc1 := Block57856.hc1720697, hpExp := Block57856.hpExp720697, ht := by decide },
  { original := ⟨57909, by norm_num⟩, p := 720703, hp := Block57856.hp720703, r := 119524, t := 638936, hrt := by decide, hc1 := Block57856.hc1720703, hpExp := Block57856.hpExp720703, ht := by decide },
  { original := ⟨57910, by norm_num⟩, p := 720703, hp := Block57856.hp720703, r := 542967, t := 398034, hrt := by decide, hc1 := Block57856.hc1720703, hpExp := Block57856.hpExp720703, ht := by decide },
  { original := ⟨57911, by norm_num⟩, p := 720703, hp := Block57856.hp720703, r := 635322, t := 404436, hrt := by decide, hc1 := Block57856.hc1720703, hpExp := Block57856.hpExp720703, ht := by decide },
  { original := ⟨57912, by norm_num⟩, p := 720763, hp := Block57856.hp720763, r := 95734, t := 95265, hrt := by decide, hc1 := Block57856.hc1720763, hpExp := Block57856.hpExp720763, ht := by decide },
  { original := ⟨57913, by norm_num⟩, p := 720763, hp := Block57856.hp720763, r := 236165, t := 517462, hrt := by decide, hc1 := Block57856.hc1720763, hpExp := Block57856.hpExp720763, ht := by decide },
  { original := ⟨57914, by norm_num⟩, p := 720763, hp := Block57856.hp720763, r := 450239, t := 108036, hrt := by decide, hc1 := Block57856.hc1720763, hpExp := Block57856.hpExp720763, ht := by decide },
  { original := ⟨57915, by norm_num⟩, p := 720767, hp := Block57856.hp720767, r := 290594, t := 355520, hrt := by decide, hc1 := Block57856.hc1720767, hpExp := Block57856.hpExp720767, ht := by decide },
  { original := ⟨57916, by norm_num⟩, p := 720767, hp := Block57856.hp720767, r := 526469, t := 401303, hrt := by decide, hc1 := Block57856.hc1720767, hpExp := Block57856.hpExp720767, ht := by decide },
  { original := ⟨57917, by norm_num⟩, p := 720767, hp := Block57856.hp720767, r := 622468, t := 684711, hrt := by decide, hc1 := Block57856.hc1720767, hpExp := Block57856.hpExp720767, ht := by decide },
  { original := ⟨57918, by norm_num⟩, p := 720779, hp := Block57856.hp720779, r := 218298, t := 414310, hrt := by decide, hc1 := Block57856.hc1720779, hpExp := Block57856.hpExp720779, ht := by decide },
  { original := ⟨57919, by norm_num⟩, p := 720791, hp := Block57856.hp720791, r := 211578, t := 32784, hrt := by decide, hc1 := Block57856.hc1720791, hpExp := Block57856.hpExp720791, ht := by decide },
  { original := ⟨57920, by norm_num⟩, p := 720793, hp := Block57856.hp720793, r := 103271, t := 465081, hrt := by decide, hc1 := Block57856.hc1720793, hpExp := Block57856.hpExp720793, ht := by decide },
  { original := ⟨57921, by norm_num⟩, p := 720829, hp := Block57856.hp720829, r := 916, t := 410515, hrt := by decide, hc1 := Block57856.hc1720829, hpExp := Block57856.hpExp720829, ht := by decide },
  { original := ⟨57922, by norm_num⟩, p := 720847, hp := Block57856.hp720847, r := 192196, t := 256266, hrt := by decide, hc1 := Block57856.hc1720847, hpExp := Block57856.hpExp720847, ht := by decide },
  { original := ⟨57923, by norm_num⟩, p := 720857, hp := Block57856.hp720857, r := 249822, t := 534179, hrt := by decide, hc1 := Block57856.hc1720857, hpExp := Block57856.hpExp720857, ht := by decide },
  { original := ⟨57924, by norm_num⟩, p := 720899, hp := Block57856.hp720899, r := 166367, t := 358706, hrt := by decide, hc1 := Block57856.hc1720899, hpExp := Block57856.hpExp720899, ht := by decide },
  { original := ⟨57925, by norm_num⟩, p := 720901, hp := Block57856.hp720901, r := 367593, t := 348546, hrt := by decide, hc1 := Block57856.hc1720901, hpExp := Block57856.hpExp720901, ht := by decide },
  { original := ⟨57926, by norm_num⟩, p := 720947, hp := Block57856.hp720947, r := 571747, t := 584322, hrt := by decide, hc1 := Block57856.hc1720947, hpExp := Block57856.hpExp720947, ht := by decide },
  { original := ⟨57927, by norm_num⟩, p := 720971, hp := Block57856.hp720971, r := 45172, t := 443471, hrt := by decide, hc1 := Block57856.hc1720971, hpExp := Block57856.hpExp720971, ht := by decide },
  { original := ⟨57928, by norm_num⟩, p := 720971, hp := Block57856.hp720971, r := 391402, t := 133213, hrt := by decide, hc1 := Block57856.hc1720971, hpExp := Block57856.hpExp720971, ht := by decide },
  { original := ⟨57929, by norm_num⟩, p := 720971, hp := Block57856.hp720971, r := 709425, t := 144287, hrt := by decide, hc1 := Block57856.hc1720971, hpExp := Block57856.hpExp720971, ht := by decide },
  { original := ⟨57930, by norm_num⟩, p := 720983, hp := Block57856.hp720983, r := 30333, t := 201176, hrt := by decide, hc1 := Block57856.hc1720983, hpExp := Block57856.hpExp720983, ht := by decide },
  { original := ⟨57931, by norm_num⟩, p := 720983, hp := Block57856.hp720983, r := 147514, t := 109414, hrt := by decide, hc1 := Block57856.hc1720983, hpExp := Block57856.hpExp720983, ht := by decide },
  { original := ⟨57932, by norm_num⟩, p := 720983, hp := Block57856.hp720983, r := 445809, t := 410393, hrt := by decide, hc1 := Block57856.hc1720983, hpExp := Block57856.hpExp720983, ht := by decide },
  { original := ⟨57933, by norm_num⟩, p := 720991, hp := Block57856.hp720991, r := 187075, t := 340074, hrt := by decide, hc1 := Block57856.hc1720991, hpExp := Block57856.hpExp720991, ht := by decide },
  { original := ⟨57934, by norm_num⟩, p := 720991, hp := Block57856.hp720991, r := 354063, t := 637326, hrt := by decide, hc1 := Block57856.hc1720991, hpExp := Block57856.hpExp720991, ht := by decide },
  { original := ⟨57935, by norm_num⟩, p := 720991, hp := Block57856.hp720991, r := 701201, t := 464582, hrt := by decide, hc1 := Block57856.hc1720991, hpExp := Block57856.hpExp720991, ht := by decide },
  { original := ⟨57936, by norm_num⟩, p := 720997, hp := Block57856.hp720997, r := 499464, t := 29127, hrt := by decide, hc1 := Block57856.hc1720997, hpExp := Block57856.hpExp720997, ht := by decide },
  { original := ⟨57937, by norm_num⟩, p := 721013, hp := Block57856.hp721013, r := 208692, t := 243551, hrt := by decide, hc1 := Block57856.hc1721013, hpExp := Block57856.hpExp721013, ht := by decide },
  { original := ⟨57938, by norm_num⟩, p := 721057, hp := Block57856.hp721057, r := 543714, t := 608021, hrt := by decide, hc1 := Block57856.hc1721057, hpExp := Block57856.hpExp721057, ht := by decide },
  { original := ⟨57939, by norm_num⟩, p := 721079, hp := Block57856.hp721079, r := 24807, t := 715991, hrt := by decide, hc1 := Block57856.hc1721079, hpExp := Block57856.hpExp721079, ht := by decide },
  { original := ⟨57940, by norm_num⟩, p := 721087, hp := Block57856.hp721087, r := 551052, t := 234143, hrt := by decide, hc1 := Block57856.hc1721087, hpExp := Block57856.hpExp721087, ht := by decide },
  { original := ⟨57941, by norm_num⟩, p := 721109, hp := Block57856.hp721109, r := 529199, t := 173738, hrt := by decide, hc1 := Block57856.hc1721109, hpExp := Block57856.hpExp721109, ht := by decide },
  { original := ⟨57942, by norm_num⟩, p := 721111, hp := Block57856.hp721111, r := 498628, t := 12957, hrt := by decide, hc1 := Block57856.hc1721111, hpExp := Block57856.hpExp721111, ht := by decide },
  { original := ⟨57943, by norm_num⟩, p := 721117, hp := Block57856.hp721117, r := 702532, t := 116306, hrt := by decide, hc1 := Block57856.hc1721117, hpExp := Block57856.hpExp721117, ht := by decide },
  { original := ⟨57944, by norm_num⟩, p := 721159, hp := Block57856.hp721159, r := 534605, t := 236841, hrt := by decide, hc1 := Block57856.hc1721159, hpExp := Block57856.hpExp721159, ht := by decide },
  { original := ⟨57945, by norm_num⟩, p := 721169, hp := Block57856.hp721169, r := 93366, t := 562513, hrt := by decide, hc1 := Block57856.hc1721169, hpExp := Block57856.hpExp721169, ht := by decide },
  { original := ⟨57946, by norm_num⟩, p := 721177, hp := Block57856.hp721177, r := 594223, t := 266217, hrt := by decide, hc1 := Block57856.hc1721177, hpExp := Block57856.hpExp721177, ht := by decide },
  { original := ⟨57947, by norm_num⟩, p := 721181, hp := Block57856.hp721181, r := 709937, t := 364744, hrt := by decide, hc1 := Block57856.hc1721181, hpExp := Block57856.hpExp721181, ht := by decide },
  { original := ⟨57948, by norm_num⟩, p := 721199, hp := Block57856.hp721199, r := 23374, t := 376323, hrt := by decide, hc1 := Block57856.hc1721199, hpExp := Block57856.hpExp721199, ht := by decide },
  { original := ⟨57949, by norm_num⟩, p := 721199, hp := Block57856.hp721199, r := 247390, t := 227946, hrt := by decide, hc1 := Block57856.hc1721199, hpExp := Block57856.hpExp721199, ht := by decide },
  { original := ⟨57950, by norm_num⟩, p := 721199, hp := Block57856.hp721199, r := 522146, t := 116930, hrt := by decide, hc1 := Block57856.hc1721199, hpExp := Block57856.hpExp721199, ht := by decide },
  { original := ⟨57951, by norm_num⟩, p := 721207, hp := Block57856.hp721207, r := 490804, t := 583522, hrt := by decide, hc1 := Block57856.hc1721207, hpExp := Block57856.hpExp721207, ht := by decide },
  { original := ⟨57952, by norm_num⟩, p := 721213, hp := Block57856.hp721213, r := 31378, t := 372579, hrt := by decide, hc1 := Block57856.hc1721213, hpExp := Block57856.hpExp721213, ht := by decide },
  { original := ⟨57953, by norm_num⟩, p := 721213, hp := Block57856.hp721213, r := 695341, t := 412354, hrt := by decide, hc1 := Block57856.hc1721213, hpExp := Block57856.hpExp721213, ht := by decide },
  { original := ⟨57954, by norm_num⟩, p := 721213, hp := Block57856.hp721213, r := 695628, t := 657493, hrt := by decide, hc1 := Block57856.hc1721213, hpExp := Block57856.hpExp721213, ht := by decide },
  { original := ⟨57955, by norm_num⟩, p := 721219, hp := Block57856.hp721219, r := 207826, t := 372674, hrt := by decide, hc1 := Block57856.hc1721219, hpExp := Block57856.hpExp721219, ht := by decide },
  { original := ⟨57956, by norm_num⟩, p := 721223, hp := Block57856.hp721223, r := 143097, t := 338591, hrt := by decide, hc1 := Block57856.hc1721223, hpExp := Block57856.hpExp721223, ht := by decide },
  { original := ⟨57957, by norm_num⟩, p := 721283, hp := Block57856.hp721283, r := 391163, t := 498790, hrt := by decide, hc1 := Block57856.hc1721283, hpExp := Block57856.hpExp721283, ht := by decide },
  { original := ⟨57958, by norm_num⟩, p := 721321, hp := Block57856.hp721321, r := 637792, t := 299065, hrt := by decide, hc1 := Block57856.hc1721321, hpExp := Block57856.hpExp721321, ht := by decide },
  { original := ⟨57959, by norm_num⟩, p := 721333, hp := Block57856.hp721333, r := 41793, t := 50092, hrt := by decide, hc1 := Block57856.hc1721333, hpExp := Block57856.hpExp721333, ht := by decide },
  { original := ⟨57960, by norm_num⟩, p := 721337, hp := Block57856.hp721337, r := 103849, t := 201958, hrt := by decide, hc1 := Block57856.hc1721337, hpExp := Block57856.hpExp721337, ht := by decide },
  { original := ⟨57961, by norm_num⟩, p := 721363, hp := Block57856.hp721363, r := 554824, t := 180625, hrt := by decide, hc1 := Block57856.hc1721363, hpExp := Block57856.hpExp721363, ht := by decide },
  { original := ⟨57962, by norm_num⟩, p := 721379, hp := Block57856.hp721379, r := 718660, t := 578594, hrt := by decide, hc1 := Block57856.hc1721379, hpExp := Block57856.hpExp721379, ht := by decide },
  { original := ⟨57963, by norm_num⟩, p := 721381, hp := Block57856.hp721381, r := 264995, t := 700062, hrt := by decide, hc1 := Block57856.hc1721381, hpExp := Block57856.hpExp721381, ht := by decide },
  { original := ⟨57964, by norm_num⟩, p := 721397, hp := Block57856.hp721397, r := 162692, t := 65097, hrt := by decide, hc1 := Block57856.hc1721397, hpExp := Block57856.hpExp721397, ht := by decide },
  { original := ⟨57965, by norm_num⟩, p := 721397, hp := Block57856.hp721397, r := 199900, t := 599290, hrt := by decide, hc1 := Block57856.hc1721397, hpExp := Block57856.hpExp721397, ht := by decide },
  { original := ⟨57966, by norm_num⟩, p := 721397, hp := Block57856.hp721397, r := 320722, t := 57010, hrt := by decide, hc1 := Block57856.hc1721397, hpExp := Block57856.hpExp721397, ht := by decide },
  { original := ⟨57967, by norm_num⟩, p := 721439, hp := Block57856.hp721439, r := 281553, t := 101897, hrt := by decide, hc1 := Block57856.hc1721439, hpExp := Block57856.hpExp721439, ht := by decide },
  { original := ⟨57968, by norm_num⟩, p := 721451, hp := Block57856.hp721451, r := 47905, t := 345213, hrt := by decide, hc1 := Block57856.hc1721451, hpExp := Block57856.hpExp721451, ht := by decide },
  { original := ⟨57969, by norm_num⟩, p := 721499, hp := Block57856.hp721499, r := 73320, t := 482323, hrt := by decide, hc1 := Block57856.hc1721499, hpExp := Block57856.hpExp721499, ht := by decide },
  { original := ⟨57970, by norm_num⟩, p := 721499, hp := Block57856.hp721499, r := 299858, t := 638841, hrt := by decide, hc1 := Block57856.hc1721499, hpExp := Block57856.hpExp721499, ht := by decide },
  { original := ⟨57971, by norm_num⟩, p := 721499, hp := Block57856.hp721499, r := 583314, t := 321834, hrt := by decide, hc1 := Block57856.hc1721499, hpExp := Block57856.hpExp721499, ht := by decide },
  { original := ⟨57972, by norm_num⟩, p := 721571, hp := Block57856.hp721571, r := 112867, t := 647443, hrt := by decide, hc1 := Block57856.hc1721571, hpExp := Block57856.hpExp721571, ht := by decide },
  { original := ⟨57973, by norm_num⟩, p := 721571, hp := Block57856.hp721571, r := 140168, t := 440126, hrt := by decide, hc1 := Block57856.hc1721571, hpExp := Block57856.hpExp721571, ht := by decide },
  { original := ⟨57974, by norm_num⟩, p := 721571, hp := Block57856.hp721571, r := 523130, t := 355573, hrt := by decide, hc1 := Block57856.hc1721571, hpExp := Block57856.hpExp721571, ht := by decide },
  { original := ⟨57975, by norm_num⟩, p := 721577, hp := Block57856.hp721577, r := 367909, t := 169523, hrt := by decide, hc1 := Block57856.hc1721577, hpExp := Block57856.hpExp721577, ht := by decide },
  { original := ⟨57976, by norm_num⟩, p := 721597, hp := Block57856.hp721597, r := 617414, t := 177651, hrt := by decide, hc1 := Block57856.hc1721597, hpExp := Block57856.hpExp721597, ht := by decide },
  { original := ⟨57977, by norm_num⟩, p := 721613, hp := Block57856.hp721613, r := 108215, t := 466558, hrt := by decide, hc1 := Block57856.hc1721613, hpExp := Block57856.hpExp721613, ht := by decide },
  { original := ⟨57978, by norm_num⟩, p := 721613, hp := Block57856.hp721613, r := 391810, t := 469106, hrt := by decide, hc1 := Block57856.hc1721613, hpExp := Block57856.hpExp721613, ht := by decide },
  { original := ⟨57979, by norm_num⟩, p := 721613, hp := Block57856.hp721613, r := 489592, t := 507562, hrt := by decide, hc1 := Block57856.hc1721613, hpExp := Block57856.hpExp721613, ht := by decide },
  { original := ⟨57980, by norm_num⟩, p := 721621, hp := Block57856.hp721621, r := 124475, t := 2500, hrt := by decide, hc1 := Block57856.hc1721621, hpExp := Block57856.hpExp721621, ht := by decide },
  { original := ⟨57981, by norm_num⟩, p := 721631, hp := Block57856.hp721631, r := 630248, t := 151822, hrt := by decide, hc1 := Block57856.hc1721631, hpExp := Block57856.hpExp721631, ht := by decide },
  { original := ⟨57982, by norm_num⟩, p := 721687, hp := Block57856.hp721687, r := 47773, t := 502443, hrt := by decide, hc1 := Block57856.hc1721687, hpExp := Block57856.hpExp721687, ht := by decide },
  { original := ⟨57983, by norm_num⟩, p := 721687, hp := Block57856.hp721687, r := 461026, t := 128870, hrt := by decide, hc1 := Block57856.hc1721687, hpExp := Block57856.hpExp721687, ht := by decide },
  { original := ⟨57984, by norm_num⟩, p := 721687, hp := Block57856.hp721687, r := 465256, t := 90374, hrt := by decide, hc1 := Block57856.hc1721687, hpExp := Block57856.hpExp721687, ht := by decide },
  { original := ⟨57985, by norm_num⟩, p := 721697, hp := Block57856.hp721697, r := 514124, t := 626372, hrt := by decide, hc1 := Block57856.hc1721697, hpExp := Block57856.hpExp721697, ht := by decide },
  { original := ⟨57986, by norm_num⟩, p := 721733, hp := Block57856.hp721733, r := 261662, t := 435776, hrt := by decide, hc1 := Block57856.hc1721733, hpExp := Block57856.hpExp721733, ht := by decide },
  { original := ⟨57987, by norm_num⟩, p := 721739, hp := Block57856.hp721739, r := 713923, t := 408093, hrt := by decide, hc1 := Block57856.hc1721739, hpExp := Block57856.hpExp721739, ht := by decide },
  { original := ⟨57988, by norm_num⟩, p := 721843, hp := Block57856.hp721843, r := 167282, t := 132461, hrt := by decide, hc1 := Block57856.hc1721843, hpExp := Block57856.hpExp721843, ht := by decide },
  { original := ⟨57989, by norm_num⟩, p := 721843, hp := Block57856.hp721843, r := 349101, t := 264394, hrt := by decide, hc1 := Block57856.hc1721843, hpExp := Block57856.hpExp721843, ht := by decide },
  { original := ⟨57990, by norm_num⟩, p := 721843, hp := Block57856.hp721843, r := 411947, t := 324988, hrt := by decide, hc1 := Block57856.hc1721843, hpExp := Block57856.hpExp721843, ht := by decide },
  { original := ⟨57991, by norm_num⟩, p := 721891, hp := Block57856.hp721891, r := 178783, t := 164942, hrt := by decide, hc1 := Block57856.hc1721891, hpExp := Block57856.hpExp721891, ht := by decide },
  { original := ⟨57992, by norm_num⟩, p := 721909, hp := Block57856.hp721909, r := 590646, t := 690410, hrt := by decide, hc1 := Block57856.hc1721909, hpExp := Block57856.hpExp721909, ht := by decide },
  { original := ⟨57993, by norm_num⟩, p := 721909, hp := Block57856.hp721909, r := 631788, t := 1342, hrt := by decide, hc1 := Block57856.hc1721909, hpExp := Block57856.hpExp721909, ht := by decide },
  { original := ⟨57994, by norm_num⟩, p := 721909, hp := Block57856.hp721909, r := 665908, t := 30157, hrt := by decide, hc1 := Block57856.hc1721909, hpExp := Block57856.hpExp721909, ht := by decide },
  { original := ⟨57995, by norm_num⟩, p := 721991, hp := Block57856.hp721991, r := 34130, t := 35453, hrt := by decide, hc1 := Block57856.hc1721991, hpExp := Block57856.hpExp721991, ht := by decide },
  { original := ⟨57996, by norm_num⟩, p := 722023, hp := Block57856.hp722023, r := 15216, t := 132643, hrt := by decide, hc1 := Block57856.hc1722023, hpExp := Block57856.hpExp722023, ht := by decide },
  { original := ⟨57997, by norm_num⟩, p := 722047, hp := Block57856.hp722047, r := 64179, t := 483922, hrt := by decide, hc1 := Block57856.hc1722047, hpExp := Block57856.hpExp722047, ht := by decide },
  { original := ⟨57998, by norm_num⟩, p := 722047, hp := Block57856.hp722047, r := 296839, t := 613871, hrt := by decide, hc1 := Block57856.hc1722047, hpExp := Block57856.hpExp722047, ht := by decide },
  { original := ⟨57999, by norm_num⟩, p := 722047, hp := Block57856.hp722047, r := 349985, t := 346301, hrt := by decide, hc1 := Block57856.hc1722047, hpExp := Block57856.hpExp722047, ht := by decide },
  { original := ⟨58000, by norm_num⟩, p := 722119, hp := Block57856.hp722119, r := 401805, t := 453391, hrt := by decide, hc1 := Block57856.hc1722119, hpExp := Block57856.hpExp722119, ht := by decide },
  { original := ⟨58001, by norm_num⟩, p := 722123, hp := Block57856.hp722123, r := 236448, t := 470707, hrt := by decide, hc1 := Block57856.hc1722123, hpExp := Block57856.hpExp722123, ht := by decide },
  { original := ⟨58002, by norm_num⟩, p := 722147, hp := Block57856.hp722147, r := 557883, t := 112499, hrt := by decide, hc1 := Block57856.hc1722147, hpExp := Block57856.hpExp722147, ht := by decide },
  { original := ⟨58003, by norm_num⟩, p := 722149, hp := Block57856.hp722149, r := 527509, t := 558379, hrt := by decide, hc1 := Block57856.hc1722149, hpExp := Block57856.hpExp722149, ht := by decide },
  { original := ⟨58004, by norm_num⟩, p := 722153, hp := Block57856.hp722153, r := 350994, t := 324356, hrt := by decide, hc1 := Block57856.hc1722153, hpExp := Block57856.hpExp722153, ht := by decide },
  { original := ⟨58005, by norm_num⟩, p := 722159, hp := Block57856.hp722159, r := 270011, t := 390514, hrt := by decide, hc1 := Block57856.hc1722159, hpExp := Block57856.hpExp722159, ht := by decide },
  { original := ⟨58006, by norm_num⟩, p := 722213, hp := Block57856.hp722213, r := 141124, t := 214043, hrt := by decide, hc1 := Block57856.hc1722213, hpExp := Block57856.hpExp722213, ht := by decide },
  { original := ⟨58007, by norm_num⟩, p := 722237, hp := Block57856.hp722237, r := 216018, t := 228118, hrt := by decide, hc1 := Block57856.hc1722237, hpExp := Block57856.hpExp722237, ht := by decide },
  { original := ⟨58008, by norm_num⟩, p := 722243, hp := Block57856.hp722243, r := 235271, t := 720302, hrt := by decide, hc1 := Block57856.hc1722243, hpExp := Block57856.hpExp722243, ht := by decide },
  { original := ⟨58009, by norm_num⟩, p := 722257, hp := Block57856.hp722257, r := 90475, t := 236251, hrt := by decide, hc1 := Block57856.hc1722257, hpExp := Block57856.hpExp722257, ht := by decide },
  { original := ⟨58010, by norm_num⟩, p := 722257, hp := Block57856.hp722257, r := 422237, t := 418831, hrt := by decide, hc1 := Block57856.hc1722257, hpExp := Block57856.hpExp722257, ht := by decide },
  { original := ⟨58011, by norm_num⟩, p := 722257, hp := Block57856.hp722257, r := 626778, t := 67175, hrt := by decide, hc1 := Block57856.hc1722257, hpExp := Block57856.hpExp722257, ht := by decide },
  { original := ⟨58012, by norm_num⟩, p := 722287, hp := Block57856.hp722287, r := 149213, t := 154026, hrt := by decide, hc1 := Block57856.hc1722287, hpExp := Block57856.hpExp722287, ht := by decide },
  { original := ⟨58013, by norm_num⟩, p := 722299, hp := Block57856.hp722299, r := 471677, t := 354123, hrt := by decide, hc1 := Block57856.hc1722299, hpExp := Block57856.hpExp722299, ht := by decide },
  { original := ⟨58014, by norm_num⟩, p := 722311, hp := Block57856.hp722311, r := 568698, t := 502502, hrt := by decide, hc1 := Block57856.hc1722311, hpExp := Block57856.hpExp722311, ht := by decide },
  { original := ⟨58015, by norm_num⟩, p := 722317, hp := Block57856.hp722317, r := 567998, t := 595739, hrt := by decide, hc1 := Block57856.hc1722317, hpExp := Block57856.hpExp722317, ht := by decide },
  { original := ⟨58016, by norm_num⟩, p := 722321, hp := Block57856.hp722321, r := 11997, t := 207747, hrt := by decide, hc1 := Block57856.hc1722321, hpExp := Block57856.hpExp722321, ht := by decide },
  { original := ⟨58017, by norm_num⟩, p := 722353, hp := Block57856.hp722353, r := 105175, t := 612176, hrt := by decide, hc1 := Block57856.hc1722353, hpExp := Block57856.hpExp722353, ht := by decide },
  { original := ⟨58018, by norm_num⟩, p := 722353, hp := Block57856.hp722353, r := 617036, t := 341326, hrt := by decide, hc1 := Block57856.hc1722353, hpExp := Block57856.hpExp722353, ht := by decide },
  { original := ⟨58019, by norm_num⟩, p := 722353, hp := Block57856.hp722353, r := 712333, t := 491204, hrt := by decide, hc1 := Block57856.hc1722353, hpExp := Block57856.hpExp722353, ht := by decide },
  { original := ⟨58020, by norm_num⟩, p := 722363, hp := Block57856.hp722363, r := 289374, t := 88760, hrt := by decide, hc1 := Block57856.hc1722363, hpExp := Block57856.hpExp722363, ht := by decide },
  { original := ⟨58021, by norm_num⟩, p := 722389, hp := Block57856.hp722389, r := 517281, t := 131196, hrt := by decide, hc1 := Block57856.hc1722389, hpExp := Block57856.hpExp722389, ht := by decide },
  { original := ⟨58022, by norm_num⟩, p := 722411, hp := Block57856.hp722411, r := 2336, t := 415405, hrt := by decide, hc1 := Block57856.hc1722411, hpExp := Block57856.hpExp722411, ht := by decide },
  { original := ⟨58023, by norm_num⟩, p := 722417, hp := Block57856.hp722417, r := 326698, t := 235672, hrt := by decide, hc1 := Block57856.hc1722417, hpExp := Block57856.hpExp722417, ht := by decide },
  { original := ⟨58024, by norm_num⟩, p := 722431, hp := Block57856.hp722431, r := 545934, t := 126475, hrt := by decide, hc1 := Block57856.hc1722431, hpExp := Block57856.hpExp722431, ht := by decide },
  { original := ⟨58025, by norm_num⟩, p := 722489, hp := Block57856.hp722489, r := 74656, t := 654921, hrt := by decide, hc1 := Block57856.hc1722489, hpExp := Block57856.hpExp722489, ht := by decide },
  { original := ⟨58026, by norm_num⟩, p := 722509, hp := Block57856.hp722509, r := 237079, t := 198346, hrt := by decide, hc1 := Block57856.hc1722509, hpExp := Block57856.hpExp722509, ht := by decide },
  { original := ⟨58027, by norm_num⟩, p := 722509, hp := Block57856.hp722509, r := 434621, t := 526235, hrt := by decide, hc1 := Block57856.hc1722509, hpExp := Block57856.hpExp722509, ht := by decide },
  { original := ⟨58028, by norm_num⟩, p := 722509, hp := Block57856.hp722509, r := 487642, t := 720437, hrt := by decide, hc1 := Block57856.hc1722509, hpExp := Block57856.hpExp722509, ht := by decide },
  { original := ⟨58029, by norm_num⟩, p := 722521, hp := Block57856.hp722521, r := 339085, t := 588917, hrt := by decide, hc1 := Block57856.hc1722521, hpExp := Block57856.hpExp722521, ht := by decide },
  { original := ⟨58030, by norm_num⟩, p := 722537, hp := Block57856.hp722537, r := 579749, t := 573812, hrt := by decide, hc1 := Block57856.hc1722537, hpExp := Block57856.hpExp722537, ht := by decide },
  { original := ⟨58031, by norm_num⟩, p := 722581, hp := Block57856.hp722581, r := 88313, t := 576579, hrt := by decide, hc1 := Block57856.hc1722581, hpExp := Block57856.hpExp722581, ht := by decide },
  { original := ⟨58032, by norm_num⟩, p := 722599, hp := Block57856.hp722599, r := 170334, t := 342085, hrt := by decide, hc1 := Block57856.hc1722599, hpExp := Block57856.hpExp722599, ht := by decide },
  { original := ⟨58033, by norm_num⟩, p := 722599, hp := Block57856.hp722599, r := 236390, t := 554312, hrt := by decide, hc1 := Block57856.hc1722599, hpExp := Block57856.hpExp722599, ht := by decide },
  { original := ⟨58034, by norm_num⟩, p := 722599, hp := Block57856.hp722599, r := 364188, t := 548801, hrt := by decide, hc1 := Block57856.hc1722599, hpExp := Block57856.hpExp722599, ht := by decide },
  { original := ⟨58035, by norm_num⟩, p := 722611, hp := Block57856.hp722611, r := 69530, t := 638298, hrt := by decide, hc1 := Block57856.hc1722611, hpExp := Block57856.hpExp722611, ht := by decide },
  { original := ⟨58036, by norm_num⟩, p := 722611, hp := Block57856.hp722611, r := 271106, t := 263210, hrt := by decide, hc1 := Block57856.hc1722611, hpExp := Block57856.hpExp722611, ht := by decide },
  { original := ⟨58037, by norm_num⟩, p := 722611, hp := Block57856.hp722611, r := 445093, t := 543714, hrt := by decide, hc1 := Block57856.hc1722611, hpExp := Block57856.hpExp722611, ht := by decide },
  { original := ⟨58038, by norm_num⟩, p := 722639, hp := Block57856.hp722639, r := 628902, t := 656908, hrt := by decide, hc1 := Block57856.hc1722639, hpExp := Block57856.hpExp722639, ht := by decide },
  { original := ⟨58039, by norm_num⟩, p := 722713, hp := Block57856.hp722713, r := 241981, t := 22392, hrt := by decide, hc1 := Block57856.hc1722713, hpExp := Block57856.hpExp722713, ht := by decide },
  { original := ⟨58040, by norm_num⟩, p := 722713, hp := Block57856.hp722713, r := 537231, t := 223290, hrt := by decide, hc1 := Block57856.hc1722713, hpExp := Block57856.hpExp722713, ht := by decide },
  { original := ⟨58041, by norm_num⟩, p := 722713, hp := Block57856.hp722713, r := 722695, t := 477031, hrt := by decide, hc1 := Block57856.hc1722713, hpExp := Block57856.hpExp722713, ht := by decide },
  { original := ⟨58042, by norm_num⟩, p := 722737, hp := Block57856.hp722737, r := 157864, t := 611845, hrt := by decide, hc1 := Block57856.hc1722737, hpExp := Block57856.hpExp722737, ht := by decide },
  { original := ⟨58043, by norm_num⟩, p := 722737, hp := Block57856.hp722737, r := 438601, t := 706830, hrt := by decide, hc1 := Block57856.hc1722737, hpExp := Block57856.hpExp722737, ht := by decide },
  { original := ⟨58044, by norm_num⟩, p := 722737, hp := Block57856.hp722737, r := 517058, t := 126799, hrt := by decide, hc1 := Block57856.hc1722737, hpExp := Block57856.hpExp722737, ht := by decide },
  { original := ⟨58045, by norm_num⟩, p := 722749, hp := Block57856.hp722749, r := 718291, t := 632205, hrt := by decide, hc1 := Block57856.hc1722749, hpExp := Block57856.hpExp722749, ht := by decide },
  { original := ⟨58046, by norm_num⟩, p := 722791, hp := Block57856.hp722791, r := 665975, t := 708368, hrt := by decide, hc1 := Block57856.hc1722791, hpExp := Block57856.hpExp722791, ht := by decide },
  { original := ⟨58047, by norm_num⟩, p := 722797, hp := Block57856.hp722797, r := 663680, t := 104220, hrt := by decide, hc1 := Block57856.hc1722797, hpExp := Block57856.hpExp722797, ht := by decide },
  { original := ⟨58048, by norm_num⟩, p := 722807, hp := Block57856.hp722807, r := 88103, t := 486735, hrt := by decide, hc1 := Block57856.hc1722807, hpExp := Block57856.hpExp722807, ht := by decide },
  { original := ⟨58049, by norm_num⟩, p := 722807, hp := Block57856.hp722807, r := 210650, t := 495784, hrt := by decide, hc1 := Block57856.hc1722807, hpExp := Block57856.hpExp722807, ht := by decide },
  { original := ⟨58050, by norm_num⟩, p := 722807, hp := Block57856.hp722807, r := 649159, t := 463095, hrt := by decide, hc1 := Block57856.hc1722807, hpExp := Block57856.hpExp722807, ht := by decide },
  { original := ⟨58051, by norm_num⟩, p := 722833, hp := Block57856.hp722833, r := 93514, t := 77930, hrt := by decide, hc1 := Block57856.hc1722833, hpExp := Block57856.hpExp722833, ht := by decide },
  { original := ⟨58052, by norm_num⟩, p := 722899, hp := Block57856.hp722899, r := 556390, t := 622100, hrt := by decide, hc1 := Block57856.hc1722899, hpExp := Block57856.hpExp722899, ht := by decide },
  { original := ⟨58053, by norm_num⟩, p := 722921, hp := Block57856.hp722921, r := 211437, t := 130272, hrt := by decide, hc1 := Block57856.hc1722921, hpExp := Block57856.hpExp722921, ht := by decide },
  { original := ⟨58054, by norm_num⟩, p := 722963, hp := Block57856.hp722963, r := 287206, t := 20222, hrt := by decide, hc1 := Block57856.hc1722963, hpExp := Block57856.hpExp722963, ht := by decide },
  { original := ⟨58055, by norm_num⟩, p := 722977, hp := Block57856.hp722977, r := 202689, t := 58531, hrt := by decide, hc1 := Block57856.hc1722977, hpExp := Block57856.hpExp722977, ht := by decide },
  { original := ⟨58056, by norm_num⟩, p := 722983, hp := Block57856.hp722983, r := 313266, t := 662581, hrt := by decide, hc1 := Block57856.hc1722983, hpExp := Block57856.hpExp722983, ht := by decide },
  { original := ⟨58057, by norm_num⟩, p := 723029, hp := Block57856.hp723029, r := 133903, t := 197402, hrt := by decide, hc1 := Block57856.hc1723029, hpExp := Block57856.hpExp723029, ht := by decide },
  { original := ⟨58058, by norm_num⟩, p := 723031, hp := Block57856.hp723031, r := 713065, t := 164380, hrt := by decide, hc1 := Block57856.hc1723031, hpExp := Block57856.hpExp723031, ht := by decide },
  { original := ⟨58059, by norm_num⟩, p := 723043, hp := Block57856.hp723043, r := 445987, t := 238017, hrt := by decide, hc1 := Block57856.hc1723043, hpExp := Block57856.hpExp723043, ht := by decide },
  { original := ⟨58060, by norm_num⟩, p := 723049, hp := Block57856.hp723049, r := 717461, t := 671187, hrt := by decide, hc1 := Block57856.hc1723049, hpExp := Block57856.hpExp723049, ht := by decide },
  { original := ⟨58061, by norm_num⟩, p := 723053, hp := Block57856.hp723053, r := 182828, t := 69249, hrt := by decide, hc1 := Block57856.hc1723053, hpExp := Block57856.hpExp723053, ht := by decide },
  { original := ⟨58062, by norm_num⟩, p := 723053, hp := Block57856.hp723053, r := 358048, t := 312600, hrt := by decide, hc1 := Block57856.hc1723053, hpExp := Block57856.hpExp723053, ht := by decide },
  { original := ⟨58063, by norm_num⟩, p := 723053, hp := Block57856.hp723053, r := 659161, t := 341204, hrt := by decide, hc1 := Block57856.hc1723053, hpExp := Block57856.hpExp723053, ht := by decide },
  { original := ⟨58064, by norm_num⟩, p := 723067, hp := Block57856.hp723067, r := 29320, t := 362903, hrt := by decide, hc1 := Block57856.hc1723067, hpExp := Block57856.hpExp723067, ht := by decide },
  { original := ⟨58065, by norm_num⟩, p := 723071, hp := Block57856.hp723071, r := 706280, t := 14965, hrt := by decide, hc1 := Block57856.hc1723071, hpExp := Block57856.hpExp723071, ht := by decide },
  { original := ⟨58066, by norm_num⟩, p := 723089, hp := Block57856.hp723089, r := 147976, t := 665577, hrt := by decide, hc1 := Block57856.hc1723089, hpExp := Block57856.hpExp723089, ht := by decide },
  { original := ⟨58067, by norm_num⟩, p := 723101, hp := Block57856.hp723101, r := 19371, t := 548876, hrt := by decide, hc1 := Block57856.hc1723101, hpExp := Block57856.hpExp723101, ht := by decide },
  { original := ⟨58068, by norm_num⟩, p := 723109, hp := Block57856.hp723109, r := 241535, t := 655077, hrt := by decide, hc1 := Block57856.hc1723109, hpExp := Block57856.hpExp723109, ht := by decide },
  { original := ⟨58069, by norm_num⟩, p := 723119, hp := Block57856.hp723119, r := 32868, t := 220322, hrt := by decide, hc1 := Block57856.hc1723119, hpExp := Block57856.hpExp723119, ht := by decide },
  { original := ⟨58070, by norm_num⟩, p := 723119, hp := Block57856.hp723119, r := 551868, t := 80540, hrt := by decide, hc1 := Block57856.hc1723119, hpExp := Block57856.hpExp723119, ht := by decide },
  { original := ⟨58071, by norm_num⟩, p := 723119, hp := Block57856.hp723119, r := 562346, t := 422257, hrt := by decide, hc1 := Block57856.hc1723119, hpExp := Block57856.hpExp723119, ht := by decide },
  { original := ⟨58072, by norm_num⟩, p := 723157, hp := Block57856.hp723157, r := 654606, t := 100088, hrt := by decide, hc1 := Block57856.hc1723157, hpExp := Block57856.hpExp723157, ht := by decide },
  { original := ⟨58073, by norm_num⟩, p := 723161, hp := Block57856.hp723161, r := 415905, t := 8186, hrt := by decide, hc1 := Block57856.hc1723161, hpExp := Block57856.hpExp723161, ht := by decide },
  { original := ⟨58074, by norm_num⟩, p := 723169, hp := Block57856.hp723169, r := 64139, t := 14079, hrt := by decide, hc1 := Block57856.hc1723169, hpExp := Block57856.hpExp723169, ht := by decide },
  { original := ⟨58075, by norm_num⟩, p := 723169, hp := Block57856.hp723169, r := 136425, t := 692514, hrt := by decide, hc1 := Block57856.hc1723169, hpExp := Block57856.hpExp723169, ht := by decide },
  { original := ⟨58076, by norm_num⟩, p := 723169, hp := Block57856.hp723169, r := 203464, t := 16576, hrt := by decide, hc1 := Block57856.hc1723169, hpExp := Block57856.hpExp723169, ht := by decide },
  { original := ⟨58077, by norm_num⟩, p := 723227, hp := Block57856.hp723227, r := 253289, t := 704129, hrt := by decide, hc1 := Block57856.hc1723227, hpExp := Block57856.hpExp723227, ht := by decide },
  { original := ⟨58078, by norm_num⟩, p := 723227, hp := Block57856.hp723227, r := 490260, t := 154721, hrt := by decide, hc1 := Block57856.hc1723227, hpExp := Block57856.hpExp723227, ht := by decide },
  { original := ⟨58079, by norm_num⟩, p := 723227, hp := Block57856.hp723227, r := 491889, t := 587604, hrt := by decide, hc1 := Block57856.hc1723227, hpExp := Block57856.hpExp723227, ht := by decide },
  { original := ⟨58080, by norm_num⟩, p := 723257, hp := Block57856.hp723257, r := 35626, t := 476655, hrt := by decide, hc1 := Block57856.hc1723257, hpExp := Block57856.hpExp723257, ht := by decide },
  { original := ⟨58081, by norm_num⟩, p := 723257, hp := Block57856.hp723257, r := 393933, t := 468407, hrt := by decide, hc1 := Block57856.hc1723257, hpExp := Block57856.hpExp723257, ht := by decide },
  { original := ⟨58082, by norm_num⟩, p := 723257, hp := Block57856.hp723257, r := 549340, t := 501452, hrt := by decide, hc1 := Block57856.hc1723257, hpExp := Block57856.hpExp723257, ht := by decide },
  { original := ⟨58083, by norm_num⟩, p := 723259, hp := Block57856.hp723259, r := 326868, t := 72724, hrt := by decide, hc1 := Block57856.hc1723259, hpExp := Block57856.hpExp723259, ht := by decide },
  { original := ⟨58084, by norm_num⟩, p := 723259, hp := Block57856.hp723259, r := 338911, t := 453813, hrt := by decide, hc1 := Block57856.hc1723259, hpExp := Block57856.hpExp723259, ht := by decide },
  { original := ⟨58085, by norm_num⟩, p := 723259, hp := Block57856.hp723259, r := 431966, t := 196722, hrt := by decide, hc1 := Block57856.hc1723259, hpExp := Block57856.hpExp723259, ht := by decide },
  { original := ⟨58086, by norm_num⟩, p := 723271, hp := Block57856.hp723271, r := 645667, t := 564553, hrt := by decide, hc1 := Block57856.hc1723271, hpExp := Block57856.hpExp723271, ht := by decide },
  { original := ⟨58087, by norm_num⟩, p := 723293, hp := Block57856.hp723293, r := 631953, t := 423963, hrt := by decide, hc1 := Block57856.hc1723293, hpExp := Block57856.hpExp723293, ht := by decide },
  { original := ⟨58088, by norm_num⟩, p := 723319, hp := Block57856.hp723319, r := 123066, t := 473658, hrt := by decide, hc1 := Block57856.hc1723319, hpExp := Block57856.hpExp723319, ht := by decide },
  { original := ⟨58089, by norm_num⟩, p := 723319, hp := Block57856.hp723319, r := 151379, t := 316770, hrt := by decide, hc1 := Block57856.hc1723319, hpExp := Block57856.hpExp723319, ht := by decide },
  { original := ⟨58090, by norm_num⟩, p := 723319, hp := Block57856.hp723319, r := 510112, t := 656210, hrt := by decide, hc1 := Block57856.hc1723319, hpExp := Block57856.hpExp723319, ht := by decide },
  { original := ⟨58091, by norm_num⟩, p := 723337, hp := Block57856.hp723337, r := 399439, t := 658670, hrt := by decide, hc1 := Block57856.hc1723337, hpExp := Block57856.hpExp723337, ht := by decide },
  { original := ⟨58092, by norm_num⟩, p := 723361, hp := Block57856.hp723361, r := 95535, t := 130980, hrt := by decide, hc1 := Block57856.hc1723361, hpExp := Block57856.hpExp723361, ht := by decide },
  { original := ⟨58093, by norm_num⟩, p := 723361, hp := Block57856.hp723361, r := 219527, t := 548407, hrt := by decide, hc1 := Block57856.hc1723361, hpExp := Block57856.hpExp723361, ht := by decide },
  { original := ⟨58094, by norm_num⟩, p := 723361, hp := Block57856.hp723361, r := 663746, t := 43974, hrt := by decide, hc1 := Block57856.hc1723361, hpExp := Block57856.hpExp723361, ht := by decide },
  { original := ⟨58095, by norm_num⟩, p := 723379, hp := Block57856.hp723379, r := 343337, t := 557027, hrt := by decide, hc1 := Block57856.hc1723379, hpExp := Block57856.hpExp723379, ht := by decide },
  { original := ⟨58096, by norm_num⟩, p := 723391, hp := Block57856.hp723391, r := 421171, t := 230291, hrt := by decide, hc1 := Block57856.hc1723391, hpExp := Block57856.hpExp723391, ht := by decide },
  { original := ⟨58097, by norm_num⟩, p := 723407, hp := Block57856.hp723407, r := 669663, t := 45061, hrt := by decide, hc1 := Block57856.hc1723407, hpExp := Block57856.hpExp723407, ht := by decide },
  { original := ⟨58098, by norm_num⟩, p := 723413, hp := Block57856.hp723413, r := 28494, t := 348888, hrt := by decide, hc1 := Block57856.hc1723413, hpExp := Block57856.hpExp723413, ht := by decide },
  { original := ⟨58099, by norm_num⟩, p := 723421, hp := Block57856.hp723421, r := 521959, t := 324410, hrt := by decide, hc1 := Block57856.hc1723421, hpExp := Block57856.hpExp723421, ht := by decide },
  { original := ⟨58100, by norm_num⟩, p := 723439, hp := Block57856.hp723439, r := 556564, t := 329974, hrt := by decide, hc1 := Block57856.hc1723439, hpExp := Block57856.hpExp723439, ht := by decide },
  { original := ⟨58101, by norm_num⟩, p := 723451, hp := Block57856.hp723451, r := 147946, t := 437901, hrt := by decide, hc1 := Block57856.hc1723451, hpExp := Block57856.hpExp723451, ht := by decide },
  { original := ⟨58102, by norm_num⟩, p := 723467, hp := Block57856.hp723467, r := 285175, t := 221558, hrt := by decide, hc1 := Block57856.hc1723467, hpExp := Block57856.hpExp723467, ht := by decide },
  { original := ⟨58103, by norm_num⟩, p := 723479, hp := Block57856.hp723479, r := 526048, t := 473902, hrt := by decide, hc1 := Block57856.hc1723479, hpExp := Block57856.hpExp723479, ht := by decide },
  { original := ⟨58104, by norm_num⟩, p := 723553, hp := Block57856.hp723553, r := 531602, t := 648497, hrt := by decide, hc1 := Block57856.hc1723553, hpExp := Block57856.hpExp723553, ht := by decide },
  { original := ⟨58105, by norm_num⟩, p := 723553, hp := Block57856.hp723553, r := 581379, t := 192182, hrt := by decide, hc1 := Block57856.hc1723553, hpExp := Block57856.hpExp723553, ht := by decide },
  { original := ⟨58106, by norm_num⟩, p := 723553, hp := Block57856.hp723553, r := 609551, t := 606427, hrt := by decide, hc1 := Block57856.hc1723553, hpExp := Block57856.hpExp723553, ht := by decide },
  { original := ⟨58107, by norm_num⟩, p := 723601, hp := Block57856.hp723601, r := 292554, t := 172367, hrt := by decide, hc1 := Block57856.hc1723601, hpExp := Block57856.hpExp723601, ht := by decide },
  { original := ⟨58108, by norm_num⟩, p := 723607, hp := Block57856.hp723607, r := 165157, t := 130400, hrt := by decide, hc1 := Block57856.hc1723607, hpExp := Block57856.hpExp723607, ht := by decide },
  { original := ⟨58109, by norm_num⟩, p := 723617, hp := Block57856.hp723617, r := 376214, t := 58703, hrt := by decide, hc1 := Block57856.hc1723617, hpExp := Block57856.hpExp723617, ht := by decide },
  { original := ⟨58110, by norm_num⟩, p := 723623, hp := Block57856.hp723623, r := 221605, t := 33308, hrt := by decide, hc1 := Block57856.hc1723623, hpExp := Block57856.hpExp723623, ht := by decide },
  { original := ⟨58111, by norm_num⟩, p := 723661, hp := Block57856.hp723661, r := 63476, t := 53927, hrt := by decide, hc1 := Block57856.hc1723661, hpExp := Block57856.hpExp723661, ht := by decide },
  { original := ⟨58112, by norm_num⟩, p := 723727, hp := Block57856.hp723727, r := 5322, t := 527435, hrt := by decide, hc1 := Block57856.hc1723727, hpExp := Block57856.hpExp723727, ht := by decide },
  { original := ⟨58113, by norm_num⟩, p := 723727, hp := Block57856.hp723727, r := 183182, t := 696582, hrt := by decide, hc1 := Block57856.hc1723727, hpExp := Block57856.hpExp723727, ht := by decide },
  { original := ⟨58114, by norm_num⟩, p := 723727, hp := Block57856.hp723727, r := 436480, t := 223437, hrt := by decide, hc1 := Block57856.hc1723727, hpExp := Block57856.hpExp723727, ht := by decide },
  { original := ⟨58115, by norm_num⟩, p := 723761, hp := Block57856.hp723761, r := 722674, t := 229813, hrt := by decide, hc1 := Block57856.hc1723761, hpExp := Block57856.hpExp723761, ht := by decide },
  { original := ⟨58116, by norm_num⟩, p := 723791, hp := Block57856.hp723791, r := 595791, t := 155384, hrt := by decide, hc1 := Block57856.hc1723791, hpExp := Block57856.hpExp723791, ht := by decide },
  { original := ⟨58117, by norm_num⟩, p := 723797, hp := Block57856.hp723797, r := 717733, t := 530569, hrt := by decide, hc1 := Block57856.hc1723797, hpExp := Block57856.hpExp723797, ht := by decide },
  { original := ⟨58118, by norm_num⟩, p := 723799, hp := Block57856.hp723799, r := 367101, t := 179557, hrt := by decide, hc1 := Block57856.hc1723799, hpExp := Block57856.hpExp723799, ht := by decide },
  { original := ⟨58119, by norm_num⟩, p := 723823, hp := Block57856.hp723823, r := 237068, t := 297847, hrt := by decide, hc1 := Block57856.hc1723823, hpExp := Block57856.hpExp723823, ht := by decide },
  { original := ⟨58120, by norm_num⟩, p := 723839, hp := Block57856.hp723839, r := 428746, t := 15250, hrt := by decide, hc1 := Block57856.hc1723839, hpExp := Block57856.hpExp723839, ht := by decide },
  { original := ⟨58121, by norm_num⟩, p := 723851, hp := Block57856.hp723851, r := 595575, t := 221866, hrt := by decide, hc1 := Block57856.hc1723851, hpExp := Block57856.hpExp723851, ht := by decide },
  { original := ⟨58122, by norm_num⟩, p := 723859, hp := Block57856.hp723859, r := 47664, t := 704401, hrt := by decide, hc1 := Block57856.hc1723859, hpExp := Block57856.hpExp723859, ht := by decide },
  { original := ⟨58123, by norm_num⟩, p := 723893, hp := Block57856.hp723893, r := 530990, t := 517038, hrt := by decide, hc1 := Block57856.hc1723893, hpExp := Block57856.hpExp723893, ht := by decide },
  { original := ⟨58124, by norm_num⟩, p := 723901, hp := Block57856.hp723901, r := 319537, t := 336820, hrt := by decide, hc1 := Block57856.hc1723901, hpExp := Block57856.hpExp723901, ht := by decide },
  { original := ⟨58125, by norm_num⟩, p := 723907, hp := Block57856.hp723907, r := 191692, t := 219748, hrt := by decide, hc1 := Block57856.hc1723907, hpExp := Block57856.hpExp723907, ht := by decide },
  { original := ⟨58126, by norm_num⟩, p := 723917, hp := Block57856.hp723917, r := 151135, t := 98578, hrt := by decide, hc1 := Block57856.hc1723917, hpExp := Block57856.hpExp723917, ht := by decide },
  { original := ⟨58127, by norm_num⟩, p := 723923, hp := Block57856.hp723923, r := 238542, t := 80262, hrt := by decide, hc1 := Block57856.hc1723923, hpExp := Block57856.hpExp723923, ht := by decide },
  { original := ⟨58128, by norm_num⟩, p := 723949, hp := Block57856.hp723949, r := 687172, t := 468326, hrt := by decide, hc1 := Block57856.hc1723949, hpExp := Block57856.hpExp723949, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime57856 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert57856 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert57856_original : CertSeq 57856 cert57856 := by intro i; fin_cases i <;> rfl

theorem cert57856_rawRoot (i : Fin 256) : rawEval (cert57856 i).p (cert57856 i).r = 0 := by
  exact cert_rawRoot (cert57856 i)

@[simp] theorem prime57856_absNorm (i : Fin 256) :
    (prime57856 i).asIdeal.absNorm = (cert57856 i).p := by
  simp [prime57856]

@[simp] theorem prime57856_inertiaDeg (i : Fin 256) :
    (prime57856 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime57856]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert57856_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert57856_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime57856_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime57856_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
