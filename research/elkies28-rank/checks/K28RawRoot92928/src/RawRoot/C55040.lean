import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block55040
theorem hp682489 : Nat.Prime 682489 := by norm_num
theorem hc1682489 : (K28Cubic.c1 : ZMod 682489) ≠ 0 := by decide
theorem hpExp682489 : ¬ 682489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 682489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp682511 : Nat.Prime 682511 := by norm_num
theorem hc1682511 : (K28Cubic.c1 : ZMod 682511) ≠ 0 := by decide
theorem hpExp682511 : ¬ 682511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 682511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp682531 : Nat.Prime 682531 := by norm_num
theorem hc1682531 : (K28Cubic.c1 : ZMod 682531) ≠ 0 := by decide
theorem hpExp682531 : ¬ 682531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 682531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp682547 : Nat.Prime 682547 := by norm_num
theorem hc1682547 : (K28Cubic.c1 : ZMod 682547) ≠ 0 := by decide
theorem hpExp682547 : ¬ 682547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 682547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp682607 : Nat.Prime 682607 := by norm_num
theorem hc1682607 : (K28Cubic.c1 : ZMod 682607) ≠ 0 := by decide
theorem hpExp682607 : ¬ 682607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 682607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp682637 : Nat.Prime 682637 := by norm_num
theorem hc1682637 : (K28Cubic.c1 : ZMod 682637) ≠ 0 := by decide
theorem hpExp682637 : ¬ 682637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 682637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp682657 : Nat.Prime 682657 := by norm_num
theorem hc1682657 : (K28Cubic.c1 : ZMod 682657) ≠ 0 := by decide
theorem hpExp682657 : ¬ 682657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 682657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp682673 : Nat.Prime 682673 := by norm_num
theorem hc1682673 : (K28Cubic.c1 : ZMod 682673) ≠ 0 := by decide
theorem hpExp682673 : ¬ 682673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 682673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp682679 : Nat.Prime 682679 := by norm_num
theorem hc1682679 : (K28Cubic.c1 : ZMod 682679) ≠ 0 := by decide
theorem hpExp682679 : ¬ 682679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 682679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp682699 : Nat.Prime 682699 := by norm_num
theorem hc1682699 : (K28Cubic.c1 : ZMod 682699) ≠ 0 := by decide
theorem hpExp682699 : ¬ 682699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 682699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp682729 : Nat.Prime 682729 := by norm_num
theorem hc1682729 : (K28Cubic.c1 : ZMod 682729) ≠ 0 := by decide
theorem hpExp682729 : ¬ 682729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 682729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp682739 : Nat.Prime 682739 := by norm_num
theorem hc1682739 : (K28Cubic.c1 : ZMod 682739) ≠ 0 := by decide
theorem hpExp682739 : ¬ 682739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 682739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp682763 : Nat.Prime 682763 := by norm_num
theorem hc1682763 : (K28Cubic.c1 : ZMod 682763) ≠ 0 := by decide
theorem hpExp682763 : ¬ 682763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 682763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp682789 : Nat.Prime 682789 := by norm_num
theorem hc1682789 : (K28Cubic.c1 : ZMod 682789) ≠ 0 := by decide
theorem hpExp682789 : ¬ 682789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 682789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp682819 : Nat.Prime 682819 := by norm_num
theorem hc1682819 : (K28Cubic.c1 : ZMod 682819) ≠ 0 := by decide
theorem hpExp682819 : ¬ 682819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 682819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp682901 : Nat.Prime 682901 := by norm_num
theorem hc1682901 : (K28Cubic.c1 : ZMod 682901) ≠ 0 := by decide
theorem hpExp682901 : ¬ 682901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 682901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp682933 : Nat.Prime 682933 := by norm_num
theorem hc1682933 : (K28Cubic.c1 : ZMod 682933) ≠ 0 := by decide
theorem hpExp682933 : ¬ 682933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 682933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp682967 : Nat.Prime 682967 := by norm_num
theorem hc1682967 : (K28Cubic.c1 : ZMod 682967) ≠ 0 := by decide
theorem hpExp682967 : ¬ 682967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 682967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp683003 : Nat.Prime 683003 := by norm_num
theorem hc1683003 : (K28Cubic.c1 : ZMod 683003) ≠ 0 := by decide
theorem hpExp683003 : ¬ 683003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 683003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp683041 : Nat.Prime 683041 := by norm_num
theorem hc1683041 : (K28Cubic.c1 : ZMod 683041) ≠ 0 := by decide
theorem hpExp683041 : ¬ 683041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 683041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp683071 : Nat.Prime 683071 := by norm_num
theorem hc1683071 : (K28Cubic.c1 : ZMod 683071) ≠ 0 := by decide
theorem hpExp683071 : ¬ 683071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 683071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp683083 : Nat.Prime 683083 := by norm_num
theorem hc1683083 : (K28Cubic.c1 : ZMod 683083) ≠ 0 := by decide
theorem hpExp683083 : ¬ 683083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 683083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp683129 : Nat.Prime 683129 := by norm_num
theorem hc1683129 : (K28Cubic.c1 : ZMod 683129) ≠ 0 := by decide
theorem hpExp683129 : ¬ 683129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 683129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp683143 : Nat.Prime 683143 := by norm_num
theorem hc1683143 : (K28Cubic.c1 : ZMod 683143) ≠ 0 := by decide
theorem hpExp683143 : ¬ 683143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 683143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp683149 : Nat.Prime 683149 := by norm_num
theorem hc1683149 : (K28Cubic.c1 : ZMod 683149) ≠ 0 := by decide
theorem hpExp683149 : ¬ 683149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 683149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp683159 : Nat.Prime 683159 := by norm_num
theorem hc1683159 : (K28Cubic.c1 : ZMod 683159) ≠ 0 := by decide
theorem hpExp683159 : ¬ 683159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 683159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp683231 : Nat.Prime 683231 := by norm_num
theorem hc1683231 : (K28Cubic.c1 : ZMod 683231) ≠ 0 := by decide
theorem hpExp683231 : ¬ 683231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 683231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp683257 : Nat.Prime 683257 := by norm_num
theorem hc1683257 : (K28Cubic.c1 : ZMod 683257) ≠ 0 := by decide
theorem hpExp683257 : ¬ 683257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 683257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp683299 : Nat.Prime 683299 := by norm_num
theorem hc1683299 : (K28Cubic.c1 : ZMod 683299) ≠ 0 := by decide
theorem hpExp683299 : ¬ 683299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 683299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp683323 : Nat.Prime 683323 := by norm_num
theorem hc1683323 : (K28Cubic.c1 : ZMod 683323) ≠ 0 := by decide
theorem hpExp683323 : ¬ 683323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 683323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp683341 : Nat.Prime 683341 := by norm_num
theorem hc1683341 : (K28Cubic.c1 : ZMod 683341) ≠ 0 := by decide
theorem hpExp683341 : ¬ 683341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 683341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp683351 : Nat.Prime 683351 := by norm_num
theorem hc1683351 : (K28Cubic.c1 : ZMod 683351) ≠ 0 := by decide
theorem hpExp683351 : ¬ 683351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 683351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp683377 : Nat.Prime 683377 := by norm_num
theorem hc1683377 : (K28Cubic.c1 : ZMod 683377) ≠ 0 := by decide
theorem hpExp683377 : ¬ 683377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 683377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp683401 : Nat.Prime 683401 := by norm_num
theorem hc1683401 : (K28Cubic.c1 : ZMod 683401) ≠ 0 := by decide
theorem hpExp683401 : ¬ 683401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 683401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp683407 : Nat.Prime 683407 := by norm_num
theorem hc1683407 : (K28Cubic.c1 : ZMod 683407) ≠ 0 := by decide
theorem hpExp683407 : ¬ 683407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 683407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp683437 : Nat.Prime 683437 := by norm_num
theorem hc1683437 : (K28Cubic.c1 : ZMod 683437) ≠ 0 := by decide
theorem hpExp683437 : ¬ 683437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 683437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp683453 : Nat.Prime 683453 := by norm_num
theorem hc1683453 : (K28Cubic.c1 : ZMod 683453) ≠ 0 := by decide
theorem hpExp683453 : ¬ 683453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 683453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp683471 : Nat.Prime 683471 := by norm_num
theorem hc1683471 : (K28Cubic.c1 : ZMod 683471) ≠ 0 := by decide
theorem hpExp683471 : ¬ 683471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 683471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp683477 : Nat.Prime 683477 := by norm_num
theorem hc1683477 : (K28Cubic.c1 : ZMod 683477) ≠ 0 := by decide
theorem hpExp683477 : ¬ 683477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 683477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp683483 : Nat.Prime 683483 := by norm_num
theorem hc1683483 : (K28Cubic.c1 : ZMod 683483) ≠ 0 := by decide
theorem hpExp683483 : ¬ 683483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 683483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp683489 : Nat.Prime 683489 := by norm_num
theorem hc1683489 : (K28Cubic.c1 : ZMod 683489) ≠ 0 := by decide
theorem hpExp683489 : ¬ 683489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 683489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp683503 : Nat.Prime 683503 := by norm_num
theorem hc1683503 : (K28Cubic.c1 : ZMod 683503) ≠ 0 := by decide
theorem hpExp683503 : ¬ 683503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 683503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp683513 : Nat.Prime 683513 := by norm_num
theorem hc1683513 : (K28Cubic.c1 : ZMod 683513) ≠ 0 := by decide
theorem hpExp683513 : ¬ 683513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 683513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp683567 : Nat.Prime 683567 := by norm_num
theorem hc1683567 : (K28Cubic.c1 : ZMod 683567) ≠ 0 := by decide
theorem hpExp683567 : ¬ 683567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 683567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp683591 : Nat.Prime 683591 := by norm_num
theorem hc1683591 : (K28Cubic.c1 : ZMod 683591) ≠ 0 := by decide
theorem hpExp683591 : ¬ 683591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 683591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp683653 : Nat.Prime 683653 := by norm_num
theorem hc1683653 : (K28Cubic.c1 : ZMod 683653) ≠ 0 := by decide
theorem hpExp683653 : ¬ 683653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 683653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp683681 : Nat.Prime 683681 := by norm_num
theorem hc1683681 : (K28Cubic.c1 : ZMod 683681) ≠ 0 := by decide
theorem hpExp683681 : ¬ 683681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 683681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp683687 : Nat.Prime 683687 := by norm_num
theorem hc1683687 : (K28Cubic.c1 : ZMod 683687) ≠ 0 := by decide
theorem hpExp683687 : ¬ 683687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 683687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp683699 : Nat.Prime 683699 := by norm_num
theorem hc1683699 : (K28Cubic.c1 : ZMod 683699) ≠ 0 := by decide
theorem hpExp683699 : ¬ 683699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 683699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp683701 : Nat.Prime 683701 := by norm_num
theorem hc1683701 : (K28Cubic.c1 : ZMod 683701) ≠ 0 := by decide
theorem hpExp683701 : ¬ 683701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 683701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp683731 : Nat.Prime 683731 := by norm_num
theorem hc1683731 : (K28Cubic.c1 : ZMod 683731) ≠ 0 := by decide
theorem hpExp683731 : ¬ 683731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 683731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp683737 : Nat.Prime 683737 := by norm_num
theorem hc1683737 : (K28Cubic.c1 : ZMod 683737) ≠ 0 := by decide
theorem hpExp683737 : ¬ 683737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 683737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp683759 : Nat.Prime 683759 := by norm_num
theorem hc1683759 : (K28Cubic.c1 : ZMod 683759) ≠ 0 := by decide
theorem hpExp683759 : ¬ 683759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 683759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp683777 : Nat.Prime 683777 := by norm_num
theorem hc1683777 : (K28Cubic.c1 : ZMod 683777) ≠ 0 := by decide
theorem hpExp683777 : ¬ 683777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 683777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp683807 : Nat.Prime 683807 := by norm_num
theorem hc1683807 : (K28Cubic.c1 : ZMod 683807) ≠ 0 := by decide
theorem hpExp683807 : ¬ 683807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 683807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp683819 : Nat.Prime 683819 := by norm_num
theorem hc1683819 : (K28Cubic.c1 : ZMod 683819) ≠ 0 := by decide
theorem hpExp683819 : ¬ 683819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 683819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp683821 : Nat.Prime 683821 := by norm_num
theorem hc1683821 : (K28Cubic.c1 : ZMod 683821) ≠ 0 := by decide
theorem hpExp683821 : ¬ 683821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 683821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp683831 : Nat.Prime 683831 := by norm_num
theorem hc1683831 : (K28Cubic.c1 : ZMod 683831) ≠ 0 := by decide
theorem hpExp683831 : ¬ 683831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 683831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp683833 : Nat.Prime 683833 := by norm_num
theorem hc1683833 : (K28Cubic.c1 : ZMod 683833) ≠ 0 := by decide
theorem hpExp683833 : ¬ 683833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 683833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp683843 : Nat.Prime 683843 := by norm_num
theorem hc1683843 : (K28Cubic.c1 : ZMod 683843) ≠ 0 := by decide
theorem hpExp683843 : ¬ 683843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 683843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp683857 : Nat.Prime 683857 := by norm_num
theorem hc1683857 : (K28Cubic.c1 : ZMod 683857) ≠ 0 := by decide
theorem hpExp683857 : ¬ 683857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 683857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp683863 : Nat.Prime 683863 := by norm_num
theorem hc1683863 : (K28Cubic.c1 : ZMod 683863) ≠ 0 := by decide
theorem hpExp683863 : ¬ 683863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 683863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp683873 : Nat.Prime 683873 := by norm_num
theorem hc1683873 : (K28Cubic.c1 : ZMod 683873) ≠ 0 := by decide
theorem hpExp683873 : ¬ 683873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 683873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp683887 : Nat.Prime 683887 := by norm_num
theorem hc1683887 : (K28Cubic.c1 : ZMod 683887) ≠ 0 := by decide
theorem hpExp683887 : ¬ 683887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 683887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp683909 : Nat.Prime 683909 := by norm_num
theorem hc1683909 : (K28Cubic.c1 : ZMod 683909) ≠ 0 := by decide
theorem hpExp683909 : ¬ 683909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 683909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp683923 : Nat.Prime 683923 := by norm_num
theorem hc1683923 : (K28Cubic.c1 : ZMod 683923) ≠ 0 := by decide
theorem hpExp683923 : ¬ 683923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 683923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp683933 : Nat.Prime 683933 := by norm_num
theorem hc1683933 : (K28Cubic.c1 : ZMod 683933) ≠ 0 := by decide
theorem hpExp683933 : ¬ 683933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 683933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp683939 : Nat.Prime 683939 := by norm_num
theorem hc1683939 : (K28Cubic.c1 : ZMod 683939) ≠ 0 := by decide
theorem hpExp683939 : ¬ 683939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 683939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp683957 : Nat.Prime 683957 := by norm_num
theorem hc1683957 : (K28Cubic.c1 : ZMod 683957) ≠ 0 := by decide
theorem hpExp683957 : ¬ 683957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 683957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp683983 : Nat.Prime 683983 := by norm_num
theorem hc1683983 : (K28Cubic.c1 : ZMod 683983) ≠ 0 := by decide
theorem hpExp683983 : ¬ 683983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 683983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp684007 : Nat.Prime 684007 := by norm_num
theorem hc1684007 : (K28Cubic.c1 : ZMod 684007) ≠ 0 := by decide
theorem hpExp684007 : ¬ 684007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 684007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp684017 : Nat.Prime 684017 := by norm_num
theorem hc1684017 : (K28Cubic.c1 : ZMod 684017) ≠ 0 := by decide
theorem hpExp684017 : ¬ 684017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 684017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp684037 : Nat.Prime 684037 := by norm_num
theorem hc1684037 : (K28Cubic.c1 : ZMod 684037) ≠ 0 := by decide
theorem hpExp684037 : ¬ 684037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 684037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp684053 : Nat.Prime 684053 := by norm_num
theorem hc1684053 : (K28Cubic.c1 : ZMod 684053) ≠ 0 := by decide
theorem hpExp684053 : ¬ 684053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 684053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp684091 : Nat.Prime 684091 := by norm_num
theorem hc1684091 : (K28Cubic.c1 : ZMod 684091) ≠ 0 := by decide
theorem hpExp684091 : ¬ 684091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 684091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp684109 : Nat.Prime 684109 := by norm_num
theorem hc1684109 : (K28Cubic.c1 : ZMod 684109) ≠ 0 := by decide
theorem hpExp684109 : ¬ 684109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 684109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp684113 : Nat.Prime 684113 := by norm_num
theorem hc1684113 : (K28Cubic.c1 : ZMod 684113) ≠ 0 := by decide
theorem hpExp684113 : ¬ 684113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 684113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp684119 : Nat.Prime 684119 := by norm_num
theorem hc1684119 : (K28Cubic.c1 : ZMod 684119) ≠ 0 := by decide
theorem hpExp684119 : ¬ 684119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 684119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp684121 : Nat.Prime 684121 := by norm_num
theorem hc1684121 : (K28Cubic.c1 : ZMod 684121) ≠ 0 := by decide
theorem hpExp684121 : ¬ 684121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 684121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp684127 : Nat.Prime 684127 := by norm_num
theorem hc1684127 : (K28Cubic.c1 : ZMod 684127) ≠ 0 := by decide
theorem hpExp684127 : ¬ 684127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 684127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp684157 : Nat.Prime 684157 := by norm_num
theorem hc1684157 : (K28Cubic.c1 : ZMod 684157) ≠ 0 := by decide
theorem hpExp684157 : ¬ 684157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 684157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp684163 : Nat.Prime 684163 := by norm_num
theorem hc1684163 : (K28Cubic.c1 : ZMod 684163) ≠ 0 := by decide
theorem hpExp684163 : ¬ 684163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 684163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp684191 : Nat.Prime 684191 := by norm_num
theorem hc1684191 : (K28Cubic.c1 : ZMod 684191) ≠ 0 := by decide
theorem hpExp684191 : ¬ 684191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 684191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp684217 : Nat.Prime 684217 := by norm_num
theorem hc1684217 : (K28Cubic.c1 : ZMod 684217) ≠ 0 := by decide
theorem hpExp684217 : ¬ 684217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 684217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp684289 : Nat.Prime 684289 := by norm_num
theorem hc1684289 : (K28Cubic.c1 : ZMod 684289) ≠ 0 := by decide
theorem hpExp684289 : ¬ 684289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 684289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp684311 : Nat.Prime 684311 := by norm_num
theorem hc1684311 : (K28Cubic.c1 : ZMod 684311) ≠ 0 := by decide
theorem hpExp684311 : ¬ 684311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 684311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp684337 : Nat.Prime 684337 := by norm_num
theorem hc1684337 : (K28Cubic.c1 : ZMod 684337) ≠ 0 := by decide
theorem hpExp684337 : ¬ 684337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 684337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp684347 : Nat.Prime 684347 := by norm_num
theorem hc1684347 : (K28Cubic.c1 : ZMod 684347) ≠ 0 := by decide
theorem hpExp684347 : ¬ 684347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 684347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp684379 : Nat.Prime 684379 := by norm_num
theorem hc1684379 : (K28Cubic.c1 : ZMod 684379) ≠ 0 := by decide
theorem hpExp684379 : ¬ 684379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 684379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp684407 : Nat.Prime 684407 := by norm_num
theorem hc1684407 : (K28Cubic.c1 : ZMod 684407) ≠ 0 := by decide
theorem hpExp684407 : ¬ 684407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 684407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp684427 : Nat.Prime 684427 := by norm_num
theorem hc1684427 : (K28Cubic.c1 : ZMod 684427) ≠ 0 := by decide
theorem hpExp684427 : ¬ 684427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 684427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp684433 : Nat.Prime 684433 := by norm_num
theorem hc1684433 : (K28Cubic.c1 : ZMod 684433) ≠ 0 := by decide
theorem hpExp684433 : ¬ 684433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 684433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp684443 : Nat.Prime 684443 := by norm_num
theorem hc1684443 : (K28Cubic.c1 : ZMod 684443) ≠ 0 := by decide
theorem hpExp684443 : ¬ 684443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 684443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp684451 : Nat.Prime 684451 := by norm_num
theorem hc1684451 : (K28Cubic.c1 : ZMod 684451) ≠ 0 := by decide
theorem hpExp684451 : ¬ 684451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 684451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp684469 : Nat.Prime 684469 := by norm_num
theorem hc1684469 : (K28Cubic.c1 : ZMod 684469) ≠ 0 := by decide
theorem hpExp684469 : ¬ 684469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 684469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp684473 : Nat.Prime 684473 := by norm_num
theorem hc1684473 : (K28Cubic.c1 : ZMod 684473) ≠ 0 := by decide
theorem hpExp684473 : ¬ 684473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 684473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp684493 : Nat.Prime 684493 := by norm_num
theorem hc1684493 : (K28Cubic.c1 : ZMod 684493) ≠ 0 := by decide
theorem hpExp684493 : ¬ 684493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 684493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp684527 : Nat.Prime 684527 := by norm_num
theorem hc1684527 : (K28Cubic.c1 : ZMod 684527) ≠ 0 := by decide
theorem hpExp684527 : ¬ 684527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 684527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp684557 : Nat.Prime 684557 := by norm_num
theorem hc1684557 : (K28Cubic.c1 : ZMod 684557) ≠ 0 := by decide
theorem hpExp684557 : ¬ 684557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 684557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp684559 : Nat.Prime 684559 := by norm_num
theorem hc1684559 : (K28Cubic.c1 : ZMod 684559) ≠ 0 := by decide
theorem hpExp684559 : ¬ 684559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 684559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp684569 : Nat.Prime 684569 := by norm_num
theorem hc1684569 : (K28Cubic.c1 : ZMod 684569) ≠ 0 := by decide
theorem hpExp684569 : ¬ 684569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 684569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp684581 : Nat.Prime 684581 := by norm_num
theorem hc1684581 : (K28Cubic.c1 : ZMod 684581) ≠ 0 := by decide
theorem hpExp684581 : ¬ 684581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 684581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp684637 : Nat.Prime 684637 := by norm_num
theorem hc1684637 : (K28Cubic.c1 : ZMod 684637) ≠ 0 := by decide
theorem hpExp684637 : ¬ 684637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 684637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp684643 : Nat.Prime 684643 := by norm_num
theorem hc1684643 : (K28Cubic.c1 : ZMod 684643) ≠ 0 := by decide
theorem hpExp684643 : ¬ 684643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 684643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp684647 : Nat.Prime 684647 := by norm_num
theorem hc1684647 : (K28Cubic.c1 : ZMod 684647) ≠ 0 := by decide
theorem hpExp684647 : ¬ 684647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 684647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp684683 : Nat.Prime 684683 := by norm_num
theorem hc1684683 : (K28Cubic.c1 : ZMod 684683) ≠ 0 := by decide
theorem hpExp684683 : ¬ 684683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 684683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp684713 : Nat.Prime 684713 := by norm_num
theorem hc1684713 : (K28Cubic.c1 : ZMod 684713) ≠ 0 := by decide
theorem hpExp684713 : ¬ 684713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 684713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp684727 : Nat.Prime 684727 := by norm_num
theorem hc1684727 : (K28Cubic.c1 : ZMod 684727) ≠ 0 := by decide
theorem hpExp684727 : ¬ 684727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 684727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp684751 : Nat.Prime 684751 := by norm_num
theorem hc1684751 : (K28Cubic.c1 : ZMod 684751) ≠ 0 := by decide
theorem hpExp684751 : ¬ 684751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 684751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp684767 : Nat.Prime 684767 := by norm_num
theorem hc1684767 : (K28Cubic.c1 : ZMod 684767) ≠ 0 := by decide
theorem hpExp684767 : ¬ 684767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 684767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp684773 : Nat.Prime 684773 := by norm_num
theorem hc1684773 : (K28Cubic.c1 : ZMod 684773) ≠ 0 := by decide
theorem hpExp684773 : ¬ 684773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 684773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp684799 : Nat.Prime 684799 := by norm_num
theorem hc1684799 : (K28Cubic.c1 : ZMod 684799) ≠ 0 := by decide
theorem hpExp684799 : ¬ 684799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 684799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp684809 : Nat.Prime 684809 := by norm_num
theorem hc1684809 : (K28Cubic.c1 : ZMod 684809) ≠ 0 := by decide
theorem hpExp684809 : ¬ 684809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 684809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp684829 : Nat.Prime 684829 := by norm_num
theorem hc1684829 : (K28Cubic.c1 : ZMod 684829) ≠ 0 := by decide
theorem hpExp684829 : ¬ 684829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 684829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp684857 : Nat.Prime 684857 := by norm_num
theorem hc1684857 : (K28Cubic.c1 : ZMod 684857) ≠ 0 := by decide
theorem hpExp684857 : ¬ 684857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 684857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp684869 : Nat.Prime 684869 := by norm_num
theorem hc1684869 : (K28Cubic.c1 : ZMod 684869) ≠ 0 := by decide
theorem hpExp684869 : ¬ 684869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 684869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp684889 : Nat.Prime 684889 := by norm_num
theorem hc1684889 : (K28Cubic.c1 : ZMod 684889) ≠ 0 := by decide
theorem hpExp684889 : ¬ 684889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 684889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp684923 : Nat.Prime 684923 := by norm_num
theorem hc1684923 : (K28Cubic.c1 : ZMod 684923) ≠ 0 := by decide
theorem hpExp684923 : ¬ 684923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 684923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp684949 : Nat.Prime 684949 := by norm_num
theorem hc1684949 : (K28Cubic.c1 : ZMod 684949) ≠ 0 := by decide
theorem hpExp684949 : ¬ 684949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 684949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp684961 : Nat.Prime 684961 := by norm_num
theorem hc1684961 : (K28Cubic.c1 : ZMod 684961) ≠ 0 := by decide
theorem hpExp684961 : ¬ 684961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 684961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp684973 : Nat.Prime 684973 := by norm_num
theorem hc1684973 : (K28Cubic.c1 : ZMod 684973) ≠ 0 := by decide
theorem hpExp684973 : ¬ 684973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 684973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp685001 : Nat.Prime 685001 := by norm_num
theorem hc1685001 : (K28Cubic.c1 : ZMod 685001) ≠ 0 := by decide
theorem hpExp685001 : ¬ 685001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 685001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp685019 : Nat.Prime 685019 := by norm_num
theorem hc1685019 : (K28Cubic.c1 : ZMod 685019) ≠ 0 := by decide
theorem hpExp685019 : ¬ 685019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 685019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp685051 : Nat.Prime 685051 := by norm_num
theorem hc1685051 : (K28Cubic.c1 : ZMod 685051) ≠ 0 := by decide
theorem hpExp685051 : ¬ 685051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 685051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp685057 : Nat.Prime 685057 := by norm_num
theorem hc1685057 : (K28Cubic.c1 : ZMod 685057) ≠ 0 := by decide
theorem hpExp685057 : ¬ 685057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 685057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp685073 : Nat.Prime 685073 := by norm_num
theorem hc1685073 : (K28Cubic.c1 : ZMod 685073) ≠ 0 := by decide
theorem hpExp685073 : ¬ 685073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 685073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp685093 : Nat.Prime 685093 := by norm_num
theorem hc1685093 : (K28Cubic.c1 : ZMod 685093) ≠ 0 := by decide
theorem hpExp685093 : ¬ 685093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 685093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp685103 : Nat.Prime 685103 := by norm_num
theorem hc1685103 : (K28Cubic.c1 : ZMod 685103) ≠ 0 := by decide
theorem hpExp685103 : ¬ 685103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 685103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp685109 : Nat.Prime 685109 := by norm_num
theorem hc1685109 : (K28Cubic.c1 : ZMod 685109) ≠ 0 := by decide
theorem hpExp685109 : ¬ 685109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 685109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp685177 : Nat.Prime 685177 := by norm_num
theorem hc1685177 : (K28Cubic.c1 : ZMod 685177) ≠ 0 := by decide
theorem hpExp685177 : ¬ 685177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 685177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp685199 : Nat.Prime 685199 := by norm_num
theorem hc1685199 : (K28Cubic.c1 : ZMod 685199) ≠ 0 := by decide
theorem hpExp685199 : ¬ 685199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 685199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp685231 : Nat.Prime 685231 := by norm_num
theorem hc1685231 : (K28Cubic.c1 : ZMod 685231) ≠ 0 := by decide
theorem hpExp685231 : ¬ 685231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 685231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp685247 : Nat.Prime 685247 := by norm_num
theorem hc1685247 : (K28Cubic.c1 : ZMod 685247) ≠ 0 := by decide
theorem hpExp685247 : ¬ 685247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 685247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp685297 : Nat.Prime 685297 := by norm_num
theorem hc1685297 : (K28Cubic.c1 : ZMod 685297) ≠ 0 := by decide
theorem hpExp685297 : ¬ 685297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 685297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp685337 : Nat.Prime 685337 := by norm_num
theorem hc1685337 : (K28Cubic.c1 : ZMod 685337) ≠ 0 := by decide
theorem hpExp685337 : ¬ 685337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 685337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp685361 : Nat.Prime 685361 := by norm_num
theorem hc1685361 : (K28Cubic.c1 : ZMod 685361) ≠ 0 := by decide
theorem hpExp685361 : ¬ 685361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 685361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp685367 : Nat.Prime 685367 := by norm_num
theorem hc1685367 : (K28Cubic.c1 : ZMod 685367) ≠ 0 := by decide
theorem hpExp685367 : ¬ 685367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 685367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp685369 : Nat.Prime 685369 := by norm_num
theorem hc1685369 : (K28Cubic.c1 : ZMod 685369) ≠ 0 := by decide
theorem hpExp685369 : ¬ 685369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 685369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp685393 : Nat.Prime 685393 := by norm_num
theorem hc1685393 : (K28Cubic.c1 : ZMod 685393) ≠ 0 := by decide
theorem hpExp685393 : ¬ 685393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 685393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp685417 : Nat.Prime 685417 := by norm_num
theorem hc1685417 : (K28Cubic.c1 : ZMod 685417) ≠ 0 := by decide
theorem hpExp685417 : ¬ 685417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 685417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp685427 : Nat.Prime 685427 := by norm_num
theorem hc1685427 : (K28Cubic.c1 : ZMod 685427) ≠ 0 := by decide
theorem hpExp685427 : ¬ 685427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 685427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp685459 : Nat.Prime 685459 := by norm_num
theorem hc1685459 : (K28Cubic.c1 : ZMod 685459) ≠ 0 := by decide
theorem hpExp685459 : ¬ 685459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 685459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp685471 : Nat.Prime 685471 := by norm_num
theorem hc1685471 : (K28Cubic.c1 : ZMod 685471) ≠ 0 := by decide
theorem hpExp685471 : ¬ 685471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 685471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp685493 : Nat.Prime 685493 := by norm_num
theorem hc1685493 : (K28Cubic.c1 : ZMod 685493) ≠ 0 := by decide
theorem hpExp685493 : ¬ 685493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 685493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp685519 : Nat.Prime 685519 := by norm_num
theorem hc1685519 : (K28Cubic.c1 : ZMod 685519) ≠ 0 := by decide
theorem hpExp685519 : ¬ 685519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 685519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp685537 : Nat.Prime 685537 := by norm_num
theorem hc1685537 : (K28Cubic.c1 : ZMod 685537) ≠ 0 := by decide
theorem hpExp685537 : ¬ 685537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 685537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp685541 : Nat.Prime 685541 := by norm_num
theorem hc1685541 : (K28Cubic.c1 : ZMod 685541) ≠ 0 := by decide
theorem hpExp685541 : ¬ 685541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 685541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp685547 : Nat.Prime 685547 := by norm_num
theorem hc1685547 : (K28Cubic.c1 : ZMod 685547) ≠ 0 := by decide
theorem hpExp685547 : ¬ 685547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 685547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp685613 : Nat.Prime 685613 := by norm_num
theorem hc1685613 : (K28Cubic.c1 : ZMod 685613) ≠ 0 := by decide
theorem hpExp685613 : ¬ 685613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 685613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp685621 : Nat.Prime 685621 := by norm_num
theorem hc1685621 : (K28Cubic.c1 : ZMod 685621) ≠ 0 := by decide
theorem hpExp685621 : ¬ 685621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 685621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp685669 : Nat.Prime 685669 := by norm_num
theorem hc1685669 : (K28Cubic.c1 : ZMod 685669) ≠ 0 := by decide
theorem hpExp685669 : ¬ 685669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 685669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp685717 : Nat.Prime 685717 := by norm_num
theorem hc1685717 : (K28Cubic.c1 : ZMod 685717) ≠ 0 := by decide
theorem hpExp685717 : ¬ 685717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 685717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp685723 : Nat.Prime 685723 := by norm_num
theorem hc1685723 : (K28Cubic.c1 : ZMod 685723) ≠ 0 := by decide
theorem hpExp685723 : ¬ 685723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 685723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp685733 : Nat.Prime 685733 := by norm_num
theorem hc1685733 : (K28Cubic.c1 : ZMod 685733) ≠ 0 := by decide
theorem hpExp685733 : ¬ 685733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 685733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp685739 : Nat.Prime 685739 := by norm_num
theorem hc1685739 : (K28Cubic.c1 : ZMod 685739) ≠ 0 := by decide
theorem hpExp685739 : ¬ 685739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 685739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp685753 : Nat.Prime 685753 := by norm_num
theorem hc1685753 : (K28Cubic.c1 : ZMod 685753) ≠ 0 := by decide
theorem hpExp685753 : ¬ 685753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 685753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp685759 : Nat.Prime 685759 := by norm_num
theorem hc1685759 : (K28Cubic.c1 : ZMod 685759) ≠ 0 := by decide
theorem hpExp685759 : ¬ 685759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 685759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp685781 : Nat.Prime 685781 := by norm_num
theorem hc1685781 : (K28Cubic.c1 : ZMod 685781) ≠ 0 := by decide
theorem hpExp685781 : ¬ 685781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 685781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp685793 : Nat.Prime 685793 := by norm_num
theorem hc1685793 : (K28Cubic.c1 : ZMod 685793) ≠ 0 := by decide
theorem hpExp685793 : ¬ 685793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 685793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp685819 : Nat.Prime 685819 := by norm_num
theorem hc1685819 : (K28Cubic.c1 : ZMod 685819) ≠ 0 := by decide
theorem hpExp685819 : ¬ 685819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 685819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp685849 : Nat.Prime 685849 := by norm_num
theorem hc1685849 : (K28Cubic.c1 : ZMod 685849) ≠ 0 := by decide
theorem hpExp685849 : ¬ 685849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 685849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp685963 : Nat.Prime 685963 := by norm_num
theorem hc1685963 : (K28Cubic.c1 : ZMod 685963) ≠ 0 := by decide
theorem hpExp685963 : ¬ 685963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 685963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp685969 : Nat.Prime 685969 := by norm_num
theorem hc1685969 : (K28Cubic.c1 : ZMod 685969) ≠ 0 := by decide
theorem hpExp685969 : ¬ 685969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 685969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp685991 : Nat.Prime 685991 := by norm_num
theorem hc1685991 : (K28Cubic.c1 : ZMod 685991) ≠ 0 := by decide
theorem hpExp685991 : ¬ 685991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 685991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp686003 : Nat.Prime 686003 := by norm_num
theorem hc1686003 : (K28Cubic.c1 : ZMod 686003) ≠ 0 := by decide
theorem hpExp686003 : ¬ 686003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 686003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp686011 : Nat.Prime 686011 := by norm_num
theorem hc1686011 : (K28Cubic.c1 : ZMod 686011) ≠ 0 := by decide
theorem hpExp686011 : ¬ 686011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 686011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp686029 : Nat.Prime 686029 := by norm_num
theorem hc1686029 : (K28Cubic.c1 : ZMod 686029) ≠ 0 := by decide
theorem hpExp686029 : ¬ 686029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 686029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp686039 : Nat.Prime 686039 := by norm_num
theorem hc1686039 : (K28Cubic.c1 : ZMod 686039) ≠ 0 := by decide
theorem hpExp686039 : ¬ 686039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 686039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp686051 : Nat.Prime 686051 := by norm_num
theorem hc1686051 : (K28Cubic.c1 : ZMod 686051) ≠ 0 := by decide
theorem hpExp686051 : ¬ 686051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 686051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp686057 : Nat.Prime 686057 := by norm_num
theorem hc1686057 : (K28Cubic.c1 : ZMod 686057) ≠ 0 := by decide
theorem hpExp686057 : ¬ 686057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 686057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp686087 : Nat.Prime 686087 := by norm_num
theorem hc1686087 : (K28Cubic.c1 : ZMod 686087) ≠ 0 := by decide
theorem hpExp686087 : ¬ 686087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 686087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp686099 : Nat.Prime 686099 := by norm_num
theorem hc1686099 : (K28Cubic.c1 : ZMod 686099) ≠ 0 := by decide
theorem hpExp686099 : ¬ 686099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 686099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp686131 : Nat.Prime 686131 := by norm_num
theorem hc1686131 : (K28Cubic.c1 : ZMod 686131) ≠ 0 := by decide
theorem hpExp686131 : ¬ 686131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 686131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp686141 : Nat.Prime 686141 := by norm_num
theorem hc1686141 : (K28Cubic.c1 : ZMod 686141) ≠ 0 := by decide
theorem hpExp686141 : ¬ 686141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 686141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp686143 : Nat.Prime 686143 := by norm_num
theorem hc1686143 : (K28Cubic.c1 : ZMod 686143) ≠ 0 := by decide
theorem hpExp686143 : ¬ 686143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 686143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp686149 : Nat.Prime 686149 := by norm_num
theorem hc1686149 : (K28Cubic.c1 : ZMod 686149) ≠ 0 := by decide
theorem hpExp686149 : ¬ 686149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 686149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp686173 : Nat.Prime 686173 := by norm_num
theorem hc1686173 : (K28Cubic.c1 : ZMod 686173) ≠ 0 := by decide
theorem hpExp686173 : ¬ 686173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 686173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block55040

/-- Raw-root certificates 55040 through 55295; original columns are stored explicitly. -/
def cert55040 : Fin 256 → RootCert := ![
  { original := ⟨55057, by norm_num⟩, p := 682489, hp := Block55040.hp682489, r := 14342, t := 613838, hrt := by decide, hc1 := Block55040.hc1682489, hpExp := Block55040.hpExp682489, ht := by decide },
  { original := ⟨55058, by norm_num⟩, p := 682489, hp := Block55040.hp682489, r := 208588, t := 287232, hrt := by decide, hc1 := Block55040.hc1682489, hpExp := Block55040.hpExp682489, ht := by decide },
  { original := ⟨55059, by norm_num⟩, p := 682489, hp := Block55040.hp682489, r := 289711, t := 463908, hrt := by decide, hc1 := Block55040.hc1682489, hpExp := Block55040.hpExp682489, ht := by decide },
  { original := ⟨55060, by norm_num⟩, p := 682511, hp := Block55040.hp682511, r := 421613, t := 94196, hrt := by decide, hc1 := Block55040.hc1682511, hpExp := Block55040.hpExp682511, ht := by decide },
  { original := ⟨55061, by norm_num⟩, p := 682531, hp := Block55040.hp682531, r := 328728, t := 270622, hrt := by decide, hc1 := Block55040.hc1682531, hpExp := Block55040.hpExp682531, ht := by decide },
  { original := ⟨55062, by norm_num⟩, p := 682531, hp := Block55040.hp682531, r := 349682, t := 236941, hrt := by decide, hc1 := Block55040.hc1682531, hpExp := Block55040.hpExp682531, ht := by decide },
  { original := ⟨55063, by norm_num⟩, p := 682531, hp := Block55040.hp682531, r := 381165, t := 174968, hrt := by decide, hc1 := Block55040.hc1682531, hpExp := Block55040.hpExp682531, ht := by decide },
  { original := ⟨55064, by norm_num⟩, p := 682547, hp := Block55040.hp682547, r := 437821, t := 202493, hrt := by decide, hc1 := Block55040.hc1682547, hpExp := Block55040.hpExp682547, ht := by decide },
  { original := ⟨55065, by norm_num⟩, p := 682547, hp := Block55040.hp682547, r := 544755, t := 134161, hrt := by decide, hc1 := Block55040.hc1682547, hpExp := Block55040.hpExp682547, ht := by decide },
  { original := ⟨55066, by norm_num⟩, p := 682547, hp := Block55040.hp682547, r := 651116, t := 345893, hrt := by decide, hc1 := Block55040.hc1682547, hpExp := Block55040.hpExp682547, ht := by decide },
  { original := ⟨55067, by norm_num⟩, p := 682607, hp := Block55040.hp682607, r := 69845, t := 511154, hrt := by decide, hc1 := Block55040.hc1682607, hpExp := Block55040.hpExp682607, ht := by decide },
  { original := ⟨55068, by norm_num⟩, p := 682607, hp := Block55040.hp682607, r := 323435, t := 535457, hrt := by decide, hc1 := Block55040.hc1682607, hpExp := Block55040.hpExp682607, ht := by decide },
  { original := ⟨55069, by norm_num⟩, p := 682607, hp := Block55040.hp682607, r := 462222, t := 318603, hrt := by decide, hc1 := Block55040.hc1682607, hpExp := Block55040.hpExp682607, ht := by decide },
  { original := ⟨55070, by norm_num⟩, p := 682637, hp := Block55040.hp682637, r := 270228, t := 91273, hrt := by decide, hc1 := Block55040.hc1682637, hpExp := Block55040.hpExp682637, ht := by decide },
  { original := ⟨55071, by norm_num⟩, p := 682657, hp := Block55040.hp682657, r := 319482, t := 319814, hrt := by decide, hc1 := Block55040.hc1682657, hpExp := Block55040.hpExp682657, ht := by decide },
  { original := ⟨55072, by norm_num⟩, p := 682673, hp := Block55040.hp682673, r := 410224, t := 534052, hrt := by decide, hc1 := Block55040.hc1682673, hpExp := Block55040.hpExp682673, ht := by decide },
  { original := ⟨55073, by norm_num⟩, p := 682679, hp := Block55040.hp682679, r := 444449, t := 231097, hrt := by decide, hc1 := Block55040.hc1682679, hpExp := Block55040.hpExp682679, ht := by decide },
  { original := ⟨55074, by norm_num⟩, p := 682699, hp := Block55040.hp682699, r := 563304, t := 37625, hrt := by decide, hc1 := Block55040.hc1682699, hpExp := Block55040.hpExp682699, ht := by decide },
  { original := ⟨55075, by norm_num⟩, p := 682729, hp := Block55040.hp682729, r := 289401, t := 128824, hrt := by decide, hc1 := Block55040.hc1682729, hpExp := Block55040.hpExp682729, ht := by decide },
  { original := ⟨55076, by norm_num⟩, p := 682739, hp := Block55040.hp682739, r := 256587, t := 48780, hrt := by decide, hc1 := Block55040.hc1682739, hpExp := Block55040.hpExp682739, ht := by decide },
  { original := ⟨55077, by norm_num⟩, p := 682763, hp := Block55040.hp682763, r := 187988, t := 482614, hrt := by decide, hc1 := Block55040.hc1682763, hpExp := Block55040.hpExp682763, ht := by decide },
  { original := ⟨55078, by norm_num⟩, p := 682789, hp := Block55040.hp682789, r := 78677, t := 358865, hrt := by decide, hc1 := Block55040.hc1682789, hpExp := Block55040.hpExp682789, ht := by decide },
  { original := ⟨55079, by norm_num⟩, p := 682789, hp := Block55040.hp682789, r := 517978, t := 63555, hrt := by decide, hc1 := Block55040.hc1682789, hpExp := Block55040.hpExp682789, ht := by decide },
  { original := ⟨55080, by norm_num⟩, p := 682789, hp := Block55040.hp682789, r := 581347, t := 260369, hrt := by decide, hc1 := Block55040.hc1682789, hpExp := Block55040.hpExp682789, ht := by decide },
  { original := ⟨55081, by norm_num⟩, p := 682819, hp := Block55040.hp682819, r := 570395, t := 93121, hrt := by decide, hc1 := Block55040.hc1682819, hpExp := Block55040.hpExp682819, ht := by decide },
  { original := ⟨55082, by norm_num⟩, p := 682901, hp := Block55040.hp682901, r := 2998, t := 552942, hrt := by decide, hc1 := Block55040.hc1682901, hpExp := Block55040.hpExp682901, ht := by decide },
  { original := ⟨55083, by norm_num⟩, p := 682933, hp := Block55040.hp682933, r := 515144, t := 219708, hrt := by decide, hc1 := Block55040.hc1682933, hpExp := Block55040.hpExp682933, ht := by decide },
  { original := ⟨55084, by norm_num⟩, p := 682967, hp := Block55040.hp682967, r := 175173, t := 263823, hrt := by decide, hc1 := Block55040.hc1682967, hpExp := Block55040.hpExp682967, ht := by decide },
  { original := ⟨55085, by norm_num⟩, p := 683003, hp := Block55040.hp683003, r := 169223, t := 91082, hrt := by decide, hc1 := Block55040.hc1683003, hpExp := Block55040.hpExp683003, ht := by decide },
  { original := ⟨55086, by norm_num⟩, p := 683041, hp := Block55040.hp683041, r := 608679, t := 382854, hrt := by decide, hc1 := Block55040.hc1683041, hpExp := Block55040.hpExp683041, ht := by decide },
  { original := ⟨55087, by norm_num⟩, p := 683071, hp := Block55040.hp683071, r := 484345, t := 412641, hrt := by decide, hc1 := Block55040.hc1683071, hpExp := Block55040.hpExp683071, ht := by decide },
  { original := ⟨55088, by norm_num⟩, p := 683083, hp := Block55040.hp683083, r := 4380, t := 521835, hrt := by decide, hc1 := Block55040.hc1683083, hpExp := Block55040.hpExp683083, ht := by decide },
  { original := ⟨55089, by norm_num⟩, p := 683129, hp := Block55040.hp683129, r := 516328, t := 531832, hrt := by decide, hc1 := Block55040.hc1683129, hpExp := Block55040.hpExp683129, ht := by decide },
  { original := ⟨55090, by norm_num⟩, p := 683143, hp := Block55040.hp683143, r := 83779, t := 460921, hrt := by decide, hc1 := Block55040.hc1683143, hpExp := Block55040.hpExp683143, ht := by decide },
  { original := ⟨55091, by norm_num⟩, p := 683149, hp := Block55040.hp683149, r := 139074, t := 665701, hrt := by decide, hc1 := Block55040.hc1683149, hpExp := Block55040.hpExp683149, ht := by decide },
  { original := ⟨55092, by norm_num⟩, p := 683149, hp := Block55040.hp683149, r := 236989, t := 333170, hrt := by decide, hc1 := Block55040.hc1683149, hpExp := Block55040.hpExp683149, ht := by decide },
  { original := ⟨55093, by norm_num⟩, p := 683149, hp := Block55040.hp683149, r := 398269, t := 367427, hrt := by decide, hc1 := Block55040.hc1683149, hpExp := Block55040.hpExp683149, ht := by decide },
  { original := ⟨55094, by norm_num⟩, p := 683159, hp := Block55040.hp683159, r := 44625, t := 557571, hrt := by decide, hc1 := Block55040.hc1683159, hpExp := Block55040.hpExp683159, ht := by decide },
  { original := ⟨55095, by norm_num⟩, p := 683231, hp := Block55040.hp683231, r := 249847, t := 246439, hrt := by decide, hc1 := Block55040.hc1683231, hpExp := Block55040.hpExp683231, ht := by decide },
  { original := ⟨55096, by norm_num⟩, p := 683257, hp := Block55040.hp683257, r := 145855, t := 325112, hrt := by decide, hc1 := Block55040.hc1683257, hpExp := Block55040.hpExp683257, ht := by decide },
  { original := ⟨55097, by norm_num⟩, p := 683299, hp := Block55040.hp683299, r := 375949, t := 432007, hrt := by decide, hc1 := Block55040.hc1683299, hpExp := Block55040.hpExp683299, ht := by decide },
  { original := ⟨55098, by norm_num⟩, p := 683323, hp := Block55040.hp683323, r := 446324, t := 187663, hrt := by decide, hc1 := Block55040.hc1683323, hpExp := Block55040.hpExp683323, ht := by decide },
  { original := ⟨55099, by norm_num⟩, p := 683341, hp := Block55040.hp683341, r := 220077, t := 621011, hrt := by decide, hc1 := Block55040.hc1683341, hpExp := Block55040.hpExp683341, ht := by decide },
  { original := ⟨55100, by norm_num⟩, p := 683341, hp := Block55040.hp683341, r := 573396, t := 218383, hrt := by decide, hc1 := Block55040.hc1683341, hpExp := Block55040.hpExp683341, ht := by decide },
  { original := ⟨55101, by norm_num⟩, p := 683341, hp := Block55040.hp683341, r := 679744, t := 527288, hrt := by decide, hc1 := Block55040.hc1683341, hpExp := Block55040.hpExp683341, ht := by decide },
  { original := ⟨55102, by norm_num⟩, p := 683351, hp := Block55040.hp683351, r := 132940, t := 470068, hrt := by decide, hc1 := Block55040.hc1683351, hpExp := Block55040.hpExp683351, ht := by decide },
  { original := ⟨55103, by norm_num⟩, p := 683377, hp := Block55040.hp683377, r := 207563, t := 585135, hrt := by decide, hc1 := Block55040.hc1683377, hpExp := Block55040.hpExp683377, ht := by decide },
  { original := ⟨55104, by norm_num⟩, p := 683401, hp := Block55040.hp683401, r := 299281, t := 256771, hrt := by decide, hc1 := Block55040.hc1683401, hpExp := Block55040.hpExp683401, ht := by decide },
  { original := ⟨55105, by norm_num⟩, p := 683407, hp := Block55040.hp683407, r := 21522, t := 207014, hrt := by decide, hc1 := Block55040.hc1683407, hpExp := Block55040.hpExp683407, ht := by decide },
  { original := ⟨55106, by norm_num⟩, p := 683407, hp := Block55040.hp683407, r := 333416, t := 378171, hrt := by decide, hc1 := Block55040.hc1683407, hpExp := Block55040.hpExp683407, ht := by decide },
  { original := ⟨55107, by norm_num⟩, p := 683407, hp := Block55040.hp683407, r := 626331, t := 98222, hrt := by decide, hc1 := Block55040.hc1683407, hpExp := Block55040.hpExp683407, ht := by decide },
  { original := ⟨55108, by norm_num⟩, p := 683437, hp := Block55040.hp683437, r := 326779, t := 328063, hrt := by decide, hc1 := Block55040.hc1683437, hpExp := Block55040.hpExp683437, ht := by decide },
  { original := ⟨55109, by norm_num⟩, p := 683453, hp := Block55040.hp683453, r := 184215, t := 579415, hrt := by decide, hc1 := Block55040.hc1683453, hpExp := Block55040.hpExp683453, ht := by decide },
  { original := ⟨55110, by norm_num⟩, p := 683471, hp := Block55040.hp683471, r := 147623, t := 649820, hrt := by decide, hc1 := Block55040.hc1683471, hpExp := Block55040.hpExp683471, ht := by decide },
  { original := ⟨55111, by norm_num⟩, p := 683471, hp := Block55040.hp683471, r := 306246, t := 141308, hrt := by decide, hc1 := Block55040.hc1683471, hpExp := Block55040.hpExp683471, ht := by decide },
  { original := ⟨55112, by norm_num⟩, p := 683471, hp := Block55040.hp683471, r := 341385, t := 575814, hrt := by decide, hc1 := Block55040.hc1683471, hpExp := Block55040.hpExp683471, ht := by decide },
  { original := ⟨55113, by norm_num⟩, p := 683477, hp := Block55040.hp683477, r := 175257, t := 20659, hrt := by decide, hc1 := Block55040.hc1683477, hpExp := Block55040.hpExp683477, ht := by decide },
  { original := ⟨55114, by norm_num⟩, p := 683477, hp := Block55040.hp683477, r := 209419, t := 195325, hrt := by decide, hc1 := Block55040.hc1683477, hpExp := Block55040.hpExp683477, ht := by decide },
  { original := ⟨55115, by norm_num⟩, p := 683477, hp := Block55040.hp683477, r := 511294, t := 467493, hrt := by decide, hc1 := Block55040.hc1683477, hpExp := Block55040.hpExp683477, ht := by decide },
  { original := ⟨55116, by norm_num⟩, p := 683483, hp := Block55040.hp683483, r := 262385, t := 658488, hrt := by decide, hc1 := Block55040.hc1683483, hpExp := Block55040.hpExp683483, ht := by decide },
  { original := ⟨55117, by norm_num⟩, p := 683483, hp := Block55040.hp683483, r := 298932, t := 66126, hrt := by decide, hc1 := Block55040.hc1683483, hpExp := Block55040.hpExp683483, ht := by decide },
  { original := ⟨55118, by norm_num⟩, p := 683483, hp := Block55040.hp683483, r := 621286, t := 642352, hrt := by decide, hc1 := Block55040.hc1683483, hpExp := Block55040.hpExp683483, ht := by decide },
  { original := ⟨55119, by norm_num⟩, p := 683489, hp := Block55040.hp683489, r := 638327, t := 340003, hrt := by decide, hc1 := Block55040.hc1683489, hpExp := Block55040.hpExp683489, ht := by decide },
  { original := ⟨55120, by norm_num⟩, p := 683503, hp := Block55040.hp683503, r := 307437, t := 336059, hrt := by decide, hc1 := Block55040.hc1683503, hpExp := Block55040.hpExp683503, ht := by decide },
  { original := ⟨55121, by norm_num⟩, p := 683513, hp := Block55040.hp683513, r := 52611, t := 587124, hrt := by decide, hc1 := Block55040.hc1683513, hpExp := Block55040.hpExp683513, ht := by decide },
  { original := ⟨55122, by norm_num⟩, p := 683567, hp := Block55040.hp683567, r := 105366, t := 319059, hrt := by decide, hc1 := Block55040.hc1683567, hpExp := Block55040.hpExp683567, ht := by decide },
  { original := ⟨55123, by norm_num⟩, p := 683591, hp := Block55040.hp683591, r := 334179, t := 530170, hrt := by decide, hc1 := Block55040.hc1683591, hpExp := Block55040.hpExp683591, ht := by decide },
  { original := ⟨55124, by norm_num⟩, p := 683653, hp := Block55040.hp683653, r := 6102, t := 672394, hrt := by decide, hc1 := Block55040.hc1683653, hpExp := Block55040.hpExp683653, ht := by decide },
  { original := ⟨55125, by norm_num⟩, p := 683681, hp := Block55040.hp683681, r := 391296, t := 104197, hrt := by decide, hc1 := Block55040.hc1683681, hpExp := Block55040.hpExp683681, ht := by decide },
  { original := ⟨55126, by norm_num⟩, p := 683687, hp := Block55040.hp683687, r := 178203, t := 542274, hrt := by decide, hc1 := Block55040.hc1683687, hpExp := Block55040.hpExp683687, ht := by decide },
  { original := ⟨55127, by norm_num⟩, p := 683699, hp := Block55040.hp683699, r := 505575, t := 415655, hrt := by decide, hc1 := Block55040.hc1683699, hpExp := Block55040.hpExp683699, ht := by decide },
  { original := ⟨55128, by norm_num⟩, p := 683701, hp := Block55040.hp683701, r := 282167, t := 128691, hrt := by decide, hc1 := Block55040.hc1683701, hpExp := Block55040.hpExp683701, ht := by decide },
  { original := ⟨55129, by norm_num⟩, p := 683731, hp := Block55040.hp683731, r := 425196, t := 535559, hrt := by decide, hc1 := Block55040.hc1683731, hpExp := Block55040.hpExp683731, ht := by decide },
  { original := ⟨55130, by norm_num⟩, p := 683737, hp := Block55040.hp683737, r := 223597, t := 581809, hrt := by decide, hc1 := Block55040.hc1683737, hpExp := Block55040.hpExp683737, ht := by decide },
  { original := ⟨55131, by norm_num⟩, p := 683759, hp := Block55040.hp683759, r := 459007, t := 445144, hrt := by decide, hc1 := Block55040.hc1683759, hpExp := Block55040.hpExp683759, ht := by decide },
  { original := ⟨55132, by norm_num⟩, p := 683777, hp := Block55040.hp683777, r := 300352, t := 335874, hrt := by decide, hc1 := Block55040.hc1683777, hpExp := Block55040.hpExp683777, ht := by decide },
  { original := ⟨55133, by norm_num⟩, p := 683807, hp := Block55040.hp683807, r := 173041, t := 408151, hrt := by decide, hc1 := Block55040.hc1683807, hpExp := Block55040.hpExp683807, ht := by decide },
  { original := ⟨55134, by norm_num⟩, p := 683807, hp := Block55040.hp683807, r := 365496, t := 663603, hrt := by decide, hc1 := Block55040.hc1683807, hpExp := Block55040.hpExp683807, ht := by decide },
  { original := ⟨55135, by norm_num⟩, p := 683807, hp := Block55040.hp683807, r := 369830, t := 295860, hrt := by decide, hc1 := Block55040.hc1683807, hpExp := Block55040.hpExp683807, ht := by decide },
  { original := ⟨55136, by norm_num⟩, p := 683819, hp := Block55040.hp683819, r := 112156, t := 258347, hrt := by decide, hc1 := Block55040.hc1683819, hpExp := Block55040.hpExp683819, ht := by decide },
  { original := ⟨55137, by norm_num⟩, p := 683819, hp := Block55040.hp683819, r := 230487, t := 603704, hrt := by decide, hc1 := Block55040.hc1683819, hpExp := Block55040.hpExp683819, ht := by decide },
  { original := ⟨55138, by norm_num⟩, p := 683819, hp := Block55040.hp683819, r := 333513, t := 505587, hrt := by decide, hc1 := Block55040.hc1683819, hpExp := Block55040.hpExp683819, ht := by decide },
  { original := ⟨55139, by norm_num⟩, p := 683821, hp := Block55040.hp683821, r := 436145, t := 412659, hrt := by decide, hc1 := Block55040.hc1683821, hpExp := Block55040.hpExp683821, ht := by decide },
  { original := ⟨55140, by norm_num⟩, p := 683831, hp := Block55040.hp683831, r := 213999, t := 103726, hrt := by decide, hc1 := Block55040.hc1683831, hpExp := Block55040.hpExp683831, ht := by decide },
  { original := ⟨55141, by norm_num⟩, p := 683833, hp := Block55040.hp683833, r := 357863, t := 563795, hrt := by decide, hc1 := Block55040.hc1683833, hpExp := Block55040.hpExp683833, ht := by decide },
  { original := ⟨55142, by norm_num⟩, p := 683843, hp := Block55040.hp683843, r := 212586, t := 668414, hrt := by decide, hc1 := Block55040.hc1683843, hpExp := Block55040.hpExp683843, ht := by decide },
  { original := ⟨55143, by norm_num⟩, p := 683857, hp := Block55040.hp683857, r := 508284, t := 415372, hrt := by decide, hc1 := Block55040.hc1683857, hpExp := Block55040.hpExp683857, ht := by decide },
  { original := ⟨55144, by norm_num⟩, p := 683863, hp := Block55040.hp683863, r := 115614, t := 457842, hrt := by decide, hc1 := Block55040.hc1683863, hpExp := Block55040.hpExp683863, ht := by decide },
  { original := ⟨55145, by norm_num⟩, p := 683863, hp := Block55040.hp683863, r := 140601, t := 74313, hrt := by decide, hc1 := Block55040.hc1683863, hpExp := Block55040.hpExp683863, ht := by decide },
  { original := ⟨55146, by norm_num⟩, p := 683863, hp := Block55040.hp683863, r := 273307, t := 151708, hrt := by decide, hc1 := Block55040.hc1683863, hpExp := Block55040.hpExp683863, ht := by decide },
  { original := ⟨55147, by norm_num⟩, p := 683873, hp := Block55040.hp683873, r := 400827, t := 263955, hrt := by decide, hc1 := Block55040.hc1683873, hpExp := Block55040.hpExp683873, ht := by decide },
  { original := ⟨55148, by norm_num⟩, p := 683887, hp := Block55040.hp683887, r := 239445, t := 224734, hrt := by decide, hc1 := Block55040.hc1683887, hpExp := Block55040.hpExp683887, ht := by decide },
  { original := ⟨55149, by norm_num⟩, p := 683887, hp := Block55040.hp683887, r := 470156, t := 381762, hrt := by decide, hc1 := Block55040.hc1683887, hpExp := Block55040.hpExp683887, ht := by decide },
  { original := ⟨55150, by norm_num⟩, p := 683887, hp := Block55040.hp683887, r := 622129, t := 77391, hrt := by decide, hc1 := Block55040.hc1683887, hpExp := Block55040.hpExp683887, ht := by decide },
  { original := ⟨55151, by norm_num⟩, p := 683909, hp := Block55040.hp683909, r := 356040, t := 423340, hrt := by decide, hc1 := Block55040.hc1683909, hpExp := Block55040.hpExp683909, ht := by decide },
  { original := ⟨55152, by norm_num⟩, p := 683923, hp := Block55040.hp683923, r := 524711, t := 263928, hrt := by decide, hc1 := Block55040.hc1683923, hpExp := Block55040.hpExp683923, ht := by decide },
  { original := ⟨55153, by norm_num⟩, p := 683933, hp := Block55040.hp683933, r := 309128, t := 30610, hrt := by decide, hc1 := Block55040.hc1683933, hpExp := Block55040.hpExp683933, ht := by decide },
  { original := ⟨55154, by norm_num⟩, p := 683939, hp := Block55040.hp683939, r := 643169, t := 271532, hrt := by decide, hc1 := Block55040.hc1683939, hpExp := Block55040.hpExp683939, ht := by decide },
  { original := ⟨55155, by norm_num⟩, p := 683957, hp := Block55040.hp683957, r := 404302, t := 434804, hrt := by decide, hc1 := Block55040.hc1683957, hpExp := Block55040.hpExp683957, ht := by decide },
  { original := ⟨55156, by norm_num⟩, p := 683983, hp := Block55040.hp683983, r := 140415, t := 515033, hrt := by decide, hc1 := Block55040.hc1683983, hpExp := Block55040.hpExp683983, ht := by decide },
  { original := ⟨55157, by norm_num⟩, p := 684007, hp := Block55040.hp684007, r := 424372, t := 561462, hrt := by decide, hc1 := Block55040.hc1684007, hpExp := Block55040.hpExp684007, ht := by decide },
  { original := ⟨55158, by norm_num⟩, p := 684017, hp := Block55040.hp684017, r := 38854, t := 714, hrt := by decide, hc1 := Block55040.hc1684017, hpExp := Block55040.hpExp684017, ht := by decide },
  { original := ⟨55159, by norm_num⟩, p := 684037, hp := Block55040.hp684037, r := 518629, t := 514543, hrt := by decide, hc1 := Block55040.hc1684037, hpExp := Block55040.hpExp684037, ht := by decide },
  { original := ⟨55160, by norm_num⟩, p := 684053, hp := Block55040.hp684053, r := 30894, t := 578064, hrt := by decide, hc1 := Block55040.hc1684053, hpExp := Block55040.hpExp684053, ht := by decide },
  { original := ⟨55161, by norm_num⟩, p := 684053, hp := Block55040.hp684053, r := 253618, t := 656873, hrt := by decide, hc1 := Block55040.hc1684053, hpExp := Block55040.hpExp684053, ht := by decide },
  { original := ⟨55162, by norm_num⟩, p := 684053, hp := Block55040.hp684053, r := 267582, t := 133169, hrt := by decide, hc1 := Block55040.hc1684053, hpExp := Block55040.hpExp684053, ht := by decide },
  { original := ⟨55163, by norm_num⟩, p := 684091, hp := Block55040.hp684091, r := 459017, t := 410950, hrt := by decide, hc1 := Block55040.hc1684091, hpExp := Block55040.hpExp684091, ht := by decide },
  { original := ⟨55164, by norm_num⟩, p := 684109, hp := Block55040.hp684109, r := 162505, t := 665194, hrt := by decide, hc1 := Block55040.hc1684109, hpExp := Block55040.hpExp684109, ht := by decide },
  { original := ⟨55165, by norm_num⟩, p := 684113, hp := Block55040.hp684113, r := 488616, t := 335783, hrt := by decide, hc1 := Block55040.hc1684113, hpExp := Block55040.hpExp684113, ht := by decide },
  { original := ⟨55166, by norm_num⟩, p := 684119, hp := Block55040.hp684119, r := 251756, t := 312841, hrt := by decide, hc1 := Block55040.hc1684119, hpExp := Block55040.hpExp684119, ht := by decide },
  { original := ⟨55167, by norm_num⟩, p := 684121, hp := Block55040.hp684121, r := 167357, t := 169073, hrt := by decide, hc1 := Block55040.hc1684121, hpExp := Block55040.hpExp684121, ht := by decide },
  { original := ⟨55168, by norm_num⟩, p := 684127, hp := Block55040.hp684127, r := 482735, t := 374474, hrt := by decide, hc1 := Block55040.hc1684127, hpExp := Block55040.hpExp684127, ht := by decide },
  { original := ⟨55169, by norm_num⟩, p := 684157, hp := Block55040.hp684157, r := 499156, t := 173289, hrt := by decide, hc1 := Block55040.hc1684157, hpExp := Block55040.hpExp684157, ht := by decide },
  { original := ⟨55170, by norm_num⟩, p := 684163, hp := Block55040.hp684163, r := 32942, t := 597139, hrt := by decide, hc1 := Block55040.hc1684163, hpExp := Block55040.hpExp684163, ht := by decide },
  { original := ⟨55171, by norm_num⟩, p := 684191, hp := Block55040.hp684191, r := 165386, t := 245245, hrt := by decide, hc1 := Block55040.hc1684191, hpExp := Block55040.hpExp684191, ht := by decide },
  { original := ⟨55172, by norm_num⟩, p := 684191, hp := Block55040.hp684191, r := 273945, t := 488855, hrt := by decide, hc1 := Block55040.hc1684191, hpExp := Block55040.hpExp684191, ht := by decide },
  { original := ⟨55173, by norm_num⟩, p := 684191, hp := Block55040.hp684191, r := 292542, t := 634282, hrt := by decide, hc1 := Block55040.hc1684191, hpExp := Block55040.hpExp684191, ht := by decide },
  { original := ⟨55174, by norm_num⟩, p := 684217, hp := Block55040.hp684217, r := 510479, t := 577317, hrt := by decide, hc1 := Block55040.hc1684217, hpExp := Block55040.hpExp684217, ht := by decide },
  { original := ⟨55175, by norm_num⟩, p := 684217, hp := Block55040.hp684217, r := 578034, t := 636637, hrt := by decide, hc1 := Block55040.hc1684217, hpExp := Block55040.hpExp684217, ht := by decide },
  { original := ⟨55176, by norm_num⟩, p := 684217, hp := Block55040.hp684217, r := 632592, t := 154480, hrt := by decide, hc1 := Block55040.hc1684217, hpExp := Block55040.hpExp684217, ht := by decide },
  { original := ⟨55177, by norm_num⟩, p := 684289, hp := Block55040.hp684289, r := 182255, t := 429048, hrt := by decide, hc1 := Block55040.hc1684289, hpExp := Block55040.hpExp684289, ht := by decide },
  { original := ⟨55178, by norm_num⟩, p := 684311, hp := Block55040.hp684311, r := 258620, t := 88479, hrt := by decide, hc1 := Block55040.hc1684311, hpExp := Block55040.hpExp684311, ht := by decide },
  { original := ⟨55179, by norm_num⟩, p := 684311, hp := Block55040.hp684311, r := 261236, t := 18948, hrt := by decide, hc1 := Block55040.hc1684311, hpExp := Block55040.hpExp684311, ht := by decide },
  { original := ⟨55180, by norm_num⟩, p := 684311, hp := Block55040.hp684311, r := 468358, t := 576884, hrt := by decide, hc1 := Block55040.hc1684311, hpExp := Block55040.hpExp684311, ht := by decide },
  { original := ⟨55181, by norm_num⟩, p := 684337, hp := Block55040.hp684337, r := 320337, t := 540121, hrt := by decide, hc1 := Block55040.hc1684337, hpExp := Block55040.hpExp684337, ht := by decide },
  { original := ⟨55182, by norm_num⟩, p := 684347, hp := Block55040.hp684347, r := 102056, t := 33956, hrt := by decide, hc1 := Block55040.hc1684347, hpExp := Block55040.hpExp684347, ht := by decide },
  { original := ⟨55183, by norm_num⟩, p := 684379, hp := Block55040.hp684379, r := 191798, t := 251552, hrt := by decide, hc1 := Block55040.hc1684379, hpExp := Block55040.hpExp684379, ht := by decide },
  { original := ⟨55184, by norm_num⟩, p := 684407, hp := Block55040.hp684407, r := 26267, t := 14395, hrt := by decide, hc1 := Block55040.hc1684407, hpExp := Block55040.hpExp684407, ht := by decide },
  { original := ⟨55185, by norm_num⟩, p := 684427, hp := Block55040.hp684427, r := 474993, t := 281645, hrt := by decide, hc1 := Block55040.hc1684427, hpExp := Block55040.hpExp684427, ht := by decide },
  { original := ⟨55186, by norm_num⟩, p := 684433, hp := Block55040.hp684433, r := 606181, t := 419027, hrt := by decide, hc1 := Block55040.hc1684433, hpExp := Block55040.hpExp684433, ht := by decide },
  { original := ⟨55187, by norm_num⟩, p := 684443, hp := Block55040.hp684443, r := 568708, t := 536382, hrt := by decide, hc1 := Block55040.hc1684443, hpExp := Block55040.hpExp684443, ht := by decide },
  { original := ⟨55188, by norm_num⟩, p := 684451, hp := Block55040.hp684451, r := 76781, t := 222584, hrt := by decide, hc1 := Block55040.hc1684451, hpExp := Block55040.hpExp684451, ht := by decide },
  { original := ⟨55189, by norm_num⟩, p := 684451, hp := Block55040.hp684451, r := 260687, t := 297494, hrt := by decide, hc1 := Block55040.hc1684451, hpExp := Block55040.hpExp684451, ht := by decide },
  { original := ⟨55190, by norm_num⟩, p := 684451, hp := Block55040.hp684451, r := 647707, t := 164373, hrt := by decide, hc1 := Block55040.hc1684451, hpExp := Block55040.hpExp684451, ht := by decide },
  { original := ⟨55191, by norm_num⟩, p := 684469, hp := Block55040.hp684469, r := 441129, t := 176566, hrt := by decide, hc1 := Block55040.hc1684469, hpExp := Block55040.hpExp684469, ht := by decide },
  { original := ⟨55192, by norm_num⟩, p := 684473, hp := Block55040.hp684473, r := 567802, t := 359765, hrt := by decide, hc1 := Block55040.hc1684473, hpExp := Block55040.hpExp684473, ht := by decide },
  { original := ⟨55193, by norm_num⟩, p := 684493, hp := Block55040.hp684493, r := 378470, t := 655976, hrt := by decide, hc1 := Block55040.hc1684493, hpExp := Block55040.hpExp684493, ht := by decide },
  { original := ⟨55194, by norm_num⟩, p := 684493, hp := Block55040.hp684493, r := 461886, t := 28567, hrt := by decide, hc1 := Block55040.hc1684493, hpExp := Block55040.hpExp684493, ht := by decide },
  { original := ⟨55195, by norm_num⟩, p := 684493, hp := Block55040.hp684493, r := 646554, t := 684443, hrt := by decide, hc1 := Block55040.hc1684493, hpExp := Block55040.hpExp684493, ht := by decide },
  { original := ⟨55196, by norm_num⟩, p := 684527, hp := Block55040.hp684527, r := 43668, t := 560803, hrt := by decide, hc1 := Block55040.hc1684527, hpExp := Block55040.hpExp684527, ht := by decide },
  { original := ⟨55197, by norm_num⟩, p := 684527, hp := Block55040.hp684527, r := 255219, t := 517613, hrt := by decide, hc1 := Block55040.hc1684527, hpExp := Block55040.hpExp684527, ht := by decide },
  { original := ⟨55198, by norm_num⟩, p := 684527, hp := Block55040.hp684527, r := 411190, t := 290638, hrt := by decide, hc1 := Block55040.hc1684527, hpExp := Block55040.hpExp684527, ht := by decide },
  { original := ⟨55199, by norm_num⟩, p := 684557, hp := Block55040.hp684557, r := 625249, t := 302602, hrt := by decide, hc1 := Block55040.hc1684557, hpExp := Block55040.hpExp684557, ht := by decide },
  { original := ⟨55200, by norm_num⟩, p := 684559, hp := Block55040.hp684559, r := 65932, t := 309357, hrt := by decide, hc1 := Block55040.hc1684559, hpExp := Block55040.hpExp684559, ht := by decide },
  { original := ⟨55201, by norm_num⟩, p := 684559, hp := Block55040.hp684559, r := 96172, t := 308088, hrt := by decide, hc1 := Block55040.hc1684559, hpExp := Block55040.hpExp684559, ht := by decide },
  { original := ⟨55202, by norm_num⟩, p := 684559, hp := Block55040.hp684559, r := 507710, t := 67114, hrt := by decide, hc1 := Block55040.hc1684559, hpExp := Block55040.hpExp684559, ht := by decide },
  { original := ⟨55203, by norm_num⟩, p := 684569, hp := Block55040.hp684569, r := 458634, t := 299983, hrt := by decide, hc1 := Block55040.hc1684569, hpExp := Block55040.hpExp684569, ht := by decide },
  { original := ⟨55204, by norm_num⟩, p := 684581, hp := Block55040.hp684581, r := 471278, t := 188285, hrt := by decide, hc1 := Block55040.hc1684581, hpExp := Block55040.hpExp684581, ht := by decide },
  { original := ⟨55205, by norm_num⟩, p := 684637, hp := Block55040.hp684637, r := 347279, t := 47607, hrt := by decide, hc1 := Block55040.hc1684637, hpExp := Block55040.hpExp684637, ht := by decide },
  { original := ⟨55206, by norm_num⟩, p := 684643, hp := Block55040.hp684643, r := 672364, t := 482132, hrt := by decide, hc1 := Block55040.hc1684643, hpExp := Block55040.hpExp684643, ht := by decide },
  { original := ⟨55207, by norm_num⟩, p := 684647, hp := Block55040.hp684647, r := 210333, t := 161971, hrt := by decide, hc1 := Block55040.hc1684647, hpExp := Block55040.hpExp684647, ht := by decide },
  { original := ⟨55208, by norm_num⟩, p := 684683, hp := Block55040.hp684683, r := 169542, t := 473139, hrt := by decide, hc1 := Block55040.hc1684683, hpExp := Block55040.hpExp684683, ht := by decide },
  { original := ⟨55209, by norm_num⟩, p := 684713, hp := Block55040.hp684713, r := 334448, t := 162726, hrt := by decide, hc1 := Block55040.hc1684713, hpExp := Block55040.hpExp684713, ht := by decide },
  { original := ⟨55210, by norm_num⟩, p := 684727, hp := Block55040.hp684727, r := 410410, t := 287521, hrt := by decide, hc1 := Block55040.hc1684727, hpExp := Block55040.hpExp684727, ht := by decide },
  { original := ⟨55211, by norm_num⟩, p := 684751, hp := Block55040.hp684751, r := 650721, t := 200438, hrt := by decide, hc1 := Block55040.hc1684751, hpExp := Block55040.hpExp684751, ht := by decide },
  { original := ⟨55212, by norm_num⟩, p := 684767, hp := Block55040.hp684767, r := 32271, t := 538917, hrt := by decide, hc1 := Block55040.hc1684767, hpExp := Block55040.hpExp684767, ht := by decide },
  { original := ⟨55213, by norm_num⟩, p := 684767, hp := Block55040.hp684767, r := 229752, t := 148309, hrt := by decide, hc1 := Block55040.hc1684767, hpExp := Block55040.hpExp684767, ht := by decide },
  { original := ⟨55214, by norm_num⟩, p := 684767, hp := Block55040.hp684767, r := 637098, t := 682308, hrt := by decide, hc1 := Block55040.hc1684767, hpExp := Block55040.hpExp684767, ht := by decide },
  { original := ⟨55215, by norm_num⟩, p := 684773, hp := Block55040.hp684773, r := 45230, t := 417962, hrt := by decide, hc1 := Block55040.hc1684773, hpExp := Block55040.hpExp684773, ht := by decide },
  { original := ⟨55216, by norm_num⟩, p := 684799, hp := Block55040.hp684799, r := 659457, t := 289204, hrt := by decide, hc1 := Block55040.hc1684799, hpExp := Block55040.hpExp684799, ht := by decide },
  { original := ⟨55217, by norm_num⟩, p := 684809, hp := Block55040.hp684809, r := 99956, t := 243474, hrt := by decide, hc1 := Block55040.hc1684809, hpExp := Block55040.hpExp684809, ht := by decide },
  { original := ⟨55218, by norm_num⟩, p := 684809, hp := Block55040.hp684809, r := 280384, t := 29675, hrt := by decide, hc1 := Block55040.hc1684809, hpExp := Block55040.hpExp684809, ht := by decide },
  { original := ⟨55219, by norm_num⟩, p := 684809, hp := Block55040.hp684809, r := 526012, t := 411660, hrt := by decide, hc1 := Block55040.hc1684809, hpExp := Block55040.hpExp684809, ht := by decide },
  { original := ⟨55220, by norm_num⟩, p := 684829, hp := Block55040.hp684829, r := 267254, t := 615665, hrt := by decide, hc1 := Block55040.hc1684829, hpExp := Block55040.hpExp684829, ht := by decide },
  { original := ⟨55221, by norm_num⟩, p := 684857, hp := Block55040.hp684857, r := 193694, t := 141328, hrt := by decide, hc1 := Block55040.hc1684857, hpExp := Block55040.hpExp684857, ht := by decide },
  { original := ⟨55222, by norm_num⟩, p := 684869, hp := Block55040.hp684869, r := 295644, t := 252207, hrt := by decide, hc1 := Block55040.hc1684869, hpExp := Block55040.hpExp684869, ht := by decide },
  { original := ⟨55223, by norm_num⟩, p := 684889, hp := Block55040.hp684889, r := 146212, t := 596255, hrt := by decide, hc1 := Block55040.hc1684889, hpExp := Block55040.hpExp684889, ht := by decide },
  { original := ⟨55224, by norm_num⟩, p := 684923, hp := Block55040.hp684923, r := 61047, t := 365420, hrt := by decide, hc1 := Block55040.hc1684923, hpExp := Block55040.hpExp684923, ht := by decide },
  { original := ⟨55225, by norm_num⟩, p := 684923, hp := Block55040.hp684923, r := 513184, t := 291348, hrt := by decide, hc1 := Block55040.hc1684923, hpExp := Block55040.hpExp684923, ht := by decide },
  { original := ⟨55226, by norm_num⟩, p := 684923, hp := Block55040.hp684923, r := 619356, t := 28155, hrt := by decide, hc1 := Block55040.hc1684923, hpExp := Block55040.hpExp684923, ht := by decide },
  { original := ⟨55227, by norm_num⟩, p := 684949, hp := Block55040.hp684949, r := 407251, t := 312352, hrt := by decide, hc1 := Block55040.hc1684949, hpExp := Block55040.hpExp684949, ht := by decide },
  { original := ⟨55228, by norm_num⟩, p := 684949, hp := Block55040.hp684949, r := 496545, t := 336442, hrt := by decide, hc1 := Block55040.hc1684949, hpExp := Block55040.hpExp684949, ht := by decide },
  { original := ⟨55229, by norm_num⟩, p := 684949, hp := Block55040.hp684949, r := 529664, t := 36155, hrt := by decide, hc1 := Block55040.hc1684949, hpExp := Block55040.hpExp684949, ht := by decide },
  { original := ⟨55230, by norm_num⟩, p := 684961, hp := Block55040.hp684961, r := 37894, t := 545553, hrt := by decide, hc1 := Block55040.hc1684961, hpExp := Block55040.hpExp684961, ht := by decide },
  { original := ⟨55231, by norm_num⟩, p := 684973, hp := Block55040.hp684973, r := 549269, t := 438480, hrt := by decide, hc1 := Block55040.hc1684973, hpExp := Block55040.hpExp684973, ht := by decide },
  { original := ⟨55232, by norm_num⟩, p := 685001, hp := Block55040.hp685001, r := 376322, t := 98191, hrt := by decide, hc1 := Block55040.hc1685001, hpExp := Block55040.hpExp685001, ht := by decide },
  { original := ⟨55233, by norm_num⟩, p := 685001, hp := Block55040.hp685001, r := 464739, t := 72675, hrt := by decide, hc1 := Block55040.hc1685001, hpExp := Block55040.hpExp685001, ht := by decide },
  { original := ⟨55234, by norm_num⟩, p := 685001, hp := Block55040.hp685001, r := 576478, t := 514135, hrt := by decide, hc1 := Block55040.hc1685001, hpExp := Block55040.hpExp685001, ht := by decide },
  { original := ⟨55235, by norm_num⟩, p := 685019, hp := Block55040.hp685019, r := 248839, t := 266544, hrt := by decide, hc1 := Block55040.hc1685019, hpExp := Block55040.hpExp685019, ht := by decide },
  { original := ⟨55236, by norm_num⟩, p := 685051, hp := Block55040.hp685051, r := 478448, t := 173954, hrt := by decide, hc1 := Block55040.hc1685051, hpExp := Block55040.hpExp685051, ht := by decide },
  { original := ⟨55237, by norm_num⟩, p := 685057, hp := Block55040.hp685057, r := 554827, t := 290376, hrt := by decide, hc1 := Block55040.hc1685057, hpExp := Block55040.hpExp685057, ht := by decide },
  { original := ⟨55238, by norm_num⟩, p := 685073, hp := Block55040.hp685073, r := 596725, t := 171863, hrt := by decide, hc1 := Block55040.hc1685073, hpExp := Block55040.hpExp685073, ht := by decide },
  { original := ⟨55239, by norm_num⟩, p := 685093, hp := Block55040.hp685093, r := 199624, t := 148964, hrt := by decide, hc1 := Block55040.hc1685093, hpExp := Block55040.hpExp685093, ht := by decide },
  { original := ⟨55240, by norm_num⟩, p := 685103, hp := Block55040.hp685103, r := 163138, t := 214666, hrt := by decide, hc1 := Block55040.hc1685103, hpExp := Block55040.hpExp685103, ht := by decide },
  { original := ⟨55241, by norm_num⟩, p := 685103, hp := Block55040.hp685103, r := 412026, t := 64465, hrt := by decide, hc1 := Block55040.hc1685103, hpExp := Block55040.hpExp685103, ht := by decide },
  { original := ⟨55242, by norm_num⟩, p := 685103, hp := Block55040.hp685103, r := 625818, t := 405972, hrt := by decide, hc1 := Block55040.hc1685103, hpExp := Block55040.hpExp685103, ht := by decide },
  { original := ⟨55243, by norm_num⟩, p := 685109, hp := Block55040.hp685109, r := 333346, t := 203862, hrt := by decide, hc1 := Block55040.hc1685109, hpExp := Block55040.hpExp685109, ht := by decide },
  { original := ⟨55244, by norm_num⟩, p := 685177, hp := Block55040.hp685177, r := 140974, t := 115388, hrt := by decide, hc1 := Block55040.hc1685177, hpExp := Block55040.hpExp685177, ht := by decide },
  { original := ⟨55245, by norm_num⟩, p := 685177, hp := Block55040.hp685177, r := 314422, t := 268723, hrt := by decide, hc1 := Block55040.hc1685177, hpExp := Block55040.hpExp685177, ht := by decide },
  { original := ⟨55246, by norm_num⟩, p := 685177, hp := Block55040.hp685177, r := 369297, t := 301066, hrt := by decide, hc1 := Block55040.hc1685177, hpExp := Block55040.hpExp685177, ht := by decide },
  { original := ⟨55247, by norm_num⟩, p := 685199, hp := Block55040.hp685199, r := 353259, t := 616683, hrt := by decide, hc1 := Block55040.hc1685199, hpExp := Block55040.hpExp685199, ht := by decide },
  { original := ⟨55248, by norm_num⟩, p := 685199, hp := Block55040.hp685199, r := 409815, t := 407532, hrt := by decide, hc1 := Block55040.hc1685199, hpExp := Block55040.hpExp685199, ht := by decide },
  { original := ⟨55249, by norm_num⟩, p := 685199, hp := Block55040.hp685199, r := 680269, t := 346183, hrt := by decide, hc1 := Block55040.hc1685199, hpExp := Block55040.hpExp685199, ht := by decide },
  { original := ⟨55250, by norm_num⟩, p := 685231, hp := Block55040.hp685231, r := 604883, t := 496257, hrt := by decide, hc1 := Block55040.hc1685231, hpExp := Block55040.hpExp685231, ht := by decide },
  { original := ⟨55251, by norm_num⟩, p := 685247, hp := Block55040.hp685247, r := 96802, t := 361150, hrt := by decide, hc1 := Block55040.hc1685247, hpExp := Block55040.hpExp685247, ht := by decide },
  { original := ⟨55252, by norm_num⟩, p := 685297, hp := Block55040.hp685297, r := 600370, t := 321411, hrt := by decide, hc1 := Block55040.hc1685297, hpExp := Block55040.hpExp685297, ht := by decide },
  { original := ⟨55253, by norm_num⟩, p := 685337, hp := Block55040.hp685337, r := 339268, t := 158457, hrt := by decide, hc1 := Block55040.hc1685337, hpExp := Block55040.hpExp685337, ht := by decide },
  { original := ⟨55254, by norm_num⟩, p := 685361, hp := Block55040.hp685361, r := 83716, t := 525366, hrt := by decide, hc1 := Block55040.hc1685361, hpExp := Block55040.hpExp685361, ht := by decide },
  { original := ⟨55255, by norm_num⟩, p := 685367, hp := Block55040.hp685367, r := 463889, t := 337957, hrt := by decide, hc1 := Block55040.hc1685367, hpExp := Block55040.hpExp685367, ht := by decide },
  { original := ⟨55256, by norm_num⟩, p := 685369, hp := Block55040.hp685369, r := 169685, t := 164642, hrt := by decide, hc1 := Block55040.hc1685369, hpExp := Block55040.hpExp685369, ht := by decide },
  { original := ⟨55257, by norm_num⟩, p := 685369, hp := Block55040.hp685369, r := 515074, t := 419310, hrt := by decide, hc1 := Block55040.hc1685369, hpExp := Block55040.hpExp685369, ht := by decide },
  { original := ⟨55258, by norm_num⟩, p := 685369, hp := Block55040.hp685369, r := 619849, t := 101417, hrt := by decide, hc1 := Block55040.hc1685369, hpExp := Block55040.hpExp685369, ht := by decide },
  { original := ⟨55259, by norm_num⟩, p := 685393, hp := Block55040.hp685393, r := 575754, t := 270668, hrt := by decide, hc1 := Block55040.hc1685393, hpExp := Block55040.hpExp685393, ht := by decide },
  { original := ⟨55260, by norm_num⟩, p := 685417, hp := Block55040.hp685417, r := 272362, t := 640871, hrt := by decide, hc1 := Block55040.hc1685417, hpExp := Block55040.hpExp685417, ht := by decide },
  { original := ⟨55261, by norm_num⟩, p := 685427, hp := Block55040.hp685427, r := 232287, t := 354812, hrt := by decide, hc1 := Block55040.hc1685427, hpExp := Block55040.hpExp685427, ht := by decide },
  { original := ⟨55262, by norm_num⟩, p := 685459, hp := Block55040.hp685459, r := 354991, t := 137298, hrt := by decide, hc1 := Block55040.hc1685459, hpExp := Block55040.hpExp685459, ht := by decide },
  { original := ⟨55263, by norm_num⟩, p := 685459, hp := Block55040.hp685459, r := 366031, t := 587818, hrt := by decide, hc1 := Block55040.hc1685459, hpExp := Block55040.hpExp685459, ht := by decide },
  { original := ⟨55264, by norm_num⟩, p := 685459, hp := Block55040.hp685459, r := 483815, t := 645802, hrt := by decide, hc1 := Block55040.hc1685459, hpExp := Block55040.hpExp685459, ht := by decide },
  { original := ⟨55265, by norm_num⟩, p := 685471, hp := Block55040.hp685471, r := 540907, t := 363834, hrt := by decide, hc1 := Block55040.hc1685471, hpExp := Block55040.hpExp685471, ht := by decide },
  { original := ⟨55266, by norm_num⟩, p := 685493, hp := Block55040.hp685493, r := 285180, t := 41097, hrt := by decide, hc1 := Block55040.hc1685493, hpExp := Block55040.hpExp685493, ht := by decide },
  { original := ⟨55267, by norm_num⟩, p := 685493, hp := Block55040.hp685493, r := 370420, t := 38336, hrt := by decide, hc1 := Block55040.hc1685493, hpExp := Block55040.hpExp685493, ht := by decide },
  { original := ⟨55268, by norm_num⟩, p := 685493, hp := Block55040.hp685493, r := 599181, t := 606060, hrt := by decide, hc1 := Block55040.hc1685493, hpExp := Block55040.hpExp685493, ht := by decide },
  { original := ⟨55269, by norm_num⟩, p := 685519, hp := Block55040.hp685519, r := 101612, t := 306602, hrt := by decide, hc1 := Block55040.hc1685519, hpExp := Block55040.hpExp685519, ht := by decide },
  { original := ⟨55270, by norm_num⟩, p := 685537, hp := Block55040.hp685537, r := 269336, t := 3060, hrt := by decide, hc1 := Block55040.hc1685537, hpExp := Block55040.hpExp685537, ht := by decide },
  { original := ⟨55271, by norm_num⟩, p := 685541, hp := Block55040.hp685541, r := 603638, t := 595281, hrt := by decide, hc1 := Block55040.hc1685541, hpExp := Block55040.hpExp685541, ht := by decide },
  { original := ⟨55272, by norm_num⟩, p := 685547, hp := Block55040.hp685547, r := 158726, t := 598626, hrt := by decide, hc1 := Block55040.hc1685547, hpExp := Block55040.hpExp685547, ht := by decide },
  { original := ⟨55273, by norm_num⟩, p := 685613, hp := Block55040.hp685613, r := 213692, t := 279593, hrt := by decide, hc1 := Block55040.hc1685613, hpExp := Block55040.hpExp685613, ht := by decide },
  { original := ⟨55274, by norm_num⟩, p := 685621, hp := Block55040.hp685621, r := 101470, t := 304142, hrt := by decide, hc1 := Block55040.hc1685621, hpExp := Block55040.hpExp685621, ht := by decide },
  { original := ⟨55275, by norm_num⟩, p := 685669, hp := Block55040.hp685669, r := 567406, t := 345859, hrt := by decide, hc1 := Block55040.hc1685669, hpExp := Block55040.hpExp685669, ht := by decide },
  { original := ⟨55276, by norm_num⟩, p := 685717, hp := Block55040.hp685717, r := 359858, t := 239970, hrt := by decide, hc1 := Block55040.hc1685717, hpExp := Block55040.hpExp685717, ht := by decide },
  { original := ⟨55277, by norm_num⟩, p := 685723, hp := Block55040.hp685723, r := 385723, t := 354722, hrt := by decide, hc1 := Block55040.hc1685723, hpExp := Block55040.hpExp685723, ht := by decide },
  { original := ⟨55278, by norm_num⟩, p := 685733, hp := Block55040.hp685733, r := 191735, t := 490437, hrt := by decide, hc1 := Block55040.hc1685733, hpExp := Block55040.hpExp685733, ht := by decide },
  { original := ⟨55279, by norm_num⟩, p := 685739, hp := Block55040.hp685739, r := 498456, t := 263240, hrt := by decide, hc1 := Block55040.hc1685739, hpExp := Block55040.hpExp685739, ht := by decide },
  { original := ⟨55280, by norm_num⟩, p := 685753, hp := Block55040.hp685753, r := 338421, t := 50275, hrt := by decide, hc1 := Block55040.hc1685753, hpExp := Block55040.hpExp685753, ht := by decide },
  { original := ⟨55281, by norm_num⟩, p := 685759, hp := Block55040.hp685759, r := 426337, t := 453736, hrt := by decide, hc1 := Block55040.hc1685759, hpExp := Block55040.hpExp685759, ht := by decide },
  { original := ⟨55282, by norm_num⟩, p := 685781, hp := Block55040.hp685781, r := 323961, t := 664331, hrt := by decide, hc1 := Block55040.hc1685781, hpExp := Block55040.hpExp685781, ht := by decide },
  { original := ⟨55283, by norm_num⟩, p := 685793, hp := Block55040.hp685793, r := 353822, t := 286652, hrt := by decide, hc1 := Block55040.hc1685793, hpExp := Block55040.hpExp685793, ht := by decide },
  { original := ⟨55284, by norm_num⟩, p := 685819, hp := Block55040.hp685819, r := 254975, t := 256506, hrt := by decide, hc1 := Block55040.hc1685819, hpExp := Block55040.hpExp685819, ht := by decide },
  { original := ⟨55285, by norm_num⟩, p := 685819, hp := Block55040.hp685819, r := 310564, t := 334440, hrt := by decide, hc1 := Block55040.hc1685819, hpExp := Block55040.hpExp685819, ht := by decide },
  { original := ⟨55286, by norm_num⟩, p := 685819, hp := Block55040.hp685819, r := 562516, t := 94873, hrt := by decide, hc1 := Block55040.hc1685819, hpExp := Block55040.hpExp685819, ht := by decide },
  { original := ⟨55287, by norm_num⟩, p := 685849, hp := Block55040.hp685849, r := 283757, t := 597837, hrt := by decide, hc1 := Block55040.hc1685849, hpExp := Block55040.hpExp685849, ht := by decide },
  { original := ⟨55288, by norm_num⟩, p := 685849, hp := Block55040.hp685849, r := 389239, t := 10204, hrt := by decide, hc1 := Block55040.hc1685849, hpExp := Block55040.hpExp685849, ht := by decide },
  { original := ⟨55289, by norm_num⟩, p := 685849, hp := Block55040.hp685849, r := 472291, t := 77808, hrt := by decide, hc1 := Block55040.hc1685849, hpExp := Block55040.hpExp685849, ht := by decide },
  { original := ⟨55290, by norm_num⟩, p := 685963, hp := Block55040.hp685963, r := 476832, t := 474371, hrt := by decide, hc1 := Block55040.hc1685963, hpExp := Block55040.hpExp685963, ht := by decide },
  { original := ⟨55291, by norm_num⟩, p := 685969, hp := Block55040.hp685969, r := 157742, t := 150857, hrt := by decide, hc1 := Block55040.hc1685969, hpExp := Block55040.hpExp685969, ht := by decide },
  { original := ⟨55292, by norm_num⟩, p := 685991, hp := Block55040.hp685991, r := 173086, t := 295948, hrt := by decide, hc1 := Block55040.hc1685991, hpExp := Block55040.hpExp685991, ht := by decide },
  { original := ⟨55293, by norm_num⟩, p := 685991, hp := Block55040.hp685991, r := 637865, t := 42857, hrt := by decide, hc1 := Block55040.hc1685991, hpExp := Block55040.hpExp685991, ht := by decide },
  { original := ⟨55294, by norm_num⟩, p := 685991, hp := Block55040.hp685991, r := 648626, t := 347186, hrt := by decide, hc1 := Block55040.hc1685991, hpExp := Block55040.hpExp685991, ht := by decide },
  { original := ⟨55295, by norm_num⟩, p := 686003, hp := Block55040.hp686003, r := 147594, t := 289313, hrt := by decide, hc1 := Block55040.hc1686003, hpExp := Block55040.hpExp686003, ht := by decide },
  { original := ⟨55296, by norm_num⟩, p := 686003, hp := Block55040.hp686003, r := 157453, t := 587737, hrt := by decide, hc1 := Block55040.hc1686003, hpExp := Block55040.hpExp686003, ht := by decide },
  { original := ⟨55297, by norm_num⟩, p := 686003, hp := Block55040.hp686003, r := 602086, t := 494956, hrt := by decide, hc1 := Block55040.hc1686003, hpExp := Block55040.hpExp686003, ht := by decide },
  { original := ⟨55298, by norm_num⟩, p := 686011, hp := Block55040.hp686011, r := 59387, t := 103247, hrt := by decide, hc1 := Block55040.hc1686011, hpExp := Block55040.hpExp686011, ht := by decide },
  { original := ⟨55299, by norm_num⟩, p := 686029, hp := Block55040.hp686029, r := 428234, t := 605615, hrt := by decide, hc1 := Block55040.hc1686029, hpExp := Block55040.hpExp686029, ht := by decide },
  { original := ⟨55300, by norm_num⟩, p := 686039, hp := Block55040.hp686039, r := 49186, t := 182961, hrt := by decide, hc1 := Block55040.hc1686039, hpExp := Block55040.hpExp686039, ht := by decide },
  { original := ⟨55301, by norm_num⟩, p := 686051, hp := Block55040.hp686051, r := 119297, t := 574857, hrt := by decide, hc1 := Block55040.hc1686051, hpExp := Block55040.hpExp686051, ht := by decide },
  { original := ⟨55302, by norm_num⟩, p := 686057, hp := Block55040.hp686057, r := 588735, t := 503713, hrt := by decide, hc1 := Block55040.hc1686057, hpExp := Block55040.hpExp686057, ht := by decide },
  { original := ⟨55303, by norm_num⟩, p := 686087, hp := Block55040.hp686087, r := 75882, t := 486245, hrt := by decide, hc1 := Block55040.hc1686087, hpExp := Block55040.hpExp686087, ht := by decide },
  { original := ⟨55304, by norm_num⟩, p := 686099, hp := Block55040.hp686099, r := 107561, t := 48884, hrt := by decide, hc1 := Block55040.hc1686099, hpExp := Block55040.hpExp686099, ht := by decide },
  { original := ⟨55305, by norm_num⟩, p := 686099, hp := Block55040.hp686099, r := 264292, t := 64081, hrt := by decide, hc1 := Block55040.hc1686099, hpExp := Block55040.hpExp686099, ht := by decide },
  { original := ⟨55306, by norm_num⟩, p := 686099, hp := Block55040.hp686099, r := 373186, t := 573134, hrt := by decide, hc1 := Block55040.hc1686099, hpExp := Block55040.hpExp686099, ht := by decide },
  { original := ⟨55307, by norm_num⟩, p := 686131, hp := Block55040.hp686131, r := 428095, t := 396107, hrt := by decide, hc1 := Block55040.hc1686131, hpExp := Block55040.hpExp686131, ht := by decide },
  { original := ⟨55308, by norm_num⟩, p := 686141, hp := Block55040.hp686141, r := 171723, t := 212833, hrt := by decide, hc1 := Block55040.hc1686141, hpExp := Block55040.hpExp686141, ht := by decide },
  { original := ⟨55309, by norm_num⟩, p := 686143, hp := Block55040.hp686143, r := 55869, t := 506886, hrt := by decide, hc1 := Block55040.hc1686143, hpExp := Block55040.hpExp686143, ht := by decide },
  { original := ⟨55310, by norm_num⟩, p := 686149, hp := Block55040.hp686149, r := 27848, t := 21274, hrt := by decide, hc1 := Block55040.hc1686149, hpExp := Block55040.hpExp686149, ht := by decide },
  { original := ⟨55311, by norm_num⟩, p := 686173, hp := Block55040.hp686173, r := 99117, t := 137363, hrt := by decide, hc1 := Block55040.hc1686173, hpExp := Block55040.hpExp686173, ht := by decide },
  { original := ⟨55312, by norm_num⟩, p := 686173, hp := Block55040.hp686173, r := 226588, t := 457114, hrt := by decide, hc1 := Block55040.hc1686173, hpExp := Block55040.hpExp686173, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime55040 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert55040 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert55040_original : CertSeq 55040 cert55040 := by intro i; fin_cases i <;> rfl

theorem cert55040_rawRoot (i : Fin 256) : rawEval (cert55040 i).p (cert55040 i).r = 0 := by
  exact cert_rawRoot (cert55040 i)

@[simp] theorem prime55040_absNorm (i : Fin 256) :
    (prime55040 i).asIdeal.absNorm = (cert55040 i).p := by
  simp [prime55040]

@[simp] theorem prime55040_inertiaDeg (i : Fin 256) :
    (prime55040 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime55040]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert55040_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert55040_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime55040_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime55040_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
