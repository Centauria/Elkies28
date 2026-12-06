import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block38656
theorem hp464003 : Nat.Prime 464003 := by norm_num
theorem hc1464003 : (K28Cubic.c1 : ZMod 464003) ≠ 0 := by decide
theorem hpExp464003 : ¬ 464003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 464003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp464011 : Nat.Prime 464011 := by norm_num
theorem hc1464011 : (K28Cubic.c1 : ZMod 464011) ≠ 0 := by decide
theorem hpExp464011 : ¬ 464011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 464011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp464021 : Nat.Prime 464021 := by norm_num
theorem hc1464021 : (K28Cubic.c1 : ZMod 464021) ≠ 0 := by decide
theorem hpExp464021 : ¬ 464021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 464021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp464033 : Nat.Prime 464033 := by norm_num
theorem hc1464033 : (K28Cubic.c1 : ZMod 464033) ≠ 0 := by decide
theorem hpExp464033 : ¬ 464033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 464033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp464047 : Nat.Prime 464047 := by norm_num
theorem hc1464047 : (K28Cubic.c1 : ZMod 464047) ≠ 0 := by decide
theorem hpExp464047 : ¬ 464047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 464047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp464069 : Nat.Prime 464069 := by norm_num
theorem hc1464069 : (K28Cubic.c1 : ZMod 464069) ≠ 0 := by decide
theorem hpExp464069 : ¬ 464069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 464069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp464081 : Nat.Prime 464081 := by norm_num
theorem hc1464081 : (K28Cubic.c1 : ZMod 464081) ≠ 0 := by decide
theorem hpExp464081 : ¬ 464081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 464081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp464089 : Nat.Prime 464089 := by norm_num
theorem hc1464089 : (K28Cubic.c1 : ZMod 464089) ≠ 0 := by decide
theorem hpExp464089 : ¬ 464089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 464089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp464129 : Nat.Prime 464129 := by norm_num
theorem hc1464129 : (K28Cubic.c1 : ZMod 464129) ≠ 0 := by decide
theorem hpExp464129 : ¬ 464129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 464129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp464131 : Nat.Prime 464131 := by norm_num
theorem hc1464131 : (K28Cubic.c1 : ZMod 464131) ≠ 0 := by decide
theorem hpExp464131 : ¬ 464131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 464131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp464137 : Nat.Prime 464137 := by norm_num
theorem hc1464137 : (K28Cubic.c1 : ZMod 464137) ≠ 0 := by decide
theorem hpExp464137 : ¬ 464137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 464137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp464141 : Nat.Prime 464141 := by norm_num
theorem hc1464141 : (K28Cubic.c1 : ZMod 464141) ≠ 0 := by decide
theorem hpExp464141 : ¬ 464141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 464141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp464143 : Nat.Prime 464143 := by norm_num
theorem hc1464143 : (K28Cubic.c1 : ZMod 464143) ≠ 0 := by decide
theorem hpExp464143 : ¬ 464143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 464143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp464173 : Nat.Prime 464173 := by norm_num
theorem hc1464173 : (K28Cubic.c1 : ZMod 464173) ≠ 0 := by decide
theorem hpExp464173 : ¬ 464173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 464173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp464197 : Nat.Prime 464197 := by norm_num
theorem hc1464197 : (K28Cubic.c1 : ZMod 464197) ≠ 0 := by decide
theorem hpExp464197 : ¬ 464197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 464197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp464201 : Nat.Prime 464201 := by norm_num
theorem hc1464201 : (K28Cubic.c1 : ZMod 464201) ≠ 0 := by decide
theorem hpExp464201 : ¬ 464201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 464201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp464237 : Nat.Prime 464237 := by norm_num
theorem hc1464237 : (K28Cubic.c1 : ZMod 464237) ≠ 0 := by decide
theorem hpExp464237 : ¬ 464237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 464237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp464251 : Nat.Prime 464251 := by norm_num
theorem hc1464251 : (K28Cubic.c1 : ZMod 464251) ≠ 0 := by decide
theorem hpExp464251 : ¬ 464251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 464251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp464257 : Nat.Prime 464257 := by norm_num
theorem hc1464257 : (K28Cubic.c1 : ZMod 464257) ≠ 0 := by decide
theorem hpExp464257 : ¬ 464257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 464257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp464263 : Nat.Prime 464263 := by norm_num
theorem hc1464263 : (K28Cubic.c1 : ZMod 464263) ≠ 0 := by decide
theorem hpExp464263 : ¬ 464263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 464263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp464279 : Nat.Prime 464279 := by norm_num
theorem hc1464279 : (K28Cubic.c1 : ZMod 464279) ≠ 0 := by decide
theorem hpExp464279 : ¬ 464279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 464279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp464281 : Nat.Prime 464281 := by norm_num
theorem hc1464281 : (K28Cubic.c1 : ZMod 464281) ≠ 0 := by decide
theorem hpExp464281 : ¬ 464281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 464281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp464291 : Nat.Prime 464291 := by norm_num
theorem hc1464291 : (K28Cubic.c1 : ZMod 464291) ≠ 0 := by decide
theorem hpExp464291 : ¬ 464291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 464291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp464309 : Nat.Prime 464309 := by norm_num
theorem hc1464309 : (K28Cubic.c1 : ZMod 464309) ≠ 0 := by decide
theorem hpExp464309 : ¬ 464309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 464309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp464311 : Nat.Prime 464311 := by norm_num
theorem hc1464311 : (K28Cubic.c1 : ZMod 464311) ≠ 0 := by decide
theorem hpExp464311 : ¬ 464311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 464311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp464327 : Nat.Prime 464327 := by norm_num
theorem hc1464327 : (K28Cubic.c1 : ZMod 464327) ≠ 0 := by decide
theorem hpExp464327 : ¬ 464327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 464327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp464371 : Nat.Prime 464371 := by norm_num
theorem hc1464371 : (K28Cubic.c1 : ZMod 464371) ≠ 0 := by decide
theorem hpExp464371 : ¬ 464371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 464371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp464383 : Nat.Prime 464383 := by norm_num
theorem hc1464383 : (K28Cubic.c1 : ZMod 464383) ≠ 0 := by decide
theorem hpExp464383 : ¬ 464383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 464383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp464413 : Nat.Prime 464413 := by norm_num
theorem hc1464413 : (K28Cubic.c1 : ZMod 464413) ≠ 0 := by decide
theorem hpExp464413 : ¬ 464413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 464413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp464447 : Nat.Prime 464447 := by norm_num
theorem hc1464447 : (K28Cubic.c1 : ZMod 464447) ≠ 0 := by decide
theorem hpExp464447 : ¬ 464447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 464447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp464459 : Nat.Prime 464459 := by norm_num
theorem hc1464459 : (K28Cubic.c1 : ZMod 464459) ≠ 0 := by decide
theorem hpExp464459 : ¬ 464459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 464459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp464467 : Nat.Prime 464467 := by norm_num
theorem hc1464467 : (K28Cubic.c1 : ZMod 464467) ≠ 0 := by decide
theorem hpExp464467 : ¬ 464467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 464467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp464479 : Nat.Prime 464479 := by norm_num
theorem hc1464479 : (K28Cubic.c1 : ZMod 464479) ≠ 0 := by decide
theorem hpExp464479 : ¬ 464479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 464479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp464483 : Nat.Prime 464483 := by norm_num
theorem hc1464483 : (K28Cubic.c1 : ZMod 464483) ≠ 0 := by decide
theorem hpExp464483 : ¬ 464483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 464483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp464521 : Nat.Prime 464521 := by norm_num
theorem hc1464521 : (K28Cubic.c1 : ZMod 464521) ≠ 0 := by decide
theorem hpExp464521 : ¬ 464521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 464521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp464537 : Nat.Prime 464537 := by norm_num
theorem hc1464537 : (K28Cubic.c1 : ZMod 464537) ≠ 0 := by decide
theorem hpExp464537 : ¬ 464537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 464537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp464539 : Nat.Prime 464539 := by norm_num
theorem hc1464539 : (K28Cubic.c1 : ZMod 464539) ≠ 0 := by decide
theorem hpExp464539 : ¬ 464539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 464539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp464549 : Nat.Prime 464549 := by norm_num
theorem hc1464549 : (K28Cubic.c1 : ZMod 464549) ≠ 0 := by decide
theorem hpExp464549 : ¬ 464549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 464549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp464591 : Nat.Prime 464591 := by norm_num
theorem hc1464591 : (K28Cubic.c1 : ZMod 464591) ≠ 0 := by decide
theorem hpExp464591 : ¬ 464591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 464591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp464621 : Nat.Prime 464621 := by norm_num
theorem hc1464621 : (K28Cubic.c1 : ZMod 464621) ≠ 0 := by decide
theorem hpExp464621 : ¬ 464621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 464621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp464647 : Nat.Prime 464647 := by norm_num
theorem hc1464647 : (K28Cubic.c1 : ZMod 464647) ≠ 0 := by decide
theorem hpExp464647 : ¬ 464647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 464647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp464663 : Nat.Prime 464663 := by norm_num
theorem hc1464663 : (K28Cubic.c1 : ZMod 464663) ≠ 0 := by decide
theorem hpExp464663 : ¬ 464663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 464663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp464687 : Nat.Prime 464687 := by norm_num
theorem hc1464687 : (K28Cubic.c1 : ZMod 464687) ≠ 0 := by decide
theorem hpExp464687 : ¬ 464687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 464687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp464699 : Nat.Prime 464699 := by norm_num
theorem hc1464699 : (K28Cubic.c1 : ZMod 464699) ≠ 0 := by decide
theorem hpExp464699 : ¬ 464699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 464699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp464747 : Nat.Prime 464747 := by norm_num
theorem hc1464747 : (K28Cubic.c1 : ZMod 464747) ≠ 0 := by decide
theorem hpExp464747 : ¬ 464747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 464747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp464749 : Nat.Prime 464749 := by norm_num
theorem hc1464749 : (K28Cubic.c1 : ZMod 464749) ≠ 0 := by decide
theorem hpExp464749 : ¬ 464749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 464749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp464753 : Nat.Prime 464753 := by norm_num
theorem hc1464753 : (K28Cubic.c1 : ZMod 464753) ≠ 0 := by decide
theorem hpExp464753 : ¬ 464753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 464753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp464771 : Nat.Prime 464771 := by norm_num
theorem hc1464771 : (K28Cubic.c1 : ZMod 464771) ≠ 0 := by decide
theorem hpExp464771 : ¬ 464771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 464771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp464801 : Nat.Prime 464801 := by norm_num
theorem hc1464801 : (K28Cubic.c1 : ZMod 464801) ≠ 0 := by decide
theorem hpExp464801 : ¬ 464801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 464801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp464819 : Nat.Prime 464819 := by norm_num
theorem hc1464819 : (K28Cubic.c1 : ZMod 464819) ≠ 0 := by decide
theorem hpExp464819 : ¬ 464819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 464819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp464843 : Nat.Prime 464843 := by norm_num
theorem hc1464843 : (K28Cubic.c1 : ZMod 464843) ≠ 0 := by decide
theorem hpExp464843 : ¬ 464843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 464843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp464857 : Nat.Prime 464857 := by norm_num
theorem hc1464857 : (K28Cubic.c1 : ZMod 464857) ≠ 0 := by decide
theorem hpExp464857 : ¬ 464857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 464857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp464897 : Nat.Prime 464897 := by norm_num
theorem hc1464897 : (K28Cubic.c1 : ZMod 464897) ≠ 0 := by decide
theorem hpExp464897 : ¬ 464897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 464897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp464909 : Nat.Prime 464909 := by norm_num
theorem hc1464909 : (K28Cubic.c1 : ZMod 464909) ≠ 0 := by decide
theorem hpExp464909 : ¬ 464909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 464909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp464927 : Nat.Prime 464927 := by norm_num
theorem hc1464927 : (K28Cubic.c1 : ZMod 464927) ≠ 0 := by decide
theorem hpExp464927 : ¬ 464927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 464927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp464939 : Nat.Prime 464939 := by norm_num
theorem hc1464939 : (K28Cubic.c1 : ZMod 464939) ≠ 0 := by decide
theorem hpExp464939 : ¬ 464939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 464939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp464951 : Nat.Prime 464951 := by norm_num
theorem hc1464951 : (K28Cubic.c1 : ZMod 464951) ≠ 0 := by decide
theorem hpExp464951 : ¬ 464951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 464951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp464983 : Nat.Prime 464983 := by norm_num
theorem hc1464983 : (K28Cubic.c1 : ZMod 464983) ≠ 0 := by decide
theorem hpExp464983 : ¬ 464983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 464983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp464993 : Nat.Prime 464993 := by norm_num
theorem hc1464993 : (K28Cubic.c1 : ZMod 464993) ≠ 0 := by decide
theorem hpExp464993 : ¬ 464993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 464993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp465007 : Nat.Prime 465007 := by norm_num
theorem hc1465007 : (K28Cubic.c1 : ZMod 465007) ≠ 0 := by decide
theorem hpExp465007 : ¬ 465007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 465007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp465011 : Nat.Prime 465011 := by norm_num
theorem hc1465011 : (K28Cubic.c1 : ZMod 465011) ≠ 0 := by decide
theorem hpExp465011 : ¬ 465011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 465011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp465019 : Nat.Prime 465019 := by norm_num
theorem hc1465019 : (K28Cubic.c1 : ZMod 465019) ≠ 0 := by decide
theorem hpExp465019 : ¬ 465019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 465019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp465041 : Nat.Prime 465041 := by norm_num
theorem hc1465041 : (K28Cubic.c1 : ZMod 465041) ≠ 0 := by decide
theorem hpExp465041 : ¬ 465041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 465041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp465071 : Nat.Prime 465071 := by norm_num
theorem hc1465071 : (K28Cubic.c1 : ZMod 465071) ≠ 0 := by decide
theorem hpExp465071 : ¬ 465071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 465071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp465079 : Nat.Prime 465079 := by norm_num
theorem hc1465079 : (K28Cubic.c1 : ZMod 465079) ≠ 0 := by decide
theorem hpExp465079 : ¬ 465079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 465079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp465089 : Nat.Prime 465089 := by norm_num
theorem hc1465089 : (K28Cubic.c1 : ZMod 465089) ≠ 0 := by decide
theorem hpExp465089 : ¬ 465089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 465089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp465151 : Nat.Prime 465151 := by norm_num
theorem hc1465151 : (K28Cubic.c1 : ZMod 465151) ≠ 0 := by decide
theorem hpExp465151 : ¬ 465151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 465151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp465163 : Nat.Prime 465163 := by norm_num
theorem hc1465163 : (K28Cubic.c1 : ZMod 465163) ≠ 0 := by decide
theorem hpExp465163 : ¬ 465163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 465163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp465167 : Nat.Prime 465167 := by norm_num
theorem hc1465167 : (K28Cubic.c1 : ZMod 465167) ≠ 0 := by decide
theorem hpExp465167 : ¬ 465167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 465167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp465169 : Nat.Prime 465169 := by norm_num
theorem hc1465169 : (K28Cubic.c1 : ZMod 465169) ≠ 0 := by decide
theorem hpExp465169 : ¬ 465169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 465169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp465173 : Nat.Prime 465173 := by norm_num
theorem hc1465173 : (K28Cubic.c1 : ZMod 465173) ≠ 0 := by decide
theorem hpExp465173 : ¬ 465173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 465173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp465187 : Nat.Prime 465187 := by norm_num
theorem hc1465187 : (K28Cubic.c1 : ZMod 465187) ≠ 0 := by decide
theorem hpExp465187 : ¬ 465187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 465187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp465209 : Nat.Prime 465209 := by norm_num
theorem hc1465209 : (K28Cubic.c1 : ZMod 465209) ≠ 0 := by decide
theorem hpExp465209 : ¬ 465209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 465209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp465211 : Nat.Prime 465211 := by norm_num
theorem hc1465211 : (K28Cubic.c1 : ZMod 465211) ≠ 0 := by decide
theorem hpExp465211 : ¬ 465211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 465211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp465259 : Nat.Prime 465259 := by norm_num
theorem hc1465259 : (K28Cubic.c1 : ZMod 465259) ≠ 0 := by decide
theorem hpExp465259 : ¬ 465259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 465259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp465271 : Nat.Prime 465271 := by norm_num
theorem hc1465271 : (K28Cubic.c1 : ZMod 465271) ≠ 0 := by decide
theorem hpExp465271 : ¬ 465271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 465271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp465277 : Nat.Prime 465277 := by norm_num
theorem hc1465277 : (K28Cubic.c1 : ZMod 465277) ≠ 0 := by decide
theorem hpExp465277 : ¬ 465277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 465277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp465281 : Nat.Prime 465281 := by norm_num
theorem hc1465281 : (K28Cubic.c1 : ZMod 465281) ≠ 0 := by decide
theorem hpExp465281 : ¬ 465281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 465281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp465299 : Nat.Prime 465299 := by norm_num
theorem hc1465299 : (K28Cubic.c1 : ZMod 465299) ≠ 0 := by decide
theorem hpExp465299 : ¬ 465299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 465299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp465317 : Nat.Prime 465317 := by norm_num
theorem hc1465317 : (K28Cubic.c1 : ZMod 465317) ≠ 0 := by decide
theorem hpExp465317 : ¬ 465317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 465317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp465331 : Nat.Prime 465331 := by norm_num
theorem hc1465331 : (K28Cubic.c1 : ZMod 465331) ≠ 0 := by decide
theorem hpExp465331 : ¬ 465331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 465331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp465337 : Nat.Prime 465337 := by norm_num
theorem hc1465337 : (K28Cubic.c1 : ZMod 465337) ≠ 0 := by decide
theorem hpExp465337 : ¬ 465337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 465337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp465373 : Nat.Prime 465373 := by norm_num
theorem hc1465373 : (K28Cubic.c1 : ZMod 465373) ≠ 0 := by decide
theorem hpExp465373 : ¬ 465373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 465373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp465379 : Nat.Prime 465379 := by norm_num
theorem hc1465379 : (K28Cubic.c1 : ZMod 465379) ≠ 0 := by decide
theorem hpExp465379 : ¬ 465379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 465379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp465383 : Nat.Prime 465383 := by norm_num
theorem hc1465383 : (K28Cubic.c1 : ZMod 465383) ≠ 0 := by decide
theorem hpExp465383 : ¬ 465383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 465383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp465433 : Nat.Prime 465433 := by norm_num
theorem hc1465433 : (K28Cubic.c1 : ZMod 465433) ≠ 0 := by decide
theorem hpExp465433 : ¬ 465433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 465433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp465523 : Nat.Prime 465523 := by norm_num
theorem hc1465523 : (K28Cubic.c1 : ZMod 465523) ≠ 0 := by decide
theorem hpExp465523 : ¬ 465523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 465523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp465529 : Nat.Prime 465529 := by norm_num
theorem hc1465529 : (K28Cubic.c1 : ZMod 465529) ≠ 0 := by decide
theorem hpExp465529 : ¬ 465529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 465529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp465541 : Nat.Prime 465541 := by norm_num
theorem hc1465541 : (K28Cubic.c1 : ZMod 465541) ≠ 0 := by decide
theorem hpExp465541 : ¬ 465541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 465541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp465581 : Nat.Prime 465581 := by norm_num
theorem hc1465581 : (K28Cubic.c1 : ZMod 465581) ≠ 0 := by decide
theorem hpExp465581 : ¬ 465581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 465581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp465587 : Nat.Prime 465587 := by norm_num
theorem hc1465587 : (K28Cubic.c1 : ZMod 465587) ≠ 0 := by decide
theorem hpExp465587 : ¬ 465587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 465587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp465631 : Nat.Prime 465631 := by norm_num
theorem hc1465631 : (K28Cubic.c1 : ZMod 465631) ≠ 0 := by decide
theorem hpExp465631 : ¬ 465631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 465631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp465643 : Nat.Prime 465643 := by norm_num
theorem hc1465643 : (K28Cubic.c1 : ZMod 465643) ≠ 0 := by decide
theorem hpExp465643 : ¬ 465643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 465643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp465649 : Nat.Prime 465649 := by norm_num
theorem hc1465649 : (K28Cubic.c1 : ZMod 465649) ≠ 0 := by decide
theorem hpExp465649 : ¬ 465649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 465649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp465679 : Nat.Prime 465679 := by norm_num
theorem hc1465679 : (K28Cubic.c1 : ZMod 465679) ≠ 0 := by decide
theorem hpExp465679 : ¬ 465679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 465679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp465701 : Nat.Prime 465701 := by norm_num
theorem hc1465701 : (K28Cubic.c1 : ZMod 465701) ≠ 0 := by decide
theorem hpExp465701 : ¬ 465701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 465701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp465739 : Nat.Prime 465739 := by norm_num
theorem hc1465739 : (K28Cubic.c1 : ZMod 465739) ≠ 0 := by decide
theorem hpExp465739 : ¬ 465739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 465739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp465761 : Nat.Prime 465761 := by norm_num
theorem hc1465761 : (K28Cubic.c1 : ZMod 465761) ≠ 0 := by decide
theorem hpExp465761 : ¬ 465761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 465761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp465781 : Nat.Prime 465781 := by norm_num
theorem hc1465781 : (K28Cubic.c1 : ZMod 465781) ≠ 0 := by decide
theorem hpExp465781 : ¬ 465781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 465781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp465797 : Nat.Prime 465797 := by norm_num
theorem hc1465797 : (K28Cubic.c1 : ZMod 465797) ≠ 0 := by decide
theorem hpExp465797 : ¬ 465797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 465797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp465887 : Nat.Prime 465887 := by norm_num
theorem hc1465887 : (K28Cubic.c1 : ZMod 465887) ≠ 0 := by decide
theorem hpExp465887 : ¬ 465887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 465887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp465893 : Nat.Prime 465893 := by norm_num
theorem hc1465893 : (K28Cubic.c1 : ZMod 465893) ≠ 0 := by decide
theorem hpExp465893 : ¬ 465893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 465893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp465901 : Nat.Prime 465901 := by norm_num
theorem hc1465901 : (K28Cubic.c1 : ZMod 465901) ≠ 0 := by decide
theorem hpExp465901 : ¬ 465901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 465901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp465917 : Nat.Prime 465917 := by norm_num
theorem hc1465917 : (K28Cubic.c1 : ZMod 465917) ≠ 0 := by decide
theorem hpExp465917 : ¬ 465917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 465917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp465929 : Nat.Prime 465929 := by norm_num
theorem hc1465929 : (K28Cubic.c1 : ZMod 465929) ≠ 0 := by decide
theorem hpExp465929 : ¬ 465929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 465929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp465977 : Nat.Prime 465977 := by norm_num
theorem hc1465977 : (K28Cubic.c1 : ZMod 465977) ≠ 0 := by decide
theorem hpExp465977 : ¬ 465977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 465977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp465989 : Nat.Prime 465989 := by norm_num
theorem hc1465989 : (K28Cubic.c1 : ZMod 465989) ≠ 0 := by decide
theorem hpExp465989 : ¬ 465989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 465989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp466009 : Nat.Prime 466009 := by norm_num
theorem hc1466009 : (K28Cubic.c1 : ZMod 466009) ≠ 0 := by decide
theorem hpExp466009 : ¬ 466009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 466009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp466019 : Nat.Prime 466019 := by norm_num
theorem hc1466019 : (K28Cubic.c1 : ZMod 466019) ≠ 0 := by decide
theorem hpExp466019 : ¬ 466019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 466019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp466043 : Nat.Prime 466043 := by norm_num
theorem hc1466043 : (K28Cubic.c1 : ZMod 466043) ≠ 0 := by decide
theorem hpExp466043 : ¬ 466043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 466043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp466061 : Nat.Prime 466061 := by norm_num
theorem hc1466061 : (K28Cubic.c1 : ZMod 466061) ≠ 0 := by decide
theorem hpExp466061 : ¬ 466061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 466061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp466073 : Nat.Prime 466073 := by norm_num
theorem hc1466073 : (K28Cubic.c1 : ZMod 466073) ≠ 0 := by decide
theorem hpExp466073 : ¬ 466073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 466073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp466079 : Nat.Prime 466079 := by norm_num
theorem hc1466079 : (K28Cubic.c1 : ZMod 466079) ≠ 0 := by decide
theorem hpExp466079 : ¬ 466079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 466079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp466087 : Nat.Prime 466087 := by norm_num
theorem hc1466087 : (K28Cubic.c1 : ZMod 466087) ≠ 0 := by decide
theorem hpExp466087 : ¬ 466087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 466087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp466121 : Nat.Prime 466121 := by norm_num
theorem hc1466121 : (K28Cubic.c1 : ZMod 466121) ≠ 0 := by decide
theorem hpExp466121 : ¬ 466121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 466121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp466139 : Nat.Prime 466139 := by norm_num
theorem hc1466139 : (K28Cubic.c1 : ZMod 466139) ≠ 0 := by decide
theorem hpExp466139 : ¬ 466139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 466139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp466153 : Nat.Prime 466153 := by norm_num
theorem hc1466153 : (K28Cubic.c1 : ZMod 466153) ≠ 0 := by decide
theorem hpExp466153 : ¬ 466153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 466153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp466171 : Nat.Prime 466171 := by norm_num
theorem hc1466171 : (K28Cubic.c1 : ZMod 466171) ≠ 0 := by decide
theorem hpExp466171 : ¬ 466171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 466171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp466181 : Nat.Prime 466181 := by norm_num
theorem hc1466181 : (K28Cubic.c1 : ZMod 466181) ≠ 0 := by decide
theorem hpExp466181 : ¬ 466181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 466181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp466243 : Nat.Prime 466243 := by norm_num
theorem hc1466243 : (K28Cubic.c1 : ZMod 466243) ≠ 0 := by decide
theorem hpExp466243 : ¬ 466243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 466243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp466267 : Nat.Prime 466267 := by norm_num
theorem hc1466267 : (K28Cubic.c1 : ZMod 466267) ≠ 0 := by decide
theorem hpExp466267 : ¬ 466267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 466267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp466273 : Nat.Prime 466273 := by norm_num
theorem hc1466273 : (K28Cubic.c1 : ZMod 466273) ≠ 0 := by decide
theorem hpExp466273 : ¬ 466273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 466273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp466283 : Nat.Prime 466283 := by norm_num
theorem hc1466283 : (K28Cubic.c1 : ZMod 466283) ≠ 0 := by decide
theorem hpExp466283 : ¬ 466283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 466283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp466303 : Nat.Prime 466303 := by norm_num
theorem hc1466303 : (K28Cubic.c1 : ZMod 466303) ≠ 0 := by decide
theorem hpExp466303 : ¬ 466303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 466303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp466321 : Nat.Prime 466321 := by norm_num
theorem hc1466321 : (K28Cubic.c1 : ZMod 466321) ≠ 0 := by decide
theorem hpExp466321 : ¬ 466321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 466321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp466331 : Nat.Prime 466331 := by norm_num
theorem hc1466331 : (K28Cubic.c1 : ZMod 466331) ≠ 0 := by decide
theorem hpExp466331 : ¬ 466331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 466331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp466339 : Nat.Prime 466339 := by norm_num
theorem hc1466339 : (K28Cubic.c1 : ZMod 466339) ≠ 0 := by decide
theorem hpExp466339 : ¬ 466339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 466339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp466357 : Nat.Prime 466357 := by norm_num
theorem hc1466357 : (K28Cubic.c1 : ZMod 466357) ≠ 0 := by decide
theorem hpExp466357 : ¬ 466357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 466357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp466373 : Nat.Prime 466373 := by norm_num
theorem hc1466373 : (K28Cubic.c1 : ZMod 466373) ≠ 0 := by decide
theorem hpExp466373 : ¬ 466373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 466373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp466409 : Nat.Prime 466409 := by norm_num
theorem hc1466409 : (K28Cubic.c1 : ZMod 466409) ≠ 0 := by decide
theorem hpExp466409 : ¬ 466409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 466409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp466423 : Nat.Prime 466423 := by norm_num
theorem hc1466423 : (K28Cubic.c1 : ZMod 466423) ≠ 0 := by decide
theorem hpExp466423 : ¬ 466423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 466423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp466441 : Nat.Prime 466441 := by norm_num
theorem hc1466441 : (K28Cubic.c1 : ZMod 466441) ≠ 0 := by decide
theorem hpExp466441 : ¬ 466441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 466441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp466483 : Nat.Prime 466483 := by norm_num
theorem hc1466483 : (K28Cubic.c1 : ZMod 466483) ≠ 0 := by decide
theorem hpExp466483 : ¬ 466483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 466483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp466517 : Nat.Prime 466517 := by norm_num
theorem hc1466517 : (K28Cubic.c1 : ZMod 466517) ≠ 0 := by decide
theorem hpExp466517 : ¬ 466517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 466517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp466537 : Nat.Prime 466537 := by norm_num
theorem hc1466537 : (K28Cubic.c1 : ZMod 466537) ≠ 0 := by decide
theorem hpExp466537 : ¬ 466537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 466537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp466547 : Nat.Prime 466547 := by norm_num
theorem hc1466547 : (K28Cubic.c1 : ZMod 466547) ≠ 0 := by decide
theorem hpExp466547 : ¬ 466547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 466547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp466553 : Nat.Prime 466553 := by norm_num
theorem hc1466553 : (K28Cubic.c1 : ZMod 466553) ≠ 0 := by decide
theorem hpExp466553 : ¬ 466553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 466553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp466561 : Nat.Prime 466561 := by norm_num
theorem hc1466561 : (K28Cubic.c1 : ZMod 466561) ≠ 0 := by decide
theorem hpExp466561 : ¬ 466561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 466561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp466567 : Nat.Prime 466567 := by norm_num
theorem hc1466567 : (K28Cubic.c1 : ZMod 466567) ≠ 0 := by decide
theorem hpExp466567 : ¬ 466567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 466567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp466649 : Nat.Prime 466649 := by norm_num
theorem hc1466649 : (K28Cubic.c1 : ZMod 466649) ≠ 0 := by decide
theorem hpExp466649 : ¬ 466649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 466649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp466651 : Nat.Prime 466651 := by norm_num
theorem hc1466651 : (K28Cubic.c1 : ZMod 466651) ≠ 0 := by decide
theorem hpExp466651 : ¬ 466651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 466651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp466673 : Nat.Prime 466673 := by norm_num
theorem hc1466673 : (K28Cubic.c1 : ZMod 466673) ≠ 0 := by decide
theorem hpExp466673 : ¬ 466673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 466673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp466717 : Nat.Prime 466717 := by norm_num
theorem hc1466717 : (K28Cubic.c1 : ZMod 466717) ≠ 0 := by decide
theorem hpExp466717 : ¬ 466717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 466717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp466723 : Nat.Prime 466723 := by norm_num
theorem hc1466723 : (K28Cubic.c1 : ZMod 466723) ≠ 0 := by decide
theorem hpExp466723 : ¬ 466723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 466723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp466729 : Nat.Prime 466729 := by norm_num
theorem hc1466729 : (K28Cubic.c1 : ZMod 466729) ≠ 0 := by decide
theorem hpExp466729 : ¬ 466729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 466729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp466733 : Nat.Prime 466733 := by norm_num
theorem hc1466733 : (K28Cubic.c1 : ZMod 466733) ≠ 0 := by decide
theorem hpExp466733 : ¬ 466733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 466733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp466747 : Nat.Prime 466747 := by norm_num
theorem hc1466747 : (K28Cubic.c1 : ZMod 466747) ≠ 0 := by decide
theorem hpExp466747 : ¬ 466747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 466747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp466853 : Nat.Prime 466853 := by norm_num
theorem hc1466853 : (K28Cubic.c1 : ZMod 466853) ≠ 0 := by decide
theorem hpExp466853 : ¬ 466853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 466853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp466859 : Nat.Prime 466859 := by norm_num
theorem hc1466859 : (K28Cubic.c1 : ZMod 466859) ≠ 0 := by decide
theorem hpExp466859 : ¬ 466859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 466859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp466909 : Nat.Prime 466909 := by norm_num
theorem hc1466909 : (K28Cubic.c1 : ZMod 466909) ≠ 0 := by decide
theorem hpExp466909 : ¬ 466909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 466909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp466913 : Nat.Prime 466913 := by norm_num
theorem hc1466913 : (K28Cubic.c1 : ZMod 466913) ≠ 0 := by decide
theorem hpExp466913 : ¬ 466913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 466913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp466919 : Nat.Prime 466919 := by norm_num
theorem hc1466919 : (K28Cubic.c1 : ZMod 466919) ≠ 0 := by decide
theorem hpExp466919 : ¬ 466919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 466919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp466957 : Nat.Prime 466957 := by norm_num
theorem hc1466957 : (K28Cubic.c1 : ZMod 466957) ≠ 0 := by decide
theorem hpExp466957 : ¬ 466957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 466957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp466997 : Nat.Prime 466997 := by norm_num
theorem hc1466997 : (K28Cubic.c1 : ZMod 466997) ≠ 0 := by decide
theorem hpExp466997 : ¬ 466997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 466997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp467003 : Nat.Prime 467003 := by norm_num
theorem hc1467003 : (K28Cubic.c1 : ZMod 467003) ≠ 0 := by decide
theorem hpExp467003 : ¬ 467003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 467003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp467009 : Nat.Prime 467009 := by norm_num
theorem hc1467009 : (K28Cubic.c1 : ZMod 467009) ≠ 0 := by decide
theorem hpExp467009 : ¬ 467009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 467009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp467021 : Nat.Prime 467021 := by norm_num
theorem hc1467021 : (K28Cubic.c1 : ZMod 467021) ≠ 0 := by decide
theorem hpExp467021 : ¬ 467021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 467021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp467119 : Nat.Prime 467119 := by norm_num
theorem hc1467119 : (K28Cubic.c1 : ZMod 467119) ≠ 0 := by decide
theorem hpExp467119 : ¬ 467119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 467119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp467141 : Nat.Prime 467141 := by norm_num
theorem hc1467141 : (K28Cubic.c1 : ZMod 467141) ≠ 0 := by decide
theorem hpExp467141 : ¬ 467141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 467141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp467147 : Nat.Prime 467147 := by norm_num
theorem hc1467147 : (K28Cubic.c1 : ZMod 467147) ≠ 0 := by decide
theorem hpExp467147 : ¬ 467147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 467147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp467171 : Nat.Prime 467171 := by norm_num
theorem hc1467171 : (K28Cubic.c1 : ZMod 467171) ≠ 0 := by decide
theorem hpExp467171 : ¬ 467171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 467171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp467183 : Nat.Prime 467183 := by norm_num
theorem hc1467183 : (K28Cubic.c1 : ZMod 467183) ≠ 0 := by decide
theorem hpExp467183 : ¬ 467183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 467183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp467197 : Nat.Prime 467197 := by norm_num
theorem hc1467197 : (K28Cubic.c1 : ZMod 467197) ≠ 0 := by decide
theorem hpExp467197 : ¬ 467197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 467197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp467209 : Nat.Prime 467209 := by norm_num
theorem hc1467209 : (K28Cubic.c1 : ZMod 467209) ≠ 0 := by decide
theorem hpExp467209 : ¬ 467209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 467209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp467237 : Nat.Prime 467237 := by norm_num
theorem hc1467237 : (K28Cubic.c1 : ZMod 467237) ≠ 0 := by decide
theorem hpExp467237 : ¬ 467237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 467237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp467239 : Nat.Prime 467239 := by norm_num
theorem hc1467239 : (K28Cubic.c1 : ZMod 467239) ≠ 0 := by decide
theorem hpExp467239 : ¬ 467239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 467239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp467261 : Nat.Prime 467261 := by norm_num
theorem hc1467261 : (K28Cubic.c1 : ZMod 467261) ≠ 0 := by decide
theorem hpExp467261 : ¬ 467261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 467261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp467293 : Nat.Prime 467293 := by norm_num
theorem hc1467293 : (K28Cubic.c1 : ZMod 467293) ≠ 0 := by decide
theorem hpExp467293 : ¬ 467293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 467293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp467297 : Nat.Prime 467297 := by norm_num
theorem hc1467297 : (K28Cubic.c1 : ZMod 467297) ≠ 0 := by decide
theorem hpExp467297 : ¬ 467297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 467297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp467317 : Nat.Prime 467317 := by norm_num
theorem hc1467317 : (K28Cubic.c1 : ZMod 467317) ≠ 0 := by decide
theorem hpExp467317 : ¬ 467317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 467317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block38656

/-- Raw-root certificates 38656 through 38911; original columns are stored explicitly. -/
def cert38656 : Fin 256 → RootCert := ![
  { original := ⟨38673, by norm_num⟩, p := 464003, hp := Block38656.hp464003, r := 82355, t := 228808, hrt := by decide, hc1 := Block38656.hc1464003, hpExp := Block38656.hpExp464003, ht := by decide },
  { original := ⟨38674, by norm_num⟩, p := 464011, hp := Block38656.hp464011, r := 214360, t := 369648, hrt := by decide, hc1 := Block38656.hc1464011, hpExp := Block38656.hpExp464011, ht := by decide },
  { original := ⟨38675, by norm_num⟩, p := 464011, hp := Block38656.hp464011, r := 219577, t := 41649, hrt := by decide, hc1 := Block38656.hc1464011, hpExp := Block38656.hpExp464011, ht := by decide },
  { original := ⟨38676, by norm_num⟩, p := 464011, hp := Block38656.hp464011, r := 323129, t := 52714, hrt := by decide, hc1 := Block38656.hc1464011, hpExp := Block38656.hpExp464011, ht := by decide },
  { original := ⟨38677, by norm_num⟩, p := 464021, hp := Block38656.hp464021, r := 207775, t := 442688, hrt := by decide, hc1 := Block38656.hc1464021, hpExp := Block38656.hpExp464021, ht := by decide },
  { original := ⟨38678, by norm_num⟩, p := 464033, hp := Block38656.hp464033, r := 374481, t := 340804, hrt := by decide, hc1 := Block38656.hc1464033, hpExp := Block38656.hpExp464033, ht := by decide },
  { original := ⟨38679, by norm_num⟩, p := 464047, hp := Block38656.hp464047, r := 33460, t := 98125, hrt := by decide, hc1 := Block38656.hc1464047, hpExp := Block38656.hpExp464047, ht := by decide },
  { original := ⟨38680, by norm_num⟩, p := 464069, hp := Block38656.hp464069, r := 152414, t := 318755, hrt := by decide, hc1 := Block38656.hc1464069, hpExp := Block38656.hpExp464069, ht := by decide },
  { original := ⟨38681, by norm_num⟩, p := 464081, hp := Block38656.hp464081, r := 323239, t := 38505, hrt := by decide, hc1 := Block38656.hc1464081, hpExp := Block38656.hpExp464081, ht := by decide },
  { original := ⟨38682, by norm_num⟩, p := 464089, hp := Block38656.hp464089, r := 167152, t := 60219, hrt := by decide, hc1 := Block38656.hc1464089, hpExp := Block38656.hpExp464089, ht := by decide },
  { original := ⟨38683, by norm_num⟩, p := 464129, hp := Block38656.hp464129, r := 287324, t := 368717, hrt := by decide, hc1 := Block38656.hc1464129, hpExp := Block38656.hpExp464129, ht := by decide },
  { original := ⟨38684, by norm_num⟩, p := 464131, hp := Block38656.hp464131, r := 151664, t := 48014, hrt := by decide, hc1 := Block38656.hc1464131, hpExp := Block38656.hpExp464131, ht := by decide },
  { original := ⟨38685, by norm_num⟩, p := 464131, hp := Block38656.hp464131, r := 264917, t := 2029, hrt := by decide, hc1 := Block38656.hc1464131, hpExp := Block38656.hpExp464131, ht := by decide },
  { original := ⟨38686, by norm_num⟩, p := 464131, hp := Block38656.hp464131, r := 350205, t := 414088, hrt := by decide, hc1 := Block38656.hc1464131, hpExp := Block38656.hpExp464131, ht := by decide },
  { original := ⟨38687, by norm_num⟩, p := 464137, hp := Block38656.hp464137, r := 456710, t := 302364, hrt := by decide, hc1 := Block38656.hc1464137, hpExp := Block38656.hpExp464137, ht := by decide },
  { original := ⟨38688, by norm_num⟩, p := 464141, hp := Block38656.hp464141, r := 156799, t := 259929, hrt := by decide, hc1 := Block38656.hc1464141, hpExp := Block38656.hpExp464141, ht := by decide },
  { original := ⟨38689, by norm_num⟩, p := 464141, hp := Block38656.hp464141, r := 208418, t := 413366, hrt := by decide, hc1 := Block38656.hc1464141, hpExp := Block38656.hpExp464141, ht := by decide },
  { original := ⟨38690, by norm_num⟩, p := 464141, hp := Block38656.hp464141, r := 460352, t := 254987, hrt := by decide, hc1 := Block38656.hc1464141, hpExp := Block38656.hpExp464141, ht := by decide },
  { original := ⟨38691, by norm_num⟩, p := 464143, hp := Block38656.hp464143, r := 362251, t := 233705, hrt := by decide, hc1 := Block38656.hc1464143, hpExp := Block38656.hpExp464143, ht := by decide },
  { original := ⟨38692, by norm_num⟩, p := 464173, hp := Block38656.hp464173, r := 7951, t := 431448, hrt := by decide, hc1 := Block38656.hc1464173, hpExp := Block38656.hpExp464173, ht := by decide },
  { original := ⟨38693, by norm_num⟩, p := 464197, hp := Block38656.hp464197, r := 164372, t := 98701, hrt := by decide, hc1 := Block38656.hc1464197, hpExp := Block38656.hpExp464197, ht := by decide },
  { original := ⟨38694, by norm_num⟩, p := 464201, hp := Block38656.hp464201, r := 322597, t := 233247, hrt := by decide, hc1 := Block38656.hc1464201, hpExp := Block38656.hpExp464201, ht := by decide },
  { original := ⟨38695, by norm_num⟩, p := 464237, hp := Block38656.hp464237, r := 122009, t := 77358, hrt := by decide, hc1 := Block38656.hc1464237, hpExp := Block38656.hpExp464237, ht := by decide },
  { original := ⟨38696, by norm_num⟩, p := 464251, hp := Block38656.hp464251, r := 72805, t := 319565, hrt := by decide, hc1 := Block38656.hc1464251, hpExp := Block38656.hpExp464251, ht := by decide },
  { original := ⟨38697, by norm_num⟩, p := 464257, hp := Block38656.hp464257, r := 104280, t := 405191, hrt := by decide, hc1 := Block38656.hc1464257, hpExp := Block38656.hpExp464257, ht := by decide },
  { original := ⟨38698, by norm_num⟩, p := 464257, hp := Block38656.hp464257, r := 145786, t := 368248, hrt := by decide, hc1 := Block38656.hc1464257, hpExp := Block38656.hpExp464257, ht := by decide },
  { original := ⟨38699, by norm_num⟩, p := 464257, hp := Block38656.hp464257, r := 179155, t := 155075, hrt := by decide, hc1 := Block38656.hc1464257, hpExp := Block38656.hpExp464257, ht := by decide },
  { original := ⟨38700, by norm_num⟩, p := 464263, hp := Block38656.hp464263, r := 281190, t := 44084, hrt := by decide, hc1 := Block38656.hc1464263, hpExp := Block38656.hpExp464263, ht := by decide },
  { original := ⟨38701, by norm_num⟩, p := 464279, hp := Block38656.hp464279, r := 208908, t := 151150, hrt := by decide, hc1 := Block38656.hc1464279, hpExp := Block38656.hpExp464279, ht := by decide },
  { original := ⟨38702, by norm_num⟩, p := 464281, hp := Block38656.hp464281, r := 94495, t := 260836, hrt := by decide, hc1 := Block38656.hc1464281, hpExp := Block38656.hpExp464281, ht := by decide },
  { original := ⟨38703, by norm_num⟩, p := 464291, hp := Block38656.hp464291, r := 224367, t := 27937, hrt := by decide, hc1 := Block38656.hc1464291, hpExp := Block38656.hpExp464291, ht := by decide },
  { original := ⟨38704, by norm_num⟩, p := 464291, hp := Block38656.hp464291, r := 248316, t := 19954, hrt := by decide, hc1 := Block38656.hc1464291, hpExp := Block38656.hpExp464291, ht := by decide },
  { original := ⟨38705, by norm_num⟩, p := 464291, hp := Block38656.hp464291, r := 451851, t := 416400, hrt := by decide, hc1 := Block38656.hc1464291, hpExp := Block38656.hpExp464291, ht := by decide },
  { original := ⟨38706, by norm_num⟩, p := 464309, hp := Block38656.hp464309, r := 313084, t := 446705, hrt := by decide, hc1 := Block38656.hc1464309, hpExp := Block38656.hpExp464309, ht := by decide },
  { original := ⟨38707, by norm_num⟩, p := 464311, hp := Block38656.hp464311, r := 51028, t := 367712, hrt := by decide, hc1 := Block38656.hc1464311, hpExp := Block38656.hpExp464311, ht := by decide },
  { original := ⟨38708, by norm_num⟩, p := 464327, hp := Block38656.hp464327, r := 161619, t := 94838, hrt := by decide, hc1 := Block38656.hc1464327, hpExp := Block38656.hpExp464327, ht := by decide },
  { original := ⟨38709, by norm_num⟩, p := 464327, hp := Block38656.hp464327, r := 436455, t := 200118, hrt := by decide, hc1 := Block38656.hc1464327, hpExp := Block38656.hpExp464327, ht := by decide },
  { original := ⟨38710, by norm_num⟩, p := 464327, hp := Block38656.hp464327, r := 444556, t := 169371, hrt := by decide, hc1 := Block38656.hc1464327, hpExp := Block38656.hpExp464327, ht := by decide },
  { original := ⟨38711, by norm_num⟩, p := 464371, hp := Block38656.hp464371, r := 181759, t := 450789, hrt := by decide, hc1 := Block38656.hc1464371, hpExp := Block38656.hpExp464371, ht := by decide },
  { original := ⟨38712, by norm_num⟩, p := 464383, hp := Block38656.hp464383, r := 267679, t := 182066, hrt := by decide, hc1 := Block38656.hc1464383, hpExp := Block38656.hpExp464383, ht := by decide },
  { original := ⟨38713, by norm_num⟩, p := 464413, hp := Block38656.hp464413, r := 452202, t := 285369, hrt := by decide, hc1 := Block38656.hc1464413, hpExp := Block38656.hpExp464413, ht := by decide },
  { original := ⟨38714, by norm_num⟩, p := 464447, hp := Block38656.hp464447, r := 294448, t := 337292, hrt := by decide, hc1 := Block38656.hc1464447, hpExp := Block38656.hpExp464447, ht := by decide },
  { original := ⟨38715, by norm_num⟩, p := 464459, hp := Block38656.hp464459, r := 186503, t := 418779, hrt := by decide, hc1 := Block38656.hc1464459, hpExp := Block38656.hpExp464459, ht := by decide },
  { original := ⟨38716, by norm_num⟩, p := 464459, hp := Block38656.hp464459, r := 336644, t := 302911, hrt := by decide, hc1 := Block38656.hc1464459, hpExp := Block38656.hpExp464459, ht := by decide },
  { original := ⟨38717, by norm_num⟩, p := 464459, hp := Block38656.hp464459, r := 400674, t := 207228, hrt := by decide, hc1 := Block38656.hc1464459, hpExp := Block38656.hpExp464459, ht := by decide },
  { original := ⟨38718, by norm_num⟩, p := 464467, hp := Block38656.hp464467, r := 142357, t := 436282, hrt := by decide, hc1 := Block38656.hc1464467, hpExp := Block38656.hpExp464467, ht := by decide },
  { original := ⟨38719, by norm_num⟩, p := 464467, hp := Block38656.hp464467, r := 146002, t := 324427, hrt := by decide, hc1 := Block38656.hc1464467, hpExp := Block38656.hpExp464467, ht := by decide },
  { original := ⟨38720, by norm_num⟩, p := 464467, hp := Block38656.hp464467, r := 153895, t := 168225, hrt := by decide, hc1 := Block38656.hc1464467, hpExp := Block38656.hpExp464467, ht := by decide },
  { original := ⟨38721, by norm_num⟩, p := 464479, hp := Block38656.hp464479, r := 194, t := 198718, hrt := by decide, hc1 := Block38656.hc1464479, hpExp := Block38656.hpExp464479, ht := by decide },
  { original := ⟨38722, by norm_num⟩, p := 464483, hp := Block38656.hp464483, r := 1019, t := 190041, hrt := by decide, hc1 := Block38656.hc1464483, hpExp := Block38656.hpExp464483, ht := by decide },
  { original := ⟨38723, by norm_num⟩, p := 464483, hp := Block38656.hp464483, r := 124693, t := 329386, hrt := by decide, hc1 := Block38656.hc1464483, hpExp := Block38656.hpExp464483, ht := by decide },
  { original := ⟨38724, by norm_num⟩, p := 464483, hp := Block38656.hp464483, r := 441985, t := 409539, hrt := by decide, hc1 := Block38656.hc1464483, hpExp := Block38656.hpExp464483, ht := by decide },
  { original := ⟨38725, by norm_num⟩, p := 464521, hp := Block38656.hp464521, r := 435831, t := 216484, hrt := by decide, hc1 := Block38656.hc1464521, hpExp := Block38656.hpExp464521, ht := by decide },
  { original := ⟨38726, by norm_num⟩, p := 464537, hp := Block38656.hp464537, r := 236749, t := 56890, hrt := by decide, hc1 := Block38656.hc1464537, hpExp := Block38656.hpExp464537, ht := by decide },
  { original := ⟨38727, by norm_num⟩, p := 464539, hp := Block38656.hp464539, r := 219323, t := 95813, hrt := by decide, hc1 := Block38656.hc1464539, hpExp := Block38656.hpExp464539, ht := by decide },
  { original := ⟨38728, by norm_num⟩, p := 464549, hp := Block38656.hp464549, r := 134563, t := 382573, hrt := by decide, hc1 := Block38656.hc1464549, hpExp := Block38656.hpExp464549, ht := by decide },
  { original := ⟨38729, by norm_num⟩, p := 464591, hp := Block38656.hp464591, r := 307770, t := 108759, hrt := by decide, hc1 := Block38656.hc1464591, hpExp := Block38656.hpExp464591, ht := by decide },
  { original := ⟨38730, by norm_num⟩, p := 464621, hp := Block38656.hp464621, r := 247206, t := 14443, hrt := by decide, hc1 := Block38656.hc1464621, hpExp := Block38656.hpExp464621, ht := by decide },
  { original := ⟨38731, by norm_num⟩, p := 464647, hp := Block38656.hp464647, r := 33566, t := 269534, hrt := by decide, hc1 := Block38656.hc1464647, hpExp := Block38656.hpExp464647, ht := by decide },
  { original := ⟨38732, by norm_num⟩, p := 464663, hp := Block38656.hp464663, r := 156453, t := 379558, hrt := by decide, hc1 := Block38656.hc1464663, hpExp := Block38656.hpExp464663, ht := by decide },
  { original := ⟨38733, by norm_num⟩, p := 464663, hp := Block38656.hp464663, r := 195383, t := 48721, hrt := by decide, hc1 := Block38656.hc1464663, hpExp := Block38656.hpExp464663, ht := by decide },
  { original := ⟨38734, by norm_num⟩, p := 464663, hp := Block38656.hp464663, r := 349860, t := 36384, hrt := by decide, hc1 := Block38656.hc1464663, hpExp := Block38656.hpExp464663, ht := by decide },
  { original := ⟨38735, by norm_num⟩, p := 464687, hp := Block38656.hp464687, r := 48054, t := 77322, hrt := by decide, hc1 := Block38656.hc1464687, hpExp := Block38656.hpExp464687, ht := by decide },
  { original := ⟨38736, by norm_num⟩, p := 464687, hp := Block38656.hp464687, r := 270546, t := 147013, hrt := by decide, hc1 := Block38656.hc1464687, hpExp := Block38656.hpExp464687, ht := by decide },
  { original := ⟨38737, by norm_num⟩, p := 464687, hp := Block38656.hp464687, r := 398346, t := 240352, hrt := by decide, hc1 := Block38656.hc1464687, hpExp := Block38656.hpExp464687, ht := by decide },
  { original := ⟨38738, by norm_num⟩, p := 464699, hp := Block38656.hp464699, r := 44421, t := 23411, hrt := by decide, hc1 := Block38656.hc1464699, hpExp := Block38656.hpExp464699, ht := by decide },
  { original := ⟨38739, by norm_num⟩, p := 464747, hp := Block38656.hp464747, r := 316393, t := 270799, hrt := by decide, hc1 := Block38656.hc1464747, hpExp := Block38656.hpExp464747, ht := by decide },
  { original := ⟨38740, by norm_num⟩, p := 464749, hp := Block38656.hp464749, r := 230627, t := 437135, hrt := by decide, hc1 := Block38656.hc1464749, hpExp := Block38656.hpExp464749, ht := by decide },
  { original := ⟨38741, by norm_num⟩, p := 464749, hp := Block38656.hp464749, r := 242427, t := 118298, hrt := by decide, hc1 := Block38656.hc1464749, hpExp := Block38656.hpExp464749, ht := by decide },
  { original := ⟨38742, by norm_num⟩, p := 464749, hp := Block38656.hp464749, r := 243669, t := 374065, hrt := by decide, hc1 := Block38656.hc1464749, hpExp := Block38656.hpExp464749, ht := by decide },
  { original := ⟨38743, by norm_num⟩, p := 464753, hp := Block38656.hp464753, r := 363874, t := 374964, hrt := by decide, hc1 := Block38656.hc1464753, hpExp := Block38656.hpExp464753, ht := by decide },
  { original := ⟨38744, by norm_num⟩, p := 464771, hp := Block38656.hp464771, r := 311110, t := 174655, hrt := by decide, hc1 := Block38656.hc1464771, hpExp := Block38656.hpExp464771, ht := by decide },
  { original := ⟨38745, by norm_num⟩, p := 464801, hp := Block38656.hp464801, r := 23620, t := 76967, hrt := by decide, hc1 := Block38656.hc1464801, hpExp := Block38656.hpExp464801, ht := by decide },
  { original := ⟨38746, by norm_num⟩, p := 464819, hp := Block38656.hp464819, r := 62186, t := 238900, hrt := by decide, hc1 := Block38656.hc1464819, hpExp := Block38656.hpExp464819, ht := by decide },
  { original := ⟨38747, by norm_num⟩, p := 464843, hp := Block38656.hp464843, r := 460023, t := 270610, hrt := by decide, hc1 := Block38656.hc1464843, hpExp := Block38656.hpExp464843, ht := by decide },
  { original := ⟨38748, by norm_num⟩, p := 464857, hp := Block38656.hp464857, r := 313464, t := 443550, hrt := by decide, hc1 := Block38656.hc1464857, hpExp := Block38656.hpExp464857, ht := by decide },
  { original := ⟨38749, by norm_num⟩, p := 464897, hp := Block38656.hp464897, r := 152158, t := 180891, hrt := by decide, hc1 := Block38656.hc1464897, hpExp := Block38656.hpExp464897, ht := by decide },
  { original := ⟨38750, by norm_num⟩, p := 464897, hp := Block38656.hp464897, r := 266105, t := 326576, hrt := by decide, hc1 := Block38656.hc1464897, hpExp := Block38656.hpExp464897, ht := by decide },
  { original := ⟨38751, by norm_num⟩, p := 464897, hp := Block38656.hp464897, r := 316980, t := 422327, hrt := by decide, hc1 := Block38656.hc1464897, hpExp := Block38656.hpExp464897, ht := by decide },
  { original := ⟨38752, by norm_num⟩, p := 464909, hp := Block38656.hp464909, r := 135028, t := 13133, hrt := by decide, hc1 := Block38656.hc1464909, hpExp := Block38656.hpExp464909, ht := by decide },
  { original := ⟨38753, by norm_num⟩, p := 464927, hp := Block38656.hp464927, r := 406495, t := 401623, hrt := by decide, hc1 := Block38656.hc1464927, hpExp := Block38656.hpExp464927, ht := by decide },
  { original := ⟨38754, by norm_num⟩, p := 464939, hp := Block38656.hp464939, r := 135211, t := 277378, hrt := by decide, hc1 := Block38656.hc1464939, hpExp := Block38656.hpExp464939, ht := by decide },
  { original := ⟨38755, by norm_num⟩, p := 464951, hp := Block38656.hp464951, r := 104445, t := 259454, hrt := by decide, hc1 := Block38656.hc1464951, hpExp := Block38656.hpExp464951, ht := by decide },
  { original := ⟨38756, by norm_num⟩, p := 464983, hp := Block38656.hp464983, r := 163618, t := 406127, hrt := by decide, hc1 := Block38656.hc1464983, hpExp := Block38656.hpExp464983, ht := by decide },
  { original := ⟨38757, by norm_num⟩, p := 464993, hp := Block38656.hp464993, r := 103090, t := 222364, hrt := by decide, hc1 := Block38656.hc1464993, hpExp := Block38656.hpExp464993, ht := by decide },
  { original := ⟨38758, by norm_num⟩, p := 465007, hp := Block38656.hp465007, r := 193211, t := 72707, hrt := by decide, hc1 := Block38656.hc1465007, hpExp := Block38656.hpExp465007, ht := by decide },
  { original := ⟨38759, by norm_num⟩, p := 465011, hp := Block38656.hp465011, r := 348402, t := 418588, hrt := by decide, hc1 := Block38656.hc1465011, hpExp := Block38656.hpExp465011, ht := by decide },
  { original := ⟨38760, by norm_num⟩, p := 465011, hp := Block38656.hp465011, r := 362693, t := 28335, hrt := by decide, hc1 := Block38656.hc1465011, hpExp := Block38656.hpExp465011, ht := by decide },
  { original := ⟨38761, by norm_num⟩, p := 465011, hp := Block38656.hp465011, r := 434960, t := 18088, hrt := by decide, hc1 := Block38656.hc1465011, hpExp := Block38656.hpExp465011, ht := by decide },
  { original := ⟨38762, by norm_num⟩, p := 465019, hp := Block38656.hp465019, r := 64194, t := 297038, hrt := by decide, hc1 := Block38656.hc1465019, hpExp := Block38656.hpExp465019, ht := by decide },
  { original := ⟨38763, by norm_num⟩, p := 465019, hp := Block38656.hp465019, r := 136892, t := 269178, hrt := by decide, hc1 := Block38656.hc1465019, hpExp := Block38656.hpExp465019, ht := by decide },
  { original := ⟨38764, by norm_num⟩, p := 465019, hp := Block38656.hp465019, r := 215541, t := 363822, hrt := by decide, hc1 := Block38656.hc1465019, hpExp := Block38656.hpExp465019, ht := by decide },
  { original := ⟨38765, by norm_num⟩, p := 465041, hp := Block38656.hp465041, r := 46700, t := 101100, hrt := by decide, hc1 := Block38656.hc1465041, hpExp := Block38656.hpExp465041, ht := by decide },
  { original := ⟨38766, by norm_num⟩, p := 465041, hp := Block38656.hp465041, r := 360469, t := 84068, hrt := by decide, hc1 := Block38656.hc1465041, hpExp := Block38656.hpExp465041, ht := by decide },
  { original := ⟨38767, by norm_num⟩, p := 465041, hp := Block38656.hp465041, r := 459771, t := 279873, hrt := by decide, hc1 := Block38656.hc1465041, hpExp := Block38656.hpExp465041, ht := by decide },
  { original := ⟨38768, by norm_num⟩, p := 465071, hp := Block38656.hp465071, r := 21432, t := 274260, hrt := by decide, hc1 := Block38656.hc1465071, hpExp := Block38656.hpExp465071, ht := by decide },
  { original := ⟨38769, by norm_num⟩, p := 465071, hp := Block38656.hp465071, r := 75630, t := 449880, hrt := by decide, hc1 := Block38656.hc1465071, hpExp := Block38656.hpExp465071, ht := by decide },
  { original := ⟨38770, by norm_num⟩, p := 465071, hp := Block38656.hp465071, r := 138347, t := 206002, hrt := by decide, hc1 := Block38656.hc1465071, hpExp := Block38656.hpExp465071, ht := by decide },
  { original := ⟨38771, by norm_num⟩, p := 465079, hp := Block38656.hp465079, r := 255375, t := 215199, hrt := by decide, hc1 := Block38656.hc1465079, hpExp := Block38656.hpExp465079, ht := by decide },
  { original := ⟨38772, by norm_num⟩, p := 465089, hp := Block38656.hp465089, r := 163298, t := 423131, hrt := by decide, hc1 := Block38656.hc1465089, hpExp := Block38656.hpExp465089, ht := by decide },
  { original := ⟨38773, by norm_num⟩, p := 465151, hp := Block38656.hp465151, r := 305695, t := 225818, hrt := by decide, hc1 := Block38656.hc1465151, hpExp := Block38656.hpExp465151, ht := by decide },
  { original := ⟨38774, by norm_num⟩, p := 465163, hp := Block38656.hp465163, r := 36981, t := 450118, hrt := by decide, hc1 := Block38656.hc1465163, hpExp := Block38656.hpExp465163, ht := by decide },
  { original := ⟨38775, by norm_num⟩, p := 465167, hp := Block38656.hp465167, r := 454767, t := 339235, hrt := by decide, hc1 := Block38656.hc1465167, hpExp := Block38656.hpExp465167, ht := by decide },
  { original := ⟨38776, by norm_num⟩, p := 465169, hp := Block38656.hp465169, r := 307444, t := 430643, hrt := by decide, hc1 := Block38656.hc1465169, hpExp := Block38656.hpExp465169, ht := by decide },
  { original := ⟨38777, by norm_num⟩, p := 465169, hp := Block38656.hp465169, r := 334649, t := 180532, hrt := by decide, hc1 := Block38656.hc1465169, hpExp := Block38656.hpExp465169, ht := by decide },
  { original := ⟨38778, by norm_num⟩, p := 465169, hp := Block38656.hp465169, r := 462743, t := 319163, hrt := by decide, hc1 := Block38656.hc1465169, hpExp := Block38656.hpExp465169, ht := by decide },
  { original := ⟨38779, by norm_num⟩, p := 465173, hp := Block38656.hp465173, r := 5322, t := 9040, hrt := by decide, hc1 := Block38656.hc1465173, hpExp := Block38656.hpExp465173, ht := by decide },
  { original := ⟨38780, by norm_num⟩, p := 465173, hp := Block38656.hp465173, r := 17896, t := 11200, hrt := by decide, hc1 := Block38656.hc1465173, hpExp := Block38656.hpExp465173, ht := by decide },
  { original := ⟨38781, by norm_num⟩, p := 465173, hp := Block38656.hp465173, r := 41618, t := 444933, hrt := by decide, hc1 := Block38656.hc1465173, hpExp := Block38656.hpExp465173, ht := by decide },
  { original := ⟨38782, by norm_num⟩, p := 465187, hp := Block38656.hp465187, r := 305587, t := 74537, hrt := by decide, hc1 := Block38656.hc1465187, hpExp := Block38656.hpExp465187, ht := by decide },
  { original := ⟨38783, by norm_num⟩, p := 465209, hp := Block38656.hp465209, r := 22672, t := 188857, hrt := by decide, hc1 := Block38656.hc1465209, hpExp := Block38656.hpExp465209, ht := by decide },
  { original := ⟨38784, by norm_num⟩, p := 465211, hp := Block38656.hp465211, r := 243836, t := 251894, hrt := by decide, hc1 := Block38656.hc1465211, hpExp := Block38656.hpExp465211, ht := by decide },
  { original := ⟨38785, by norm_num⟩, p := 465211, hp := Block38656.hp465211, r := 288648, t := 235574, hrt := by decide, hc1 := Block38656.hc1465211, hpExp := Block38656.hpExp465211, ht := by decide },
  { original := ⟨38786, by norm_num⟩, p := 465211, hp := Block38656.hp465211, r := 378266, t := 442954, hrt := by decide, hc1 := Block38656.hc1465211, hpExp := Block38656.hpExp465211, ht := by decide },
  { original := ⟨38787, by norm_num⟩, p := 465259, hp := Block38656.hp465259, r := 57595, t := 84945, hrt := by decide, hc1 := Block38656.hc1465259, hpExp := Block38656.hpExp465259, ht := by decide },
  { original := ⟨38788, by norm_num⟩, p := 465259, hp := Block38656.hp465259, r := 240714, t := 147938, hrt := by decide, hc1 := Block38656.hc1465259, hpExp := Block38656.hpExp465259, ht := by decide },
  { original := ⟨38789, by norm_num⟩, p := 465259, hp := Block38656.hp465259, r := 258385, t := 232376, hrt := by decide, hc1 := Block38656.hc1465259, hpExp := Block38656.hpExp465259, ht := by decide },
  { original := ⟨38790, by norm_num⟩, p := 465271, hp := Block38656.hp465271, r := 76669, t := 179341, hrt := by decide, hc1 := Block38656.hc1465271, hpExp := Block38656.hpExp465271, ht := by decide },
  { original := ⟨38791, by norm_num⟩, p := 465271, hp := Block38656.hp465271, r := 175586, t := 216150, hrt := by decide, hc1 := Block38656.hc1465271, hpExp := Block38656.hpExp465271, ht := by decide },
  { original := ⟨38792, by norm_num⟩, p := 465271, hp := Block38656.hp465271, r := 374853, t := 69780, hrt := by decide, hc1 := Block38656.hc1465271, hpExp := Block38656.hpExp465271, ht := by decide },
  { original := ⟨38793, by norm_num⟩, p := 465277, hp := Block38656.hp465277, r := 382805, t := 195914, hrt := by decide, hc1 := Block38656.hc1465277, hpExp := Block38656.hpExp465277, ht := by decide },
  { original := ⟨38794, by norm_num⟩, p := 465281, hp := Block38656.hp465281, r := 30059, t := 132943, hrt := by decide, hc1 := Block38656.hc1465281, hpExp := Block38656.hpExp465281, ht := by decide },
  { original := ⟨38795, by norm_num⟩, p := 465281, hp := Block38656.hp465281, r := 358656, t := 18098, hrt := by decide, hc1 := Block38656.hc1465281, hpExp := Block38656.hpExp465281, ht := by decide },
  { original := ⟨38796, by norm_num⟩, p := 465281, hp := Block38656.hp465281, r := 428557, t := 314240, hrt := by decide, hc1 := Block38656.hc1465281, hpExp := Block38656.hpExp465281, ht := by decide },
  { original := ⟨38797, by norm_num⟩, p := 465299, hp := Block38656.hp465299, r := 137707, t := 218289, hrt := by decide, hc1 := Block38656.hc1465299, hpExp := Block38656.hpExp465299, ht := by decide },
  { original := ⟨38798, by norm_num⟩, p := 465317, hp := Block38656.hp465317, r := 332794, t := 405721, hrt := by decide, hc1 := Block38656.hc1465317, hpExp := Block38656.hpExp465317, ht := by decide },
  { original := ⟨38799, by norm_num⟩, p := 465331, hp := Block38656.hp465331, r := 124665, t := 203184, hrt := by decide, hc1 := Block38656.hc1465331, hpExp := Block38656.hpExp465331, ht := by decide },
  { original := ⟨38800, by norm_num⟩, p := 465337, hp := Block38656.hp465337, r := 214907, t := 79843, hrt := by decide, hc1 := Block38656.hc1465337, hpExp := Block38656.hpExp465337, ht := by decide },
  { original := ⟨38801, by norm_num⟩, p := 465373, hp := Block38656.hp465373, r := 105486, t := 194100, hrt := by decide, hc1 := Block38656.hc1465373, hpExp := Block38656.hpExp465373, ht := by decide },
  { original := ⟨38802, by norm_num⟩, p := 465379, hp := Block38656.hp465379, r := 401170, t := 93091, hrt := by decide, hc1 := Block38656.hc1465379, hpExp := Block38656.hpExp465379, ht := by decide },
  { original := ⟨38803, by norm_num⟩, p := 465383, hp := Block38656.hp465383, r := 45156, t := 362146, hrt := by decide, hc1 := Block38656.hc1465383, hpExp := Block38656.hpExp465383, ht := by decide },
  { original := ⟨38804, by norm_num⟩, p := 465433, hp := Block38656.hp465433, r := 324573, t := 25428, hrt := by decide, hc1 := Block38656.hc1465433, hpExp := Block38656.hpExp465433, ht := by decide },
  { original := ⟨38805, by norm_num⟩, p := 465523, hp := Block38656.hp465523, r := 58170, t := 422220, hrt := by decide, hc1 := Block38656.hc1465523, hpExp := Block38656.hpExp465523, ht := by decide },
  { original := ⟨38806, by norm_num⟩, p := 465529, hp := Block38656.hp465529, r := 411992, t := 458280, hrt := by decide, hc1 := Block38656.hc1465529, hpExp := Block38656.hpExp465529, ht := by decide },
  { original := ⟨38807, by norm_num⟩, p := 465541, hp := Block38656.hp465541, r := 113997, t := 434532, hrt := by decide, hc1 := Block38656.hc1465541, hpExp := Block38656.hpExp465541, ht := by decide },
  { original := ⟨38808, by norm_num⟩, p := 465541, hp := Block38656.hp465541, r := 177125, t := 373654, hrt := by decide, hc1 := Block38656.hc1465541, hpExp := Block38656.hpExp465541, ht := by decide },
  { original := ⟨38809, by norm_num⟩, p := 465541, hp := Block38656.hp465541, r := 349729, t := 122896, hrt := by decide, hc1 := Block38656.hc1465541, hpExp := Block38656.hpExp465541, ht := by decide },
  { original := ⟨38810, by norm_num⟩, p := 465581, hp := Block38656.hp465581, r := 454765, t := 192342, hrt := by decide, hc1 := Block38656.hc1465581, hpExp := Block38656.hpExp465581, ht := by decide },
  { original := ⟨38811, by norm_num⟩, p := 465587, hp := Block38656.hp465587, r := 11545, t := 320338, hrt := by decide, hc1 := Block38656.hc1465587, hpExp := Block38656.hpExp465587, ht := by decide },
  { original := ⟨38812, by norm_num⟩, p := 465587, hp := Block38656.hp465587, r := 99385, t := 44518, hrt := by decide, hc1 := Block38656.hc1465587, hpExp := Block38656.hpExp465587, ht := by decide },
  { original := ⟨38813, by norm_num⟩, p := 465587, hp := Block38656.hp465587, r := 119767, t := 100731, hrt := by decide, hc1 := Block38656.hc1465587, hpExp := Block38656.hpExp465587, ht := by decide },
  { original := ⟨38814, by norm_num⟩, p := 465631, hp := Block38656.hp465631, r := 266947, t := 266139, hrt := by decide, hc1 := Block38656.hc1465631, hpExp := Block38656.hpExp465631, ht := by decide },
  { original := ⟨38815, by norm_num⟩, p := 465643, hp := Block38656.hp465643, r := 238523, t := 13615, hrt := by decide, hc1 := Block38656.hc1465643, hpExp := Block38656.hpExp465643, ht := by decide },
  { original := ⟨38816, by norm_num⟩, p := 465643, hp := Block38656.hp465643, r := 374460, t := 82262, hrt := by decide, hc1 := Block38656.hc1465643, hpExp := Block38656.hpExp465643, ht := by decide },
  { original := ⟨38817, by norm_num⟩, p := 465643, hp := Block38656.hp465643, r := 390327, t := 369766, hrt := by decide, hc1 := Block38656.hc1465643, hpExp := Block38656.hpExp465643, ht := by decide },
  { original := ⟨38818, by norm_num⟩, p := 465649, hp := Block38656.hp465649, r := 151451, t := 169803, hrt := by decide, hc1 := Block38656.hc1465649, hpExp := Block38656.hpExp465649, ht := by decide },
  { original := ⟨38819, by norm_num⟩, p := 465679, hp := Block38656.hp465679, r := 109969, t := 297509, hrt := by decide, hc1 := Block38656.hc1465679, hpExp := Block38656.hpExp465679, ht := by decide },
  { original := ⟨38820, by norm_num⟩, p := 465679, hp := Block38656.hp465679, r := 134144, t := 375382, hrt := by decide, hc1 := Block38656.hc1465679, hpExp := Block38656.hpExp465679, ht := by decide },
  { original := ⟨38821, by norm_num⟩, p := 465679, hp := Block38656.hp465679, r := 179021, t := 258467, hrt := by decide, hc1 := Block38656.hc1465679, hpExp := Block38656.hpExp465679, ht := by decide },
  { original := ⟨38822, by norm_num⟩, p := 465701, hp := Block38656.hp465701, r := 103086, t := 304295, hrt := by decide, hc1 := Block38656.hc1465701, hpExp := Block38656.hpExp465701, ht := by decide },
  { original := ⟨38823, by norm_num⟩, p := 465739, hp := Block38656.hp465739, r := 147045, t := 360657, hrt := by decide, hc1 := Block38656.hc1465739, hpExp := Block38656.hpExp465739, ht := by decide },
  { original := ⟨38824, by norm_num⟩, p := 465761, hp := Block38656.hp465761, r := 333938, t := 126745, hrt := by decide, hc1 := Block38656.hc1465761, hpExp := Block38656.hpExp465761, ht := by decide },
  { original := ⟨38825, by norm_num⟩, p := 465781, hp := Block38656.hp465781, r := 247355, t := 143232, hrt := by decide, hc1 := Block38656.hc1465781, hpExp := Block38656.hpExp465781, ht := by decide },
  { original := ⟨38826, by norm_num⟩, p := 465781, hp := Block38656.hp465781, r := 455263, t := 102799, hrt := by decide, hc1 := Block38656.hc1465781, hpExp := Block38656.hpExp465781, ht := by decide },
  { original := ⟨38827, by norm_num⟩, p := 465781, hp := Block38656.hp465781, r := 458814, t := 219750, hrt := by decide, hc1 := Block38656.hc1465781, hpExp := Block38656.hpExp465781, ht := by decide },
  { original := ⟨38828, by norm_num⟩, p := 465797, hp := Block38656.hp465797, r := 325042, t := 198357, hrt := by decide, hc1 := Block38656.hc1465797, hpExp := Block38656.hpExp465797, ht := by decide },
  { original := ⟨38829, by norm_num⟩, p := 465887, hp := Block38656.hp465887, r := 430083, t := 285696, hrt := by decide, hc1 := Block38656.hc1465887, hpExp := Block38656.hpExp465887, ht := by decide },
  { original := ⟨38830, by norm_num⟩, p := 465893, hp := Block38656.hp465893, r := 130221, t := 180762, hrt := by decide, hc1 := Block38656.hc1465893, hpExp := Block38656.hpExp465893, ht := by decide },
  { original := ⟨38831, by norm_num⟩, p := 465893, hp := Block38656.hp465893, r := 305158, t := 336500, hrt := by decide, hc1 := Block38656.hc1465893, hpExp := Block38656.hpExp465893, ht := by decide },
  { original := ⟨38832, by norm_num⟩, p := 465893, hp := Block38656.hp465893, r := 391957, t := 414524, hrt := by decide, hc1 := Block38656.hc1465893, hpExp := Block38656.hpExp465893, ht := by decide },
  { original := ⟨38833, by norm_num⟩, p := 465901, hp := Block38656.hp465901, r := 146262, t := 95502, hrt := by decide, hc1 := Block38656.hc1465901, hpExp := Block38656.hpExp465901, ht := by decide },
  { original := ⟨38834, by norm_num⟩, p := 465901, hp := Block38656.hp465901, r := 265498, t := 82601, hrt := by decide, hc1 := Block38656.hc1465901, hpExp := Block38656.hpExp465901, ht := by decide },
  { original := ⟨38835, by norm_num⟩, p := 465901, hp := Block38656.hp465901, r := 320854, t := 287798, hrt := by decide, hc1 := Block38656.hc1465901, hpExp := Block38656.hpExp465901, ht := by decide },
  { original := ⟨38836, by norm_num⟩, p := 465917, hp := Block38656.hp465917, r := 449361, t := 52834, hrt := by decide, hc1 := Block38656.hc1465917, hpExp := Block38656.hpExp465917, ht := by decide },
  { original := ⟨38837, by norm_num⟩, p := 465929, hp := Block38656.hp465929, r := 368408, t := 98989, hrt := by decide, hc1 := Block38656.hc1465929, hpExp := Block38656.hpExp465929, ht := by decide },
  { original := ⟨38838, by norm_num⟩, p := 465977, hp := Block38656.hp465977, r := 228174, t := 460517, hrt := by decide, hc1 := Block38656.hc1465977, hpExp := Block38656.hpExp465977, ht := by decide },
  { original := ⟨38839, by norm_num⟩, p := 465989, hp := Block38656.hp465989, r := 341296, t := 315800, hrt := by decide, hc1 := Block38656.hc1465989, hpExp := Block38656.hpExp465989, ht := by decide },
  { original := ⟨38840, by norm_num⟩, p := 466009, hp := Block38656.hp466009, r := 413003, t := 299974, hrt := by decide, hc1 := Block38656.hc1466009, hpExp := Block38656.hpExp466009, ht := by decide },
  { original := ⟨38841, by norm_num⟩, p := 466019, hp := Block38656.hp466019, r := 299714, t := 442169, hrt := by decide, hc1 := Block38656.hc1466019, hpExp := Block38656.hpExp466019, ht := by decide },
  { original := ⟨38842, by norm_num⟩, p := 466019, hp := Block38656.hp466019, r := 319829, t := 91899, hrt := by decide, hc1 := Block38656.hc1466019, hpExp := Block38656.hpExp466019, ht := by decide },
  { original := ⟨38843, by norm_num⟩, p := 466019, hp := Block38656.hp466019, r := 421827, t := 397970, hrt := by decide, hc1 := Block38656.hc1466019, hpExp := Block38656.hpExp466019, ht := by decide },
  { original := ⟨38844, by norm_num⟩, p := 466043, hp := Block38656.hp466043, r := 447552, t := 221957, hrt := by decide, hc1 := Block38656.hc1466043, hpExp := Block38656.hpExp466043, ht := by decide },
  { original := ⟨38845, by norm_num⟩, p := 466061, hp := Block38656.hp466061, r := 384646, t := 435383, hrt := by decide, hc1 := Block38656.hc1466061, hpExp := Block38656.hpExp466061, ht := by decide },
  { original := ⟨38846, by norm_num⟩, p := 466073, hp := Block38656.hp466073, r := 181761, t := 65117, hrt := by decide, hc1 := Block38656.hc1466073, hpExp := Block38656.hpExp466073, ht := by decide },
  { original := ⟨38847, by norm_num⟩, p := 466079, hp := Block38656.hp466079, r := 134666, t := 457547, hrt := by decide, hc1 := Block38656.hc1466079, hpExp := Block38656.hpExp466079, ht := by decide },
  { original := ⟨38848, by norm_num⟩, p := 466087, hp := Block38656.hp466087, r := 5442, t := 229348, hrt := by decide, hc1 := Block38656.hc1466087, hpExp := Block38656.hpExp466087, ht := by decide },
  { original := ⟨38849, by norm_num⟩, p := 466087, hp := Block38656.hp466087, r := 358580, t := 202597, hrt := by decide, hc1 := Block38656.hc1466087, hpExp := Block38656.hpExp466087, ht := by decide },
  { original := ⟨38850, by norm_num⟩, p := 466087, hp := Block38656.hp466087, r := 438335, t := 34142, hrt := by decide, hc1 := Block38656.hc1466087, hpExp := Block38656.hpExp466087, ht := by decide },
  { original := ⟨38851, by norm_num⟩, p := 466121, hp := Block38656.hp466121, r := 66208, t := 423479, hrt := by decide, hc1 := Block38656.hc1466121, hpExp := Block38656.hpExp466121, ht := by decide },
  { original := ⟨38852, by norm_num⟩, p := 466121, hp := Block38656.hp466121, r := 202054, t := 410118, hrt := by decide, hc1 := Block38656.hc1466121, hpExp := Block38656.hpExp466121, ht := by decide },
  { original := ⟨38853, by norm_num⟩, p := 466121, hp := Block38656.hp466121, r := 318453, t := 98645, hrt := by decide, hc1 := Block38656.hc1466121, hpExp := Block38656.hpExp466121, ht := by decide },
  { original := ⟨38854, by norm_num⟩, p := 466139, hp := Block38656.hp466139, r := 7080, t := 87541, hrt := by decide, hc1 := Block38656.hc1466139, hpExp := Block38656.hpExp466139, ht := by decide },
  { original := ⟨38855, by norm_num⟩, p := 466139, hp := Block38656.hp466139, r := 325801, t := 30869, hrt := by decide, hc1 := Block38656.hc1466139, hpExp := Block38656.hpExp466139, ht := by decide },
  { original := ⟨38856, by norm_num⟩, p := 466139, hp := Block38656.hp466139, r := 429044, t := 347729, hrt := by decide, hc1 := Block38656.hc1466139, hpExp := Block38656.hpExp466139, ht := by decide },
  { original := ⟨38857, by norm_num⟩, p := 466153, hp := Block38656.hp466153, r := 434445, t := 269807, hrt := by decide, hc1 := Block38656.hc1466153, hpExp := Block38656.hpExp466153, ht := by decide },
  { original := ⟨38858, by norm_num⟩, p := 466171, hp := Block38656.hp466171, r := 295631, t := 112995, hrt := by decide, hc1 := Block38656.hc1466171, hpExp := Block38656.hpExp466171, ht := by decide },
  { original := ⟨38859, by norm_num⟩, p := 466181, hp := Block38656.hp466181, r := 366954, t := 307573, hrt := by decide, hc1 := Block38656.hc1466181, hpExp := Block38656.hpExp466181, ht := by decide },
  { original := ⟨38860, by norm_num⟩, p := 466243, hp := Block38656.hp466243, r := 164569, t := 193317, hrt := by decide, hc1 := Block38656.hc1466243, hpExp := Block38656.hpExp466243, ht := by decide },
  { original := ⟨38861, by norm_num⟩, p := 466267, hp := Block38656.hp466267, r := 416135, t := 80424, hrt := by decide, hc1 := Block38656.hc1466267, hpExp := Block38656.hpExp466267, ht := by decide },
  { original := ⟨38862, by norm_num⟩, p := 466273, hp := Block38656.hp466273, r := 194892, t := 142176, hrt := by decide, hc1 := Block38656.hc1466273, hpExp := Block38656.hpExp466273, ht := by decide },
  { original := ⟨38863, by norm_num⟩, p := 466283, hp := Block38656.hp466283, r := 35912, t := 440985, hrt := by decide, hc1 := Block38656.hc1466283, hpExp := Block38656.hpExp466283, ht := by decide },
  { original := ⟨38864, by norm_num⟩, p := 466303, hp := Block38656.hp466303, r := 70185, t := 287350, hrt := by decide, hc1 := Block38656.hc1466303, hpExp := Block38656.hpExp466303, ht := by decide },
  { original := ⟨38865, by norm_num⟩, p := 466321, hp := Block38656.hp466321, r := 138329, t := 205930, hrt := by decide, hc1 := Block38656.hc1466321, hpExp := Block38656.hpExp466321, ht := by decide },
  { original := ⟨38866, by norm_num⟩, p := 466331, hp := Block38656.hp466331, r := 335853, t := 330435, hrt := by decide, hc1 := Block38656.hc1466331, hpExp := Block38656.hpExp466331, ht := by decide },
  { original := ⟨38867, by norm_num⟩, p := 466331, hp := Block38656.hp466331, r := 387698, t := 371354, hrt := by decide, hc1 := Block38656.hc1466331, hpExp := Block38656.hpExp466331, ht := by decide },
  { original := ⟨38868, by norm_num⟩, p := 466331, hp := Block38656.hp466331, r := 405144, t := 230873, hrt := by decide, hc1 := Block38656.hc1466331, hpExp := Block38656.hpExp466331, ht := by decide },
  { original := ⟨38869, by norm_num⟩, p := 466339, hp := Block38656.hp466339, r := 422411, t := 387319, hrt := by decide, hc1 := Block38656.hc1466339, hpExp := Block38656.hpExp466339, ht := by decide },
  { original := ⟨38870, by norm_num⟩, p := 466357, hp := Block38656.hp466357, r := 127754, t := 18232, hrt := by decide, hc1 := Block38656.hc1466357, hpExp := Block38656.hpExp466357, ht := by decide },
  { original := ⟨38871, by norm_num⟩, p := 466373, hp := Block38656.hp466373, r := 402712, t := 292244, hrt := by decide, hc1 := Block38656.hc1466373, hpExp := Block38656.hpExp466373, ht := by decide },
  { original := ⟨38872, by norm_num⟩, p := 466409, hp := Block38656.hp466409, r := 185842, t := 345722, hrt := by decide, hc1 := Block38656.hc1466409, hpExp := Block38656.hpExp466409, ht := by decide },
  { original := ⟨38873, by norm_num⟩, p := 466423, hp := Block38656.hp466423, r := 262148, t := 361917, hrt := by decide, hc1 := Block38656.hc1466423, hpExp := Block38656.hpExp466423, ht := by decide },
  { original := ⟨38874, by norm_num⟩, p := 466441, hp := Block38656.hp466441, r := 28767, t := 308892, hrt := by decide, hc1 := Block38656.hc1466441, hpExp := Block38656.hpExp466441, ht := by decide },
  { original := ⟨38875, by norm_num⟩, p := 466483, hp := Block38656.hp466483, r := 218907, t := 184609, hrt := by decide, hc1 := Block38656.hc1466483, hpExp := Block38656.hpExp466483, ht := by decide },
  { original := ⟨38876, by norm_num⟩, p := 466517, hp := Block38656.hp466517, r := 402987, t := 429352, hrt := by decide, hc1 := Block38656.hc1466517, hpExp := Block38656.hpExp466517, ht := by decide },
  { original := ⟨38877, by norm_num⟩, p := 466537, hp := Block38656.hp466537, r := 102127, t := 196091, hrt := by decide, hc1 := Block38656.hc1466537, hpExp := Block38656.hpExp466537, ht := by decide },
  { original := ⟨38878, by norm_num⟩, p := 466537, hp := Block38656.hp466537, r := 107047, t := 140644, hrt := by decide, hc1 := Block38656.hc1466537, hpExp := Block38656.hpExp466537, ht := by decide },
  { original := ⟨38879, by norm_num⟩, p := 466537, hp := Block38656.hp466537, r := 293355, t := 129802, hrt := by decide, hc1 := Block38656.hc1466537, hpExp := Block38656.hpExp466537, ht := by decide },
  { original := ⟨38880, by norm_num⟩, p := 466547, hp := Block38656.hp466547, r := 201803, t := 237273, hrt := by decide, hc1 := Block38656.hc1466547, hpExp := Block38656.hpExp466547, ht := by decide },
  { original := ⟨38881, by norm_num⟩, p := 466553, hp := Block38656.hp466553, r := 9649, t := 431151, hrt := by decide, hc1 := Block38656.hc1466553, hpExp := Block38656.hpExp466553, ht := by decide },
  { original := ⟨38882, by norm_num⟩, p := 466561, hp := Block38656.hp466561, r := 360619, t := 97953, hrt := by decide, hc1 := Block38656.hc1466561, hpExp := Block38656.hpExp466561, ht := by decide },
  { original := ⟨38883, by norm_num⟩, p := 466567, hp := Block38656.hp466567, r := 159889, t := 37430, hrt := by decide, hc1 := Block38656.hc1466567, hpExp := Block38656.hpExp466567, ht := by decide },
  { original := ⟨38884, by norm_num⟩, p := 466649, hp := Block38656.hp466649, r := 59655, t := 59194, hrt := by decide, hc1 := Block38656.hc1466649, hpExp := Block38656.hpExp466649, ht := by decide },
  { original := ⟨38885, by norm_num⟩, p := 466651, hp := Block38656.hp466651, r := 130072, t := 115148, hrt := by decide, hc1 := Block38656.hc1466651, hpExp := Block38656.hpExp466651, ht := by decide },
  { original := ⟨38886, by norm_num⟩, p := 466673, hp := Block38656.hp466673, r := 87634, t := 416240, hrt := by decide, hc1 := Block38656.hc1466673, hpExp := Block38656.hpExp466673, ht := by decide },
  { original := ⟨38887, by norm_num⟩, p := 466717, hp := Block38656.hp466717, r := 207134, t := 51860, hrt := by decide, hc1 := Block38656.hc1466717, hpExp := Block38656.hpExp466717, ht := by decide },
  { original := ⟨38888, by norm_num⟩, p := 466717, hp := Block38656.hp466717, r := 242289, t := 377127, hrt := by decide, hc1 := Block38656.hc1466717, hpExp := Block38656.hpExp466717, ht := by decide },
  { original := ⟨38889, by norm_num⟩, p := 466717, hp := Block38656.hp466717, r := 408122, t := 37730, hrt := by decide, hc1 := Block38656.hc1466717, hpExp := Block38656.hpExp466717, ht := by decide },
  { original := ⟨38890, by norm_num⟩, p := 466723, hp := Block38656.hp466723, r := 262722, t := 466374, hrt := by decide, hc1 := Block38656.hc1466723, hpExp := Block38656.hpExp466723, ht := by decide },
  { original := ⟨38891, by norm_num⟩, p := 466729, hp := Block38656.hp466729, r := 10949, t := 153305, hrt := by decide, hc1 := Block38656.hc1466729, hpExp := Block38656.hpExp466729, ht := by decide },
  { original := ⟨38892, by norm_num⟩, p := 466729, hp := Block38656.hp466729, r := 78584, t := 273153, hrt := by decide, hc1 := Block38656.hc1466729, hpExp := Block38656.hpExp466729, ht := by decide },
  { original := ⟨38893, by norm_num⟩, p := 466729, hp := Block38656.hp466729, r := 98844, t := 40271, hrt := by decide, hc1 := Block38656.hc1466729, hpExp := Block38656.hpExp466729, ht := by decide },
  { original := ⟨38894, by norm_num⟩, p := 466733, hp := Block38656.hp466733, r := 191818, t := 120308, hrt := by decide, hc1 := Block38656.hc1466733, hpExp := Block38656.hpExp466733, ht := by decide },
  { original := ⟨38895, by norm_num⟩, p := 466747, hp := Block38656.hp466747, r := 404335, t := 232884, hrt := by decide, hc1 := Block38656.hc1466747, hpExp := Block38656.hpExp466747, ht := by decide },
  { original := ⟨38896, by norm_num⟩, p := 466853, hp := Block38656.hp466853, r := 236283, t := 96717, hrt := by decide, hc1 := Block38656.hc1466853, hpExp := Block38656.hpExp466853, ht := by decide },
  { original := ⟨38897, by norm_num⟩, p := 466859, hp := Block38656.hp466859, r := 203932, t := 137329, hrt := by decide, hc1 := Block38656.hc1466859, hpExp := Block38656.hpExp466859, ht := by decide },
  { original := ⟨38898, by norm_num⟩, p := 466909, hp := Block38656.hp466909, r := 139451, t := 89613, hrt := by decide, hc1 := Block38656.hc1466909, hpExp := Block38656.hpExp466909, ht := by decide },
  { original := ⟨38899, by norm_num⟩, p := 466909, hp := Block38656.hp466909, r := 211172, t := 214514, hrt := by decide, hc1 := Block38656.hc1466909, hpExp := Block38656.hpExp466909, ht := by decide },
  { original := ⟨38900, by norm_num⟩, p := 466909, hp := Block38656.hp466909, r := 342786, t := 162782, hrt := by decide, hc1 := Block38656.hc1466909, hpExp := Block38656.hpExp466909, ht := by decide },
  { original := ⟨38901, by norm_num⟩, p := 466913, hp := Block38656.hp466913, r := 321760, t := 113660, hrt := by decide, hc1 := Block38656.hc1466913, hpExp := Block38656.hpExp466913, ht := by decide },
  { original := ⟨38902, by norm_num⟩, p := 466919, hp := Block38656.hp466919, r := 59457, t := 92507, hrt := by decide, hc1 := Block38656.hc1466919, hpExp := Block38656.hpExp466919, ht := by decide },
  { original := ⟨38903, by norm_num⟩, p := 466957, hp := Block38656.hp466957, r := 108222, t := 109153, hrt := by decide, hc1 := Block38656.hc1466957, hpExp := Block38656.hpExp466957, ht := by decide },
  { original := ⟨38904, by norm_num⟩, p := 466957, hp := Block38656.hp466957, r := 115473, t := 299905, hrt := by decide, hc1 := Block38656.hc1466957, hpExp := Block38656.hpExp466957, ht := by decide },
  { original := ⟨38905, by norm_num⟩, p := 466957, hp := Block38656.hp466957, r := 203199, t := 57899, hrt := by decide, hc1 := Block38656.hc1466957, hpExp := Block38656.hpExp466957, ht := by decide },
  { original := ⟨38906, by norm_num⟩, p := 466997, hp := Block38656.hp466997, r := 320004, t := 118851, hrt := by decide, hc1 := Block38656.hc1466997, hpExp := Block38656.hpExp466997, ht := by decide },
  { original := ⟨38907, by norm_num⟩, p := 467003, hp := Block38656.hp467003, r := 281295, t := 249819, hrt := by decide, hc1 := Block38656.hc1467003, hpExp := Block38656.hpExp467003, ht := by decide },
  { original := ⟨38908, by norm_num⟩, p := 467009, hp := Block38656.hp467009, r := 269902, t := 444528, hrt := by decide, hc1 := Block38656.hc1467009, hpExp := Block38656.hpExp467009, ht := by decide },
  { original := ⟨38909, by norm_num⟩, p := 467021, hp := Block38656.hp467021, r := 170855, t := 445339, hrt := by decide, hc1 := Block38656.hc1467021, hpExp := Block38656.hpExp467021, ht := by decide },
  { original := ⟨38910, by norm_num⟩, p := 467119, hp := Block38656.hp467119, r := 153332, t := 246366, hrt := by decide, hc1 := Block38656.hc1467119, hpExp := Block38656.hpExp467119, ht := by decide },
  { original := ⟨38911, by norm_num⟩, p := 467119, hp := Block38656.hp467119, r := 198410, t := 100806, hrt := by decide, hc1 := Block38656.hc1467119, hpExp := Block38656.hpExp467119, ht := by decide },
  { original := ⟨38912, by norm_num⟩, p := 467119, hp := Block38656.hp467119, r := 389015, t := 119947, hrt := by decide, hc1 := Block38656.hc1467119, hpExp := Block38656.hpExp467119, ht := by decide },
  { original := ⟨38913, by norm_num⟩, p := 467141, hp := Block38656.hp467141, r := 296558, t := 333327, hrt := by decide, hc1 := Block38656.hc1467141, hpExp := Block38656.hpExp467141, ht := by decide },
  { original := ⟨38914, by norm_num⟩, p := 467147, hp := Block38656.hp467147, r := 201264, t := 401924, hrt := by decide, hc1 := Block38656.hc1467147, hpExp := Block38656.hpExp467147, ht := by decide },
  { original := ⟨38915, by norm_num⟩, p := 467171, hp := Block38656.hp467171, r := 20840, t := 47982, hrt := by decide, hc1 := Block38656.hc1467171, hpExp := Block38656.hpExp467171, ht := by decide },
  { original := ⟨38916, by norm_num⟩, p := 467183, hp := Block38656.hp467183, r := 437018, t := 81342, hrt := by decide, hc1 := Block38656.hc1467183, hpExp := Block38656.hpExp467183, ht := by decide },
  { original := ⟨38917, by norm_num⟩, p := 467197, hp := Block38656.hp467197, r := 314975, t := 148000, hrt := by decide, hc1 := Block38656.hc1467197, hpExp := Block38656.hpExp467197, ht := by decide },
  { original := ⟨38918, by norm_num⟩, p := 467209, hp := Block38656.hp467209, r := 459447, t := 134158, hrt := by decide, hc1 := Block38656.hc1467209, hpExp := Block38656.hpExp467209, ht := by decide },
  { original := ⟨38919, by norm_num⟩, p := 467237, hp := Block38656.hp467237, r := 137105, t := 65370, hrt := by decide, hc1 := Block38656.hc1467237, hpExp := Block38656.hpExp467237, ht := by decide },
  { original := ⟨38920, by norm_num⟩, p := 467239, hp := Block38656.hp467239, r := 137292, t := 3532, hrt := by decide, hc1 := Block38656.hc1467239, hpExp := Block38656.hpExp467239, ht := by decide },
  { original := ⟨38921, by norm_num⟩, p := 467239, hp := Block38656.hp467239, r := 341808, t := 75803, hrt := by decide, hc1 := Block38656.hc1467239, hpExp := Block38656.hpExp467239, ht := by decide },
  { original := ⟨38922, by norm_num⟩, p := 467239, hp := Block38656.hp467239, r := 436420, t := 387904, hrt := by decide, hc1 := Block38656.hc1467239, hpExp := Block38656.hpExp467239, ht := by decide },
  { original := ⟨38923, by norm_num⟩, p := 467261, hp := Block38656.hp467261, r := 325775, t := 212958, hrt := by decide, hc1 := Block38656.hc1467261, hpExp := Block38656.hpExp467261, ht := by decide },
  { original := ⟨38924, by norm_num⟩, p := 467293, hp := Block38656.hp467293, r := 31010, t := 318721, hrt := by decide, hc1 := Block38656.hc1467293, hpExp := Block38656.hpExp467293, ht := by decide },
  { original := ⟨38925, by norm_num⟩, p := 467293, hp := Block38656.hp467293, r := 195811, t := 75807, hrt := by decide, hc1 := Block38656.hc1467293, hpExp := Block38656.hpExp467293, ht := by decide },
  { original := ⟨38926, by norm_num⟩, p := 467293, hp := Block38656.hp467293, r := 393157, t := 72765, hrt := by decide, hc1 := Block38656.hc1467293, hpExp := Block38656.hpExp467293, ht := by decide },
  { original := ⟨38927, by norm_num⟩, p := 467297, hp := Block38656.hp467297, r := 433314, t := 329171, hrt := by decide, hc1 := Block38656.hc1467297, hpExp := Block38656.hpExp467297, ht := by decide },
  { original := ⟨38928, by norm_num⟩, p := 467317, hp := Block38656.hp467317, r := 209134, t := 19364, hrt := by decide, hc1 := Block38656.hc1467317, hpExp := Block38656.hpExp467317, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime38656 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert38656 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert38656_original : CertSeq 38656 cert38656 := by intro i; fin_cases i <;> rfl

theorem cert38656_rawRoot (i : Fin 256) : rawEval (cert38656 i).p (cert38656 i).r = 0 := by
  exact cert_rawRoot (cert38656 i)

@[simp] theorem prime38656_absNorm (i : Fin 256) :
    (prime38656 i).asIdeal.absNorm = (cert38656 i).p := by
  simp [prime38656]

@[simp] theorem prime38656_inertiaDeg (i : Fin 256) :
    (prime38656 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime38656]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert38656_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert38656_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime38656_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime38656_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
