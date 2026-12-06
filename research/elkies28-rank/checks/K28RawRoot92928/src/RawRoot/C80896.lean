import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block80896
theorem hp1033843 : Nat.Prime 1033843 := by norm_num
theorem hc11033843 : (K28Cubic.c1 : ZMod 1033843) ≠ 0 := by decide
theorem hpExp1033843 : ¬ 1033843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1033843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1033867 : Nat.Prime 1033867 := by norm_num
theorem hc11033867 : (K28Cubic.c1 : ZMod 1033867) ≠ 0 := by decide
theorem hpExp1033867 : ¬ 1033867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1033867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1033927 : Nat.Prime 1033927 := by norm_num
theorem hc11033927 : (K28Cubic.c1 : ZMod 1033927) ≠ 0 := by decide
theorem hpExp1033927 : ¬ 1033927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1033927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1033951 : Nat.Prime 1033951 := by norm_num
theorem hc11033951 : (K28Cubic.c1 : ZMod 1033951) ≠ 0 := by decide
theorem hpExp1033951 : ¬ 1033951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1033951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1034003 : Nat.Prime 1034003 := by norm_num
theorem hc11034003 : (K28Cubic.c1 : ZMod 1034003) ≠ 0 := by decide
theorem hpExp1034003 : ¬ 1034003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1034003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1034009 : Nat.Prime 1034009 := by norm_num
theorem hc11034009 : (K28Cubic.c1 : ZMod 1034009) ≠ 0 := by decide
theorem hpExp1034009 : ¬ 1034009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1034009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1034027 : Nat.Prime 1034027 := by norm_num
theorem hc11034027 : (K28Cubic.c1 : ZMod 1034027) ≠ 0 := by decide
theorem hpExp1034027 : ¬ 1034027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1034027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1034071 : Nat.Prime 1034071 := by norm_num
theorem hc11034071 : (K28Cubic.c1 : ZMod 1034071) ≠ 0 := by decide
theorem hpExp1034071 : ¬ 1034071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1034071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1034101 : Nat.Prime 1034101 := by norm_num
theorem hc11034101 : (K28Cubic.c1 : ZMod 1034101) ≠ 0 := by decide
theorem hpExp1034101 : ¬ 1034101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1034101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1034119 : Nat.Prime 1034119 := by norm_num
theorem hc11034119 : (K28Cubic.c1 : ZMod 1034119) ≠ 0 := by decide
theorem hpExp1034119 : ¬ 1034119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1034119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1034147 : Nat.Prime 1034147 := by norm_num
theorem hc11034147 : (K28Cubic.c1 : ZMod 1034147) ≠ 0 := by decide
theorem hpExp1034147 : ¬ 1034147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1034147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1034167 : Nat.Prime 1034167 := by norm_num
theorem hc11034167 : (K28Cubic.c1 : ZMod 1034167) ≠ 0 := by decide
theorem hpExp1034167 : ¬ 1034167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1034167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1034171 : Nat.Prime 1034171 := by norm_num
theorem hc11034171 : (K28Cubic.c1 : ZMod 1034171) ≠ 0 := by decide
theorem hpExp1034171 : ¬ 1034171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1034171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1034177 : Nat.Prime 1034177 := by norm_num
theorem hc11034177 : (K28Cubic.c1 : ZMod 1034177) ≠ 0 := by decide
theorem hpExp1034177 : ¬ 1034177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1034177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1034183 : Nat.Prime 1034183 := by norm_num
theorem hc11034183 : (K28Cubic.c1 : ZMod 1034183) ≠ 0 := by decide
theorem hpExp1034183 : ¬ 1034183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1034183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1034197 : Nat.Prime 1034197 := by norm_num
theorem hc11034197 : (K28Cubic.c1 : ZMod 1034197) ≠ 0 := by decide
theorem hpExp1034197 : ¬ 1034197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1034197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1034207 : Nat.Prime 1034207 := by norm_num
theorem hc11034207 : (K28Cubic.c1 : ZMod 1034207) ≠ 0 := by decide
theorem hpExp1034207 : ¬ 1034207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1034207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1034219 : Nat.Prime 1034219 := by norm_num
theorem hc11034219 : (K28Cubic.c1 : ZMod 1034219) ≠ 0 := by decide
theorem hpExp1034219 : ¬ 1034219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1034219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1034221 : Nat.Prime 1034221 := by norm_num
theorem hc11034221 : (K28Cubic.c1 : ZMod 1034221) ≠ 0 := by decide
theorem hpExp1034221 : ¬ 1034221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1034221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1034233 : Nat.Prime 1034233 := by norm_num
theorem hc11034233 : (K28Cubic.c1 : ZMod 1034233) ≠ 0 := by decide
theorem hpExp1034233 : ¬ 1034233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1034233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1034237 : Nat.Prime 1034237 := by norm_num
theorem hc11034237 : (K28Cubic.c1 : ZMod 1034237) ≠ 0 := by decide
theorem hpExp1034237 : ¬ 1034237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1034237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1034239 : Nat.Prime 1034239 := by norm_num
theorem hc11034239 : (K28Cubic.c1 : ZMod 1034239) ≠ 0 := by decide
theorem hpExp1034239 : ¬ 1034239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1034239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1034251 : Nat.Prime 1034251 := by norm_num
theorem hc11034251 : (K28Cubic.c1 : ZMod 1034251) ≠ 0 := by decide
theorem hpExp1034251 : ¬ 1034251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1034251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1034281 : Nat.Prime 1034281 := by norm_num
theorem hc11034281 : (K28Cubic.c1 : ZMod 1034281) ≠ 0 := by decide
theorem hpExp1034281 : ¬ 1034281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1034281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1034309 : Nat.Prime 1034309 := by norm_num
theorem hc11034309 : (K28Cubic.c1 : ZMod 1034309) ≠ 0 := by decide
theorem hpExp1034309 : ¬ 1034309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1034309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1034339 : Nat.Prime 1034339 := by norm_num
theorem hc11034339 : (K28Cubic.c1 : ZMod 1034339) ≠ 0 := by decide
theorem hpExp1034339 : ¬ 1034339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1034339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1034387 : Nat.Prime 1034387 := by norm_num
theorem hc11034387 : (K28Cubic.c1 : ZMod 1034387) ≠ 0 := by decide
theorem hpExp1034387 : ¬ 1034387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1034387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1034419 : Nat.Prime 1034419 := by norm_num
theorem hc11034419 : (K28Cubic.c1 : ZMod 1034419) ≠ 0 := by decide
theorem hpExp1034419 : ¬ 1034419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1034419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1034477 : Nat.Prime 1034477 := by norm_num
theorem hc11034477 : (K28Cubic.c1 : ZMod 1034477) ≠ 0 := by decide
theorem hpExp1034477 : ¬ 1034477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1034477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1034479 : Nat.Prime 1034479 := by norm_num
theorem hc11034479 : (K28Cubic.c1 : ZMod 1034479) ≠ 0 := by decide
theorem hpExp1034479 : ¬ 1034479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1034479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1034503 : Nat.Prime 1034503 := by norm_num
theorem hc11034503 : (K28Cubic.c1 : ZMod 1034503) ≠ 0 := by decide
theorem hpExp1034503 : ¬ 1034503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1034503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1034513 : Nat.Prime 1034513 := by norm_num
theorem hc11034513 : (K28Cubic.c1 : ZMod 1034513) ≠ 0 := by decide
theorem hpExp1034513 : ¬ 1034513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1034513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1034549 : Nat.Prime 1034549 := by norm_num
theorem hc11034549 : (K28Cubic.c1 : ZMod 1034549) ≠ 0 := by decide
theorem hpExp1034549 : ¬ 1034549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1034549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1034567 : Nat.Prime 1034567 := by norm_num
theorem hc11034567 : (K28Cubic.c1 : ZMod 1034567) ≠ 0 := by decide
theorem hpExp1034567 : ¬ 1034567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1034567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1034581 : Nat.Prime 1034581 := by norm_num
theorem hc11034581 : (K28Cubic.c1 : ZMod 1034581) ≠ 0 := by decide
theorem hpExp1034581 : ¬ 1034581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1034581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1034591 : Nat.Prime 1034591 := by norm_num
theorem hc11034591 : (K28Cubic.c1 : ZMod 1034591) ≠ 0 := by decide
theorem hpExp1034591 : ¬ 1034591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1034591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1034597 : Nat.Prime 1034597 := by norm_num
theorem hc11034597 : (K28Cubic.c1 : ZMod 1034597) ≠ 0 := by decide
theorem hpExp1034597 : ¬ 1034597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1034597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1034617 : Nat.Prime 1034617 := by norm_num
theorem hc11034617 : (K28Cubic.c1 : ZMod 1034617) ≠ 0 := by decide
theorem hpExp1034617 : ¬ 1034617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1034617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1034639 : Nat.Prime 1034639 := by norm_num
theorem hc11034639 : (K28Cubic.c1 : ZMod 1034639) ≠ 0 := by decide
theorem hpExp1034639 : ¬ 1034639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1034639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1034653 : Nat.Prime 1034653 := by norm_num
theorem hc11034653 : (K28Cubic.c1 : ZMod 1034653) ≠ 0 := by decide
theorem hpExp1034653 : ¬ 1034653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1034653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1034731 : Nat.Prime 1034731 := by norm_num
theorem hc11034731 : (K28Cubic.c1 : ZMod 1034731) ≠ 0 := by decide
theorem hpExp1034731 : ¬ 1034731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1034731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1034767 : Nat.Prime 1034767 := by norm_num
theorem hc11034767 : (K28Cubic.c1 : ZMod 1034767) ≠ 0 := by decide
theorem hpExp1034767 : ¬ 1034767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1034767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1034771 : Nat.Prime 1034771 := by norm_num
theorem hc11034771 : (K28Cubic.c1 : ZMod 1034771) ≠ 0 := by decide
theorem hpExp1034771 : ¬ 1034771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1034771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1034783 : Nat.Prime 1034783 := by norm_num
theorem hc11034783 : (K28Cubic.c1 : ZMod 1034783) ≠ 0 := by decide
theorem hpExp1034783 : ¬ 1034783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1034783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1034791 : Nat.Prime 1034791 := by norm_num
theorem hc11034791 : (K28Cubic.c1 : ZMod 1034791) ≠ 0 := by decide
theorem hpExp1034791 : ¬ 1034791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1034791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1034833 : Nat.Prime 1034833 := by norm_num
theorem hc11034833 : (K28Cubic.c1 : ZMod 1034833) ≠ 0 := by decide
theorem hpExp1034833 : ¬ 1034833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1034833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1034837 : Nat.Prime 1034837 := by norm_num
theorem hc11034837 : (K28Cubic.c1 : ZMod 1034837) ≠ 0 := by decide
theorem hpExp1034837 : ¬ 1034837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1034837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1034849 : Nat.Prime 1034849 := by norm_num
theorem hc11034849 : (K28Cubic.c1 : ZMod 1034849) ≠ 0 := by decide
theorem hpExp1034849 : ¬ 1034849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1034849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1034861 : Nat.Prime 1034861 := by norm_num
theorem hc11034861 : (K28Cubic.c1 : ZMod 1034861) ≠ 0 := by decide
theorem hpExp1034861 : ¬ 1034861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1034861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1034863 : Nat.Prime 1034863 := by norm_num
theorem hc11034863 : (K28Cubic.c1 : ZMod 1034863) ≠ 0 := by decide
theorem hpExp1034863 : ¬ 1034863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1034863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1034867 : Nat.Prime 1034867 := by norm_num
theorem hc11034867 : (K28Cubic.c1 : ZMod 1034867) ≠ 0 := by decide
theorem hpExp1034867 : ¬ 1034867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1034867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1034879 : Nat.Prime 1034879 := by norm_num
theorem hc11034879 : (K28Cubic.c1 : ZMod 1034879) ≠ 0 := by decide
theorem hpExp1034879 : ¬ 1034879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1034879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1034903 : Nat.Prime 1034903 := by norm_num
theorem hc11034903 : (K28Cubic.c1 : ZMod 1034903) ≠ 0 := by decide
theorem hpExp1034903 : ¬ 1034903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1034903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1034951 : Nat.Prime 1034951 := by norm_num
theorem hc11034951 : (K28Cubic.c1 : ZMod 1034951) ≠ 0 := by decide
theorem hpExp1034951 : ¬ 1034951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1034951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1034989 : Nat.Prime 1034989 := by norm_num
theorem hc11034989 : (K28Cubic.c1 : ZMod 1034989) ≠ 0 := by decide
theorem hpExp1034989 : ¬ 1034989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1034989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1035007 : Nat.Prime 1035007 := by norm_num
theorem hc11035007 : (K28Cubic.c1 : ZMod 1035007) ≠ 0 := by decide
theorem hpExp1035007 : ¬ 1035007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1035007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1035019 : Nat.Prime 1035019 := by norm_num
theorem hc11035019 : (K28Cubic.c1 : ZMod 1035019) ≠ 0 := by decide
theorem hpExp1035019 : ¬ 1035019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1035019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1035043 : Nat.Prime 1035043 := by norm_num
theorem hc11035043 : (K28Cubic.c1 : ZMod 1035043) ≠ 0 := by decide
theorem hpExp1035043 : ¬ 1035043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1035043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1035061 : Nat.Prime 1035061 := by norm_num
theorem hc11035061 : (K28Cubic.c1 : ZMod 1035061) ≠ 0 := by decide
theorem hpExp1035061 : ¬ 1035061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1035061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1035077 : Nat.Prime 1035077 := by norm_num
theorem hc11035077 : (K28Cubic.c1 : ZMod 1035077) ≠ 0 := by decide
theorem hpExp1035077 : ¬ 1035077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1035077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1035107 : Nat.Prime 1035107 := by norm_num
theorem hc11035107 : (K28Cubic.c1 : ZMod 1035107) ≠ 0 := by decide
theorem hpExp1035107 : ¬ 1035107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1035107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1035131 : Nat.Prime 1035131 := by norm_num
theorem hc11035131 : (K28Cubic.c1 : ZMod 1035131) ≠ 0 := by decide
theorem hpExp1035131 : ¬ 1035131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1035131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1035163 : Nat.Prime 1035163 := by norm_num
theorem hc11035163 : (K28Cubic.c1 : ZMod 1035163) ≠ 0 := by decide
theorem hpExp1035163 : ¬ 1035163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1035163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1035187 : Nat.Prime 1035187 := by norm_num
theorem hc11035187 : (K28Cubic.c1 : ZMod 1035187) ≠ 0 := by decide
theorem hpExp1035187 : ¬ 1035187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1035187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1035191 : Nat.Prime 1035191 := by norm_num
theorem hc11035191 : (K28Cubic.c1 : ZMod 1035191) ≠ 0 := by decide
theorem hpExp1035191 : ¬ 1035191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1035191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1035197 : Nat.Prime 1035197 := by norm_num
theorem hc11035197 : (K28Cubic.c1 : ZMod 1035197) ≠ 0 := by decide
theorem hpExp1035197 : ¬ 1035197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1035197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1035211 : Nat.Prime 1035211 := by norm_num
theorem hc11035211 : (K28Cubic.c1 : ZMod 1035211) ≠ 0 := by decide
theorem hpExp1035211 : ¬ 1035211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1035211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1035241 : Nat.Prime 1035241 := by norm_num
theorem hc11035241 : (K28Cubic.c1 : ZMod 1035241) ≠ 0 := by decide
theorem hpExp1035241 : ¬ 1035241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1035241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1035247 : Nat.Prime 1035247 := by norm_num
theorem hc11035247 : (K28Cubic.c1 : ZMod 1035247) ≠ 0 := by decide
theorem hpExp1035247 : ¬ 1035247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1035247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1035257 : Nat.Prime 1035257 := by norm_num
theorem hc11035257 : (K28Cubic.c1 : ZMod 1035257) ≠ 0 := by decide
theorem hpExp1035257 : ¬ 1035257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1035257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1035263 : Nat.Prime 1035263 := by norm_num
theorem hc11035263 : (K28Cubic.c1 : ZMod 1035263) ≠ 0 := by decide
theorem hpExp1035263 : ¬ 1035263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1035263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1035301 : Nat.Prime 1035301 := by norm_num
theorem hc11035301 : (K28Cubic.c1 : ZMod 1035301) ≠ 0 := by decide
theorem hpExp1035301 : ¬ 1035301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1035301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1035341 : Nat.Prime 1035341 := by norm_num
theorem hc11035341 : (K28Cubic.c1 : ZMod 1035341) ≠ 0 := by decide
theorem hpExp1035341 : ¬ 1035341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1035341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1035361 : Nat.Prime 1035361 := by norm_num
theorem hc11035361 : (K28Cubic.c1 : ZMod 1035361) ≠ 0 := by decide
theorem hpExp1035361 : ¬ 1035361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1035361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1035403 : Nat.Prime 1035403 := by norm_num
theorem hc11035403 : (K28Cubic.c1 : ZMod 1035403) ≠ 0 := by decide
theorem hpExp1035403 : ¬ 1035403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1035403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1035409 : Nat.Prime 1035409 := by norm_num
theorem hc11035409 : (K28Cubic.c1 : ZMod 1035409) ≠ 0 := by decide
theorem hpExp1035409 : ¬ 1035409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1035409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1035413 : Nat.Prime 1035413 := by norm_num
theorem hc11035413 : (K28Cubic.c1 : ZMod 1035413) ≠ 0 := by decide
theorem hpExp1035413 : ¬ 1035413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1035413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1035449 : Nat.Prime 1035449 := by norm_num
theorem hc11035449 : (K28Cubic.c1 : ZMod 1035449) ≠ 0 := by decide
theorem hpExp1035449 : ¬ 1035449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1035449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1035451 : Nat.Prime 1035451 := by norm_num
theorem hc11035451 : (K28Cubic.c1 : ZMod 1035451) ≠ 0 := by decide
theorem hpExp1035451 : ¬ 1035451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1035451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1035469 : Nat.Prime 1035469 := by norm_num
theorem hc11035469 : (K28Cubic.c1 : ZMod 1035469) ≠ 0 := by decide
theorem hpExp1035469 : ¬ 1035469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1035469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1035527 : Nat.Prime 1035527 := by norm_num
theorem hc11035527 : (K28Cubic.c1 : ZMod 1035527) ≠ 0 := by decide
theorem hpExp1035527 : ¬ 1035527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1035527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1035533 : Nat.Prime 1035533 := by norm_num
theorem hc11035533 : (K28Cubic.c1 : ZMod 1035533) ≠ 0 := by decide
theorem hpExp1035533 : ¬ 1035533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1035533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1035547 : Nat.Prime 1035547 := by norm_num
theorem hc11035547 : (K28Cubic.c1 : ZMod 1035547) ≠ 0 := by decide
theorem hpExp1035547 : ¬ 1035547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1035547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1035613 : Nat.Prime 1035613 := by norm_num
theorem hc11035613 : (K28Cubic.c1 : ZMod 1035613) ≠ 0 := by decide
theorem hpExp1035613 : ¬ 1035613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1035613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1035631 : Nat.Prime 1035631 := by norm_num
theorem hc11035631 : (K28Cubic.c1 : ZMod 1035631) ≠ 0 := by decide
theorem hpExp1035631 : ¬ 1035631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1035631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1035641 : Nat.Prime 1035641 := by norm_num
theorem hc11035641 : (K28Cubic.c1 : ZMod 1035641) ≠ 0 := by decide
theorem hpExp1035641 : ¬ 1035641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1035641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1035649 : Nat.Prime 1035649 := by norm_num
theorem hc11035649 : (K28Cubic.c1 : ZMod 1035649) ≠ 0 := by decide
theorem hpExp1035649 : ¬ 1035649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1035649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1035659 : Nat.Prime 1035659 := by norm_num
theorem hc11035659 : (K28Cubic.c1 : ZMod 1035659) ≠ 0 := by decide
theorem hpExp1035659 : ¬ 1035659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1035659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1035707 : Nat.Prime 1035707 := by norm_num
theorem hc11035707 : (K28Cubic.c1 : ZMod 1035707) ≠ 0 := by decide
theorem hpExp1035707 : ¬ 1035707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1035707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1035733 : Nat.Prime 1035733 := by norm_num
theorem hc11035733 : (K28Cubic.c1 : ZMod 1035733) ≠ 0 := by decide
theorem hpExp1035733 : ¬ 1035733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1035733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1035743 : Nat.Prime 1035743 := by norm_num
theorem hc11035743 : (K28Cubic.c1 : ZMod 1035743) ≠ 0 := by decide
theorem hpExp1035743 : ¬ 1035743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1035743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1035761 : Nat.Prime 1035761 := by norm_num
theorem hc11035761 : (K28Cubic.c1 : ZMod 1035761) ≠ 0 := by decide
theorem hpExp1035761 : ¬ 1035761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1035761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1035781 : Nat.Prime 1035781 := by norm_num
theorem hc11035781 : (K28Cubic.c1 : ZMod 1035781) ≠ 0 := by decide
theorem hpExp1035781 : ¬ 1035781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1035781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1035791 : Nat.Prime 1035791 := by norm_num
theorem hc11035791 : (K28Cubic.c1 : ZMod 1035791) ≠ 0 := by decide
theorem hpExp1035791 : ¬ 1035791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1035791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1035829 : Nat.Prime 1035829 := by norm_num
theorem hc11035829 : (K28Cubic.c1 : ZMod 1035829) ≠ 0 := by decide
theorem hpExp1035829 : ¬ 1035829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1035829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1035869 : Nat.Prime 1035869 := by norm_num
theorem hc11035869 : (K28Cubic.c1 : ZMod 1035869) ≠ 0 := by decide
theorem hpExp1035869 : ¬ 1035869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1035869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1035893 : Nat.Prime 1035893 := by norm_num
theorem hc11035893 : (K28Cubic.c1 : ZMod 1035893) ≠ 0 := by decide
theorem hpExp1035893 : ¬ 1035893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1035893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1035953 : Nat.Prime 1035953 := by norm_num
theorem hc11035953 : (K28Cubic.c1 : ZMod 1035953) ≠ 0 := by decide
theorem hpExp1035953 : ¬ 1035953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1035953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1035959 : Nat.Prime 1035959 := by norm_num
theorem hc11035959 : (K28Cubic.c1 : ZMod 1035959) ≠ 0 := by decide
theorem hpExp1035959 : ¬ 1035959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1035959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1035977 : Nat.Prime 1035977 := by norm_num
theorem hc11035977 : (K28Cubic.c1 : ZMod 1035977) ≠ 0 := by decide
theorem hpExp1035977 : ¬ 1035977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1035977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1036001 : Nat.Prime 1036001 := by norm_num
theorem hc11036001 : (K28Cubic.c1 : ZMod 1036001) ≠ 0 := by decide
theorem hpExp1036001 : ¬ 1036001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1036001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1036039 : Nat.Prime 1036039 := by norm_num
theorem hc11036039 : (K28Cubic.c1 : ZMod 1036039) ≠ 0 := by decide
theorem hpExp1036039 : ¬ 1036039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1036039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1036067 : Nat.Prime 1036067 := by norm_num
theorem hc11036067 : (K28Cubic.c1 : ZMod 1036067) ≠ 0 := by decide
theorem hpExp1036067 : ¬ 1036067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1036067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1036073 : Nat.Prime 1036073 := by norm_num
theorem hc11036073 : (K28Cubic.c1 : ZMod 1036073) ≠ 0 := by decide
theorem hpExp1036073 : ¬ 1036073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1036073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1036093 : Nat.Prime 1036093 := by norm_num
theorem hc11036093 : (K28Cubic.c1 : ZMod 1036093) ≠ 0 := by decide
theorem hpExp1036093 : ¬ 1036093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1036093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1036121 : Nat.Prime 1036121 := by norm_num
theorem hc11036121 : (K28Cubic.c1 : ZMod 1036121) ≠ 0 := by decide
theorem hpExp1036121 : ¬ 1036121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1036121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1036129 : Nat.Prime 1036129 := by norm_num
theorem hc11036129 : (K28Cubic.c1 : ZMod 1036129) ≠ 0 := by decide
theorem hpExp1036129 : ¬ 1036129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1036129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1036183 : Nat.Prime 1036183 := by norm_num
theorem hc11036183 : (K28Cubic.c1 : ZMod 1036183) ≠ 0 := by decide
theorem hpExp1036183 : ¬ 1036183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1036183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1036247 : Nat.Prime 1036247 := by norm_num
theorem hc11036247 : (K28Cubic.c1 : ZMod 1036247) ≠ 0 := by decide
theorem hpExp1036247 : ¬ 1036247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1036247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1036249 : Nat.Prime 1036249 := by norm_num
theorem hc11036249 : (K28Cubic.c1 : ZMod 1036249) ≠ 0 := by decide
theorem hpExp1036249 : ¬ 1036249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1036249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1036253 : Nat.Prime 1036253 := by norm_num
theorem hc11036253 : (K28Cubic.c1 : ZMod 1036253) ≠ 0 := by decide
theorem hpExp1036253 : ¬ 1036253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1036253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1036271 : Nat.Prime 1036271 := by norm_num
theorem hc11036271 : (K28Cubic.c1 : ZMod 1036271) ≠ 0 := by decide
theorem hpExp1036271 : ¬ 1036271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1036271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1036297 : Nat.Prime 1036297 := by norm_num
theorem hc11036297 : (K28Cubic.c1 : ZMod 1036297) ≠ 0 := by decide
theorem hpExp1036297 : ¬ 1036297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1036297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1036307 : Nat.Prime 1036307 := by norm_num
theorem hc11036307 : (K28Cubic.c1 : ZMod 1036307) ≠ 0 := by decide
theorem hpExp1036307 : ¬ 1036307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1036307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1036319 : Nat.Prime 1036319 := by norm_num
theorem hc11036319 : (K28Cubic.c1 : ZMod 1036319) ≠ 0 := by decide
theorem hpExp1036319 : ¬ 1036319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1036319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1036327 : Nat.Prime 1036327 := by norm_num
theorem hc11036327 : (K28Cubic.c1 : ZMod 1036327) ≠ 0 := by decide
theorem hpExp1036327 : ¬ 1036327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1036327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1036331 : Nat.Prime 1036331 := by norm_num
theorem hc11036331 : (K28Cubic.c1 : ZMod 1036331) ≠ 0 := by decide
theorem hpExp1036331 : ¬ 1036331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1036331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1036349 : Nat.Prime 1036349 := by norm_num
theorem hc11036349 : (K28Cubic.c1 : ZMod 1036349) ≠ 0 := by decide
theorem hpExp1036349 : ¬ 1036349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1036349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1036351 : Nat.Prime 1036351 := by norm_num
theorem hc11036351 : (K28Cubic.c1 : ZMod 1036351) ≠ 0 := by decide
theorem hpExp1036351 : ¬ 1036351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1036351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1036363 : Nat.Prime 1036363 := by norm_num
theorem hc11036363 : (K28Cubic.c1 : ZMod 1036363) ≠ 0 := by decide
theorem hpExp1036363 : ¬ 1036363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1036363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1036367 : Nat.Prime 1036367 := by norm_num
theorem hc11036367 : (K28Cubic.c1 : ZMod 1036367) ≠ 0 := by decide
theorem hpExp1036367 : ¬ 1036367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1036367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1036411 : Nat.Prime 1036411 := by norm_num
theorem hc11036411 : (K28Cubic.c1 : ZMod 1036411) ≠ 0 := by decide
theorem hpExp1036411 : ¬ 1036411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1036411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1036459 : Nat.Prime 1036459 := by norm_num
theorem hc11036459 : (K28Cubic.c1 : ZMod 1036459) ≠ 0 := by decide
theorem hpExp1036459 : ¬ 1036459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1036459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1036471 : Nat.Prime 1036471 := by norm_num
theorem hc11036471 : (K28Cubic.c1 : ZMod 1036471) ≠ 0 := by decide
theorem hpExp1036471 : ¬ 1036471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1036471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1036493 : Nat.Prime 1036493 := by norm_num
theorem hc11036493 : (K28Cubic.c1 : ZMod 1036493) ≠ 0 := by decide
theorem hpExp1036493 : ¬ 1036493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1036493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1036499 : Nat.Prime 1036499 := by norm_num
theorem hc11036499 : (K28Cubic.c1 : ZMod 1036499) ≠ 0 := by decide
theorem hpExp1036499 : ¬ 1036499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1036499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1036579 : Nat.Prime 1036579 := by norm_num
theorem hc11036579 : (K28Cubic.c1 : ZMod 1036579) ≠ 0 := by decide
theorem hpExp1036579 : ¬ 1036579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1036579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1036613 : Nat.Prime 1036613 := by norm_num
theorem hc11036613 : (K28Cubic.c1 : ZMod 1036613) ≠ 0 := by decide
theorem hpExp1036613 : ¬ 1036613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1036613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1036619 : Nat.Prime 1036619 := by norm_num
theorem hc11036619 : (K28Cubic.c1 : ZMod 1036619) ≠ 0 := by decide
theorem hpExp1036619 : ¬ 1036619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1036619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1036649 : Nat.Prime 1036649 := by norm_num
theorem hc11036649 : (K28Cubic.c1 : ZMod 1036649) ≠ 0 := by decide
theorem hpExp1036649 : ¬ 1036649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1036649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1036667 : Nat.Prime 1036667 := by norm_num
theorem hc11036667 : (K28Cubic.c1 : ZMod 1036667) ≠ 0 := by decide
theorem hpExp1036667 : ¬ 1036667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1036667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1036669 : Nat.Prime 1036669 := by norm_num
theorem hc11036669 : (K28Cubic.c1 : ZMod 1036669) ≠ 0 := by decide
theorem hpExp1036669 : ¬ 1036669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1036669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1036681 : Nat.Prime 1036681 := by norm_num
theorem hc11036681 : (K28Cubic.c1 : ZMod 1036681) ≠ 0 := by decide
theorem hpExp1036681 : ¬ 1036681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1036681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1036729 : Nat.Prime 1036729 := by norm_num
theorem hc11036729 : (K28Cubic.c1 : ZMod 1036729) ≠ 0 := by decide
theorem hpExp1036729 : ¬ 1036729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1036729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1036747 : Nat.Prime 1036747 := by norm_num
theorem hc11036747 : (K28Cubic.c1 : ZMod 1036747) ≠ 0 := by decide
theorem hpExp1036747 : ¬ 1036747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1036747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1036751 : Nat.Prime 1036751 := by norm_num
theorem hc11036751 : (K28Cubic.c1 : ZMod 1036751) ≠ 0 := by decide
theorem hpExp1036751 : ¬ 1036751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1036751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1036757 : Nat.Prime 1036757 := by norm_num
theorem hc11036757 : (K28Cubic.c1 : ZMod 1036757) ≠ 0 := by decide
theorem hpExp1036757 : ¬ 1036757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1036757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1036769 : Nat.Prime 1036769 := by norm_num
theorem hc11036769 : (K28Cubic.c1 : ZMod 1036769) ≠ 0 := by decide
theorem hpExp1036769 : ¬ 1036769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1036769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1036787 : Nat.Prime 1036787 := by norm_num
theorem hc11036787 : (K28Cubic.c1 : ZMod 1036787) ≠ 0 := by decide
theorem hpExp1036787 : ¬ 1036787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1036787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1036799 : Nat.Prime 1036799 := by norm_num
theorem hc11036799 : (K28Cubic.c1 : ZMod 1036799) ≠ 0 := by decide
theorem hpExp1036799 : ¬ 1036799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1036799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1036829 : Nat.Prime 1036829 := by norm_num
theorem hc11036829 : (K28Cubic.c1 : ZMod 1036829) ≠ 0 := by decide
theorem hpExp1036829 : ¬ 1036829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1036829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1036831 : Nat.Prime 1036831 := by norm_num
theorem hc11036831 : (K28Cubic.c1 : ZMod 1036831) ≠ 0 := by decide
theorem hpExp1036831 : ¬ 1036831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1036831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1036853 : Nat.Prime 1036853 := by norm_num
theorem hc11036853 : (K28Cubic.c1 : ZMod 1036853) ≠ 0 := by decide
theorem hpExp1036853 : ¬ 1036853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1036853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1036873 : Nat.Prime 1036873 := by norm_num
theorem hc11036873 : (K28Cubic.c1 : ZMod 1036873) ≠ 0 := by decide
theorem hpExp1036873 : ¬ 1036873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1036873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1036877 : Nat.Prime 1036877 := by norm_num
theorem hc11036877 : (K28Cubic.c1 : ZMod 1036877) ≠ 0 := by decide
theorem hpExp1036877 : ¬ 1036877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1036877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1036913 : Nat.Prime 1036913 := by norm_num
theorem hc11036913 : (K28Cubic.c1 : ZMod 1036913) ≠ 0 := by decide
theorem hpExp1036913 : ¬ 1036913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1036913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1036921 : Nat.Prime 1036921 := by norm_num
theorem hc11036921 : (K28Cubic.c1 : ZMod 1036921) ≠ 0 := by decide
theorem hpExp1036921 : ¬ 1036921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1036921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1036943 : Nat.Prime 1036943 := by norm_num
theorem hc11036943 : (K28Cubic.c1 : ZMod 1036943) ≠ 0 := by decide
theorem hpExp1036943 : ¬ 1036943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1036943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1036951 : Nat.Prime 1036951 := by norm_num
theorem hc11036951 : (K28Cubic.c1 : ZMod 1036951) ≠ 0 := by decide
theorem hpExp1036951 : ¬ 1036951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1036951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1036957 : Nat.Prime 1036957 := by norm_num
theorem hc11036957 : (K28Cubic.c1 : ZMod 1036957) ≠ 0 := by decide
theorem hpExp1036957 : ¬ 1036957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1036957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1036979 : Nat.Prime 1036979 := by norm_num
theorem hc11036979 : (K28Cubic.c1 : ZMod 1036979) ≠ 0 := by decide
theorem hpExp1036979 : ¬ 1036979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1036979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1036991 : Nat.Prime 1036991 := by norm_num
theorem hc11036991 : (K28Cubic.c1 : ZMod 1036991) ≠ 0 := by decide
theorem hpExp1036991 : ¬ 1036991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1036991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1037041 : Nat.Prime 1037041 := by norm_num
theorem hc11037041 : (K28Cubic.c1 : ZMod 1037041) ≠ 0 := by decide
theorem hpExp1037041 : ¬ 1037041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1037041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1037059 : Nat.Prime 1037059 := by norm_num
theorem hc11037059 : (K28Cubic.c1 : ZMod 1037059) ≠ 0 := by decide
theorem hpExp1037059 : ¬ 1037059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1037059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1037087 : Nat.Prime 1037087 := by norm_num
theorem hc11037087 : (K28Cubic.c1 : ZMod 1037087) ≠ 0 := by decide
theorem hpExp1037087 : ¬ 1037087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1037087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1037089 : Nat.Prime 1037089 := by norm_num
theorem hc11037089 : (K28Cubic.c1 : ZMod 1037089) ≠ 0 := by decide
theorem hpExp1037089 : ¬ 1037089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1037089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1037129 : Nat.Prime 1037129 := by norm_num
theorem hc11037129 : (K28Cubic.c1 : ZMod 1037129) ≠ 0 := by decide
theorem hpExp1037129 : ¬ 1037129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1037129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1037143 : Nat.Prime 1037143 := by norm_num
theorem hc11037143 : (K28Cubic.c1 : ZMod 1037143) ≠ 0 := by decide
theorem hpExp1037143 : ¬ 1037143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1037143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1037233 : Nat.Prime 1037233 := by norm_num
theorem hc11037233 : (K28Cubic.c1 : ZMod 1037233) ≠ 0 := by decide
theorem hpExp1037233 : ¬ 1037233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1037233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1037261 : Nat.Prime 1037261 := by norm_num
theorem hc11037261 : (K28Cubic.c1 : ZMod 1037261) ≠ 0 := by decide
theorem hpExp1037261 : ¬ 1037261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1037261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1037273 : Nat.Prime 1037273 := by norm_num
theorem hc11037273 : (K28Cubic.c1 : ZMod 1037273) ≠ 0 := by decide
theorem hpExp1037273 : ¬ 1037273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1037273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1037293 : Nat.Prime 1037293 := by norm_num
theorem hc11037293 : (K28Cubic.c1 : ZMod 1037293) ≠ 0 := by decide
theorem hpExp1037293 : ¬ 1037293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1037293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1037297 : Nat.Prime 1037297 := by norm_num
theorem hc11037297 : (K28Cubic.c1 : ZMod 1037297) ≠ 0 := by decide
theorem hpExp1037297 : ¬ 1037297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1037297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1037327 : Nat.Prime 1037327 := by norm_num
theorem hc11037327 : (K28Cubic.c1 : ZMod 1037327) ≠ 0 := by decide
theorem hpExp1037327 : ¬ 1037327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1037327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1037329 : Nat.Prime 1037329 := by norm_num
theorem hc11037329 : (K28Cubic.c1 : ZMod 1037329) ≠ 0 := by decide
theorem hpExp1037329 : ¬ 1037329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1037329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1037339 : Nat.Prime 1037339 := by norm_num
theorem hc11037339 : (K28Cubic.c1 : ZMod 1037339) ≠ 0 := by decide
theorem hpExp1037339 : ¬ 1037339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1037339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1037401 : Nat.Prime 1037401 := by norm_num
theorem hc11037401 : (K28Cubic.c1 : ZMod 1037401) ≠ 0 := by decide
theorem hpExp1037401 : ¬ 1037401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1037401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1037411 : Nat.Prime 1037411 := by norm_num
theorem hc11037411 : (K28Cubic.c1 : ZMod 1037411) ≠ 0 := by decide
theorem hpExp1037411 : ¬ 1037411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1037411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1037447 : Nat.Prime 1037447 := by norm_num
theorem hc11037447 : (K28Cubic.c1 : ZMod 1037447) ≠ 0 := by decide
theorem hpExp1037447 : ¬ 1037447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1037447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1037471 : Nat.Prime 1037471 := by norm_num
theorem hc11037471 : (K28Cubic.c1 : ZMod 1037471) ≠ 0 := by decide
theorem hpExp1037471 : ¬ 1037471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1037471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1037497 : Nat.Prime 1037497 := by norm_num
theorem hc11037497 : (K28Cubic.c1 : ZMod 1037497) ≠ 0 := by decide
theorem hpExp1037497 : ¬ 1037497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1037497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1037503 : Nat.Prime 1037503 := by norm_num
theorem hc11037503 : (K28Cubic.c1 : ZMod 1037503) ≠ 0 := by decide
theorem hpExp1037503 : ¬ 1037503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1037503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1037537 : Nat.Prime 1037537 := by norm_num
theorem hc11037537 : (K28Cubic.c1 : ZMod 1037537) ≠ 0 := by decide
theorem hpExp1037537 : ¬ 1037537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1037537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1037557 : Nat.Prime 1037557 := by norm_num
theorem hc11037557 : (K28Cubic.c1 : ZMod 1037557) ≠ 0 := by decide
theorem hpExp1037557 : ¬ 1037557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1037557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1037563 : Nat.Prime 1037563 := by norm_num
theorem hc11037563 : (K28Cubic.c1 : ZMod 1037563) ≠ 0 := by decide
theorem hpExp1037563 : ¬ 1037563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1037563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1037611 : Nat.Prime 1037611 := by norm_num
theorem hc11037611 : (K28Cubic.c1 : ZMod 1037611) ≠ 0 := by decide
theorem hpExp1037611 : ¬ 1037611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1037611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block80896

/-- Raw-root certificates 80896 through 81151; original columns are stored explicitly. -/
def cert80896 : Fin 256 → RootCert := ![
  { original := ⟨80913, by norm_num⟩, p := 1033843, hp := Block80896.hp1033843, r := 959962, t := 80675, hrt := by decide, hc1 := Block80896.hc11033843, hpExp := Block80896.hpExp1033843, ht := by decide },
  { original := ⟨80914, by norm_num⟩, p := 1033867, hp := Block80896.hp1033867, r := 7843, t := 324308, hrt := by decide, hc1 := Block80896.hc11033867, hpExp := Block80896.hpExp1033867, ht := by decide },
  { original := ⟨80915, by norm_num⟩, p := 1033927, hp := Block80896.hp1033927, r := 350058, t := 1006554, hrt := by decide, hc1 := Block80896.hc11033927, hpExp := Block80896.hpExp1033927, ht := by decide },
  { original := ⟨80916, by norm_num⟩, p := 1033951, hp := Block80896.hp1033951, r := 103623, t := 878395, hrt := by decide, hc1 := Block80896.hc11033951, hpExp := Block80896.hpExp1033951, ht := by decide },
  { original := ⟨80917, by norm_num⟩, p := 1034003, hp := Block80896.hp1034003, r := 959837, t := 713984, hrt := by decide, hc1 := Block80896.hc11034003, hpExp := Block80896.hpExp1034003, ht := by decide },
  { original := ⟨80918, by norm_num⟩, p := 1034009, hp := Block80896.hp1034009, r := 145024, t := 204088, hrt := by decide, hc1 := Block80896.hc11034009, hpExp := Block80896.hpExp1034009, ht := by decide },
  { original := ⟨80919, by norm_num⟩, p := 1034027, hp := Block80896.hp1034027, r := 718877, t := 308009, hrt := by decide, hc1 := Block80896.hc11034027, hpExp := Block80896.hpExp1034027, ht := by decide },
  { original := ⟨80920, by norm_num⟩, p := 1034071, hp := Block80896.hp1034071, r := 526342, t := 670423, hrt := by decide, hc1 := Block80896.hc11034071, hpExp := Block80896.hpExp1034071, ht := by decide },
  { original := ⟨80921, by norm_num⟩, p := 1034101, hp := Block80896.hp1034101, r := 906381, t := 593666, hrt := by decide, hc1 := Block80896.hc11034101, hpExp := Block80896.hpExp1034101, ht := by decide },
  { original := ⟨80922, by norm_num⟩, p := 1034119, hp := Block80896.hp1034119, r := 984175, t := 820313, hrt := by decide, hc1 := Block80896.hc11034119, hpExp := Block80896.hpExp1034119, ht := by decide },
  { original := ⟨80923, by norm_num⟩, p := 1034147, hp := Block80896.hp1034147, r := 71600, t := 270208, hrt := by decide, hc1 := Block80896.hc11034147, hpExp := Block80896.hpExp1034147, ht := by decide },
  { original := ⟨80924, by norm_num⟩, p := 1034147, hp := Block80896.hp1034147, r := 149276, t := 246927, hrt := by decide, hc1 := Block80896.hc11034147, hpExp := Block80896.hpExp1034147, ht := by decide },
  { original := ⟨80925, by norm_num⟩, p := 1034147, hp := Block80896.hp1034147, r := 910665, t := 517012, hrt := by decide, hc1 := Block80896.hc11034147, hpExp := Block80896.hpExp1034147, ht := by decide },
  { original := ⟨80926, by norm_num⟩, p := 1034167, hp := Block80896.hp1034167, r := 161119, t := 338229, hrt := by decide, hc1 := Block80896.hc11034167, hpExp := Block80896.hpExp1034167, ht := by decide },
  { original := ⟨80927, by norm_num⟩, p := 1034167, hp := Block80896.hp1034167, r := 397451, t := 220248, hrt := by decide, hc1 := Block80896.hc11034167, hpExp := Block80896.hpExp1034167, ht := by decide },
  { original := ⟨80928, by norm_num⟩, p := 1034167, hp := Block80896.hp1034167, r := 937613, t := 475690, hrt := by decide, hc1 := Block80896.hc11034167, hpExp := Block80896.hpExp1034167, ht := by decide },
  { original := ⟨80929, by norm_num⟩, p := 1034171, hp := Block80896.hp1034171, r := 528303, t := 426876, hrt := by decide, hc1 := Block80896.hc11034171, hpExp := Block80896.hpExp1034171, ht := by decide },
  { original := ⟨80930, by norm_num⟩, p := 1034177, hp := Block80896.hp1034177, r := 698319, t := 800763, hrt := by decide, hc1 := Block80896.hc11034177, hpExp := Block80896.hpExp1034177, ht := by decide },
  { original := ⟨80931, by norm_num⟩, p := 1034183, hp := Block80896.hp1034183, r := 68660, t := 676167, hrt := by decide, hc1 := Block80896.hc11034183, hpExp := Block80896.hpExp1034183, ht := by decide },
  { original := ⟨80932, by norm_num⟩, p := 1034183, hp := Block80896.hp1034183, r := 86773, t := 841816, hrt := by decide, hc1 := Block80896.hc11034183, hpExp := Block80896.hpExp1034183, ht := by decide },
  { original := ⟨80933, by norm_num⟩, p := 1034183, hp := Block80896.hp1034183, r := 449028, t := 550383, hrt := by decide, hc1 := Block80896.hc11034183, hpExp := Block80896.hpExp1034183, ht := by decide },
  { original := ⟨80934, by norm_num⟩, p := 1034197, hp := Block80896.hp1034197, r := 892161, t := 286260, hrt := by decide, hc1 := Block80896.hc11034197, hpExp := Block80896.hpExp1034197, ht := by decide },
  { original := ⟨80935, by norm_num⟩, p := 1034207, hp := Block80896.hp1034207, r := 967317, t := 71661, hrt := by decide, hc1 := Block80896.hc11034207, hpExp := Block80896.hpExp1034207, ht := by decide },
  { original := ⟨80936, by norm_num⟩, p := 1034219, hp := Block80896.hp1034219, r := 780691, t := 502272, hrt := by decide, hc1 := Block80896.hc11034219, hpExp := Block80896.hpExp1034219, ht := by decide },
  { original := ⟨80937, by norm_num⟩, p := 1034221, hp := Block80896.hp1034221, r := 925680, t := 967462, hrt := by decide, hc1 := Block80896.hc11034221, hpExp := Block80896.hpExp1034221, ht := by decide },
  { original := ⟨80938, by norm_num⟩, p := 1034233, hp := Block80896.hp1034233, r := 837200, t := 822028, hrt := by decide, hc1 := Block80896.hc11034233, hpExp := Block80896.hpExp1034233, ht := by decide },
  { original := ⟨80939, by norm_num⟩, p := 1034237, hp := Block80896.hp1034237, r := 49252, t := 589142, hrt := by decide, hc1 := Block80896.hc11034237, hpExp := Block80896.hpExp1034237, ht := by decide },
  { original := ⟨80940, by norm_num⟩, p := 1034239, hp := Block80896.hp1034239, r := 604727, t := 47372, hrt := by decide, hc1 := Block80896.hc11034239, hpExp := Block80896.hpExp1034239, ht := by decide },
  { original := ⟨80941, by norm_num⟩, p := 1034251, hp := Block80896.hp1034251, r := 544910, t := 727595, hrt := by decide, hc1 := Block80896.hc11034251, hpExp := Block80896.hpExp1034251, ht := by decide },
  { original := ⟨80942, by norm_num⟩, p := 1034281, hp := Block80896.hp1034281, r := 546870, t := 558995, hrt := by decide, hc1 := Block80896.hc11034281, hpExp := Block80896.hpExp1034281, ht := by decide },
  { original := ⟨80943, by norm_num⟩, p := 1034309, hp := Block80896.hp1034309, r := 48473, t := 460329, hrt := by decide, hc1 := Block80896.hc11034309, hpExp := Block80896.hpExp1034309, ht := by decide },
  { original := ⟨80944, by norm_num⟩, p := 1034309, hp := Block80896.hp1034309, r := 237909, t := 181173, hrt := by decide, hc1 := Block80896.hc11034309, hpExp := Block80896.hpExp1034309, ht := by decide },
  { original := ⟨80945, by norm_num⟩, p := 1034309, hp := Block80896.hp1034309, r := 587965, t := 392807, hrt := by decide, hc1 := Block80896.hc11034309, hpExp := Block80896.hpExp1034309, ht := by decide },
  { original := ⟨80946, by norm_num⟩, p := 1034339, hp := Block80896.hp1034339, r := 106391, t := 852068, hrt := by decide, hc1 := Block80896.hc11034339, hpExp := Block80896.hpExp1034339, ht := by decide },
  { original := ⟨80947, by norm_num⟩, p := 1034387, hp := Block80896.hp1034387, r := 697363, t := 23658, hrt := by decide, hc1 := Block80896.hc11034387, hpExp := Block80896.hpExp1034387, ht := by decide },
  { original := ⟨80948, by norm_num⟩, p := 1034419, hp := Block80896.hp1034419, r := 494191, t := 752518, hrt := by decide, hc1 := Block80896.hc11034419, hpExp := Block80896.hpExp1034419, ht := by decide },
  { original := ⟨80949, by norm_num⟩, p := 1034419, hp := Block80896.hp1034419, r := 562986, t := 879848, hrt := by decide, hc1 := Block80896.hc11034419, hpExp := Block80896.hpExp1034419, ht := by decide },
  { original := ⟨80950, by norm_num⟩, p := 1034419, hp := Block80896.hp1034419, r := 642380, t := 436472, hrt := by decide, hc1 := Block80896.hc11034419, hpExp := Block80896.hpExp1034419, ht := by decide },
  { original := ⟨80951, by norm_num⟩, p := 1034477, hp := Block80896.hp1034477, r := 253293, t := 326710, hrt := by decide, hc1 := Block80896.hc11034477, hpExp := Block80896.hpExp1034477, ht := by decide },
  { original := ⟨80952, by norm_num⟩, p := 1034479, hp := Block80896.hp1034479, r := 182118, t := 230630, hrt := by decide, hc1 := Block80896.hc11034479, hpExp := Block80896.hpExp1034479, ht := by decide },
  { original := ⟨80953, by norm_num⟩, p := 1034503, hp := Block80896.hp1034503, r := 880757, t := 960887, hrt := by decide, hc1 := Block80896.hc11034503, hpExp := Block80896.hpExp1034503, ht := by decide },
  { original := ⟨80954, by norm_num⟩, p := 1034513, hp := Block80896.hp1034513, r := 350237, t := 483376, hrt := by decide, hc1 := Block80896.hc11034513, hpExp := Block80896.hpExp1034513, ht := by decide },
  { original := ⟨80955, by norm_num⟩, p := 1034513, hp := Block80896.hp1034513, r := 382916, t := 192687, hrt := by decide, hc1 := Block80896.hc11034513, hpExp := Block80896.hpExp1034513, ht := by decide },
  { original := ⟨80956, by norm_num⟩, p := 1034513, hp := Block80896.hp1034513, r := 698861, t := 358450, hrt := by decide, hc1 := Block80896.hc11034513, hpExp := Block80896.hpExp1034513, ht := by decide },
  { original := ⟨80957, by norm_num⟩, p := 1034549, hp := Block80896.hp1034549, r := 478214, t := 871910, hrt := by decide, hc1 := Block80896.hc11034549, hpExp := Block80896.hpExp1034549, ht := by decide },
  { original := ⟨80958, by norm_num⟩, p := 1034567, hp := Block80896.hp1034567, r := 866786, t := 184675, hrt := by decide, hc1 := Block80896.hc11034567, hpExp := Block80896.hpExp1034567, ht := by decide },
  { original := ⟨80959, by norm_num⟩, p := 1034581, hp := Block80896.hp1034581, r := 310593, t := 296217, hrt := by decide, hc1 := Block80896.hc11034581, hpExp := Block80896.hpExp1034581, ht := by decide },
  { original := ⟨80960, by norm_num⟩, p := 1034591, hp := Block80896.hp1034591, r := 720381, t := 1016908, hrt := by decide, hc1 := Block80896.hc11034591, hpExp := Block80896.hpExp1034591, ht := by decide },
  { original := ⟨80961, by norm_num⟩, p := 1034597, hp := Block80896.hp1034597, r := 625934, t := 735123, hrt := by decide, hc1 := Block80896.hc11034597, hpExp := Block80896.hpExp1034597, ht := by decide },
  { original := ⟨80962, by norm_num⟩, p := 1034617, hp := Block80896.hp1034617, r := 888173, t := 669094, hrt := by decide, hc1 := Block80896.hc11034617, hpExp := Block80896.hpExp1034617, ht := by decide },
  { original := ⟨80963, by norm_num⟩, p := 1034639, hp := Block80896.hp1034639, r := 200527, t := 220732, hrt := by decide, hc1 := Block80896.hc11034639, hpExp := Block80896.hpExp1034639, ht := by decide },
  { original := ⟨80964, by norm_num⟩, p := 1034653, hp := Block80896.hp1034653, r := 1005655, t := 974253, hrt := by decide, hc1 := Block80896.hc11034653, hpExp := Block80896.hpExp1034653, ht := by decide },
  { original := ⟨80965, by norm_num⟩, p := 1034731, hp := Block80896.hp1034731, r := 698840, t := 47772, hrt := by decide, hc1 := Block80896.hc11034731, hpExp := Block80896.hpExp1034731, ht := by decide },
  { original := ⟨80966, by norm_num⟩, p := 1034767, hp := Block80896.hp1034767, r := 795957, t := 495694, hrt := by decide, hc1 := Block80896.hc11034767, hpExp := Block80896.hpExp1034767, ht := by decide },
  { original := ⟨80967, by norm_num⟩, p := 1034771, hp := Block80896.hp1034771, r := 161123, t := 387588, hrt := by decide, hc1 := Block80896.hc11034771, hpExp := Block80896.hpExp1034771, ht := by decide },
  { original := ⟨80968, by norm_num⟩, p := 1034783, hp := Block80896.hp1034783, r := 312680, t := 324753, hrt := by decide, hc1 := Block80896.hc11034783, hpExp := Block80896.hpExp1034783, ht := by decide },
  { original := ⟨80969, by norm_num⟩, p := 1034791, hp := Block80896.hp1034791, r := 324494, t := 415004, hrt := by decide, hc1 := Block80896.hc11034791, hpExp := Block80896.hpExp1034791, ht := by decide },
  { original := ⟨80970, by norm_num⟩, p := 1034791, hp := Block80896.hp1034791, r := 440652, t := 493092, hrt := by decide, hc1 := Block80896.hc11034791, hpExp := Block80896.hpExp1034791, ht := by decide },
  { original := ⟨80971, by norm_num⟩, p := 1034791, hp := Block80896.hp1034791, r := 813618, t := 126695, hrt := by decide, hc1 := Block80896.hc11034791, hpExp := Block80896.hpExp1034791, ht := by decide },
  { original := ⟨80972, by norm_num⟩, p := 1034833, hp := Block80896.hp1034833, r := 839547, t := 888588, hrt := by decide, hc1 := Block80896.hc11034833, hpExp := Block80896.hpExp1034833, ht := by decide },
  { original := ⟨80973, by norm_num⟩, p := 1034837, hp := Block80896.hp1034837, r := 582884, t := 470937, hrt := by decide, hc1 := Block80896.hc11034837, hpExp := Block80896.hpExp1034837, ht := by decide },
  { original := ⟨80974, by norm_num⟩, p := 1034849, hp := Block80896.hp1034849, r := 624622, t := 55183, hrt := by decide, hc1 := Block80896.hc11034849, hpExp := Block80896.hpExp1034849, ht := by decide },
  { original := ⟨80975, by norm_num⟩, p := 1034861, hp := Block80896.hp1034861, r := 973463, t := 381916, hrt := by decide, hc1 := Block80896.hc11034861, hpExp := Block80896.hpExp1034861, ht := by decide },
  { original := ⟨80976, by norm_num⟩, p := 1034863, hp := Block80896.hp1034863, r := 942704, t := 946476, hrt := by decide, hc1 := Block80896.hc11034863, hpExp := Block80896.hpExp1034863, ht := by decide },
  { original := ⟨80977, by norm_num⟩, p := 1034867, hp := Block80896.hp1034867, r := 169719, t := 172887, hrt := by decide, hc1 := Block80896.hc11034867, hpExp := Block80896.hpExp1034867, ht := by decide },
  { original := ⟨80978, by norm_num⟩, p := 1034867, hp := Block80896.hp1034867, r := 530263, t := 273549, hrt := by decide, hc1 := Block80896.hc11034867, hpExp := Block80896.hpExp1034867, ht := by decide },
  { original := ⟨80979, by norm_num⟩, p := 1034867, hp := Block80896.hp1034867, r := 927154, t := 588431, hrt := by decide, hc1 := Block80896.hc11034867, hpExp := Block80896.hpExp1034867, ht := by decide },
  { original := ⟨80980, by norm_num⟩, p := 1034879, hp := Block80896.hp1034879, r := 356306, t := 301561, hrt := by decide, hc1 := Block80896.hc11034879, hpExp := Block80896.hpExp1034879, ht := by decide },
  { original := ⟨80981, by norm_num⟩, p := 1034903, hp := Block80896.hp1034903, r := 723241, t := 265952, hrt := by decide, hc1 := Block80896.hc11034903, hpExp := Block80896.hpExp1034903, ht := by decide },
  { original := ⟨80982, by norm_num⟩, p := 1034951, hp := Block80896.hp1034951, r := 389502, t := 943698, hrt := by decide, hc1 := Block80896.hc11034951, hpExp := Block80896.hpExp1034951, ht := by decide },
  { original := ⟨80983, by norm_num⟩, p := 1034989, hp := Block80896.hp1034989, r := 108959, t := 71922, hrt := by decide, hc1 := Block80896.hc11034989, hpExp := Block80896.hpExp1034989, ht := by decide },
  { original := ⟨80984, by norm_num⟩, p := 1035007, hp := Block80896.hp1035007, r := 4885, t := 38883, hrt := by decide, hc1 := Block80896.hc11035007, hpExp := Block80896.hpExp1035007, ht := by decide },
  { original := ⟨80985, by norm_num⟩, p := 1035007, hp := Block80896.hp1035007, r := 28254, t := 1001647, hrt := by decide, hc1 := Block80896.hc11035007, hpExp := Block80896.hpExp1035007, ht := by decide },
  { original := ⟨80986, by norm_num⟩, p := 1035007, hp := Block80896.hp1035007, r := 146127, t := 1029484, hrt := by decide, hc1 := Block80896.hc11035007, hpExp := Block80896.hpExp1035007, ht := by decide },
  { original := ⟨80987, by norm_num⟩, p := 1035019, hp := Block80896.hp1035019, r := 152397, t := 130911, hrt := by decide, hc1 := Block80896.hc11035019, hpExp := Block80896.hpExp1035019, ht := by decide },
  { original := ⟨80988, by norm_num⟩, p := 1035043, hp := Block80896.hp1035043, r := 167486, t := 583800, hrt := by decide, hc1 := Block80896.hc11035043, hpExp := Block80896.hpExp1035043, ht := by decide },
  { original := ⟨80989, by norm_num⟩, p := 1035061, hp := Block80896.hp1035061, r := 484863, t := 783185, hrt := by decide, hc1 := Block80896.hc11035061, hpExp := Block80896.hpExp1035061, ht := by decide },
  { original := ⟨80990, by norm_num⟩, p := 1035077, hp := Block80896.hp1035077, r := 264873, t := 429977, hrt := by decide, hc1 := Block80896.hc11035077, hpExp := Block80896.hpExp1035077, ht := by decide },
  { original := ⟨80991, by norm_num⟩, p := 1035107, hp := Block80896.hp1035107, r := 1898, t := 708607, hrt := by decide, hc1 := Block80896.hc11035107, hpExp := Block80896.hpExp1035107, ht := by decide },
  { original := ⟨80992, by norm_num⟩, p := 1035107, hp := Block80896.hp1035107, r := 120793, t := 422612, hrt := by decide, hc1 := Block80896.hc11035107, hpExp := Block80896.hpExp1035107, ht := by decide },
  { original := ⟨80993, by norm_num⟩, p := 1035107, hp := Block80896.hp1035107, r := 244255, t := 938995, hrt := by decide, hc1 := Block80896.hc11035107, hpExp := Block80896.hpExp1035107, ht := by decide },
  { original := ⟨80994, by norm_num⟩, p := 1035131, hp := Block80896.hp1035131, r := 348119, t := 621791, hrt := by decide, hc1 := Block80896.hc11035131, hpExp := Block80896.hpExp1035131, ht := by decide },
  { original := ⟨80995, by norm_num⟩, p := 1035163, hp := Block80896.hp1035163, r := 685447, t := 161808, hrt := by decide, hc1 := Block80896.hc11035163, hpExp := Block80896.hpExp1035163, ht := by decide },
  { original := ⟨80996, by norm_num⟩, p := 1035187, hp := Block80896.hp1035187, r := 299803, t := 371783, hrt := by decide, hc1 := Block80896.hc11035187, hpExp := Block80896.hpExp1035187, ht := by decide },
  { original := ⟨80997, by norm_num⟩, p := 1035191, hp := Block80896.hp1035191, r := 809293, t := 438191, hrt := by decide, hc1 := Block80896.hc11035191, hpExp := Block80896.hpExp1035191, ht := by decide },
  { original := ⟨80998, by norm_num⟩, p := 1035197, hp := Block80896.hp1035197, r := 359152, t := 435746, hrt := by decide, hc1 := Block80896.hc11035197, hpExp := Block80896.hpExp1035197, ht := by decide },
  { original := ⟨80999, by norm_num⟩, p := 1035211, hp := Block80896.hp1035211, r := 200119, t := 698872, hrt := by decide, hc1 := Block80896.hc11035211, hpExp := Block80896.hpExp1035211, ht := by decide },
  { original := ⟨81000, by norm_num⟩, p := 1035211, hp := Block80896.hp1035211, r := 528864, t := 712661, hrt := by decide, hc1 := Block80896.hc11035211, hpExp := Block80896.hpExp1035211, ht := by decide },
  { original := ⟨81001, by norm_num⟩, p := 1035211, hp := Block80896.hp1035211, r := 585770, t := 658889, hrt := by decide, hc1 := Block80896.hc11035211, hpExp := Block80896.hpExp1035211, ht := by decide },
  { original := ⟨81002, by norm_num⟩, p := 1035241, hp := Block80896.hp1035241, r := 593940, t := 251371, hrt := by decide, hc1 := Block80896.hc11035241, hpExp := Block80896.hpExp1035241, ht := by decide },
  { original := ⟨81003, by norm_num⟩, p := 1035247, hp := Block80896.hp1035247, r := 92974, t := 784547, hrt := by decide, hc1 := Block80896.hc11035247, hpExp := Block80896.hpExp1035247, ht := by decide },
  { original := ⟨81004, by norm_num⟩, p := 1035257, hp := Block80896.hp1035257, r := 13375, t := 57304, hrt := by decide, hc1 := Block80896.hc11035257, hpExp := Block80896.hpExp1035257, ht := by decide },
  { original := ⟨81005, by norm_num⟩, p := 1035263, hp := Block80896.hp1035263, r := 514974, t := 874187, hrt := by decide, hc1 := Block80896.hc11035263, hpExp := Block80896.hpExp1035263, ht := by decide },
  { original := ⟨81006, by norm_num⟩, p := 1035263, hp := Block80896.hp1035263, r := 690461, t := 177533, hrt := by decide, hc1 := Block80896.hc11035263, hpExp := Block80896.hpExp1035263, ht := by decide },
  { original := ⟨81007, by norm_num⟩, p := 1035263, hp := Block80896.hp1035263, r := 945894, t := 1018806, hrt := by decide, hc1 := Block80896.hc11035263, hpExp := Block80896.hpExp1035263, ht := by decide },
  { original := ⟨81008, by norm_num⟩, p := 1035301, hp := Block80896.hp1035301, r := 141840, t := 195775, hrt := by decide, hc1 := Block80896.hc11035301, hpExp := Block80896.hpExp1035301, ht := by decide },
  { original := ⟨81009, by norm_num⟩, p := 1035341, hp := Block80896.hp1035341, r := 814182, t := 149785, hrt := by decide, hc1 := Block80896.hc11035341, hpExp := Block80896.hpExp1035341, ht := by decide },
  { original := ⟨81010, by norm_num⟩, p := 1035361, hp := Block80896.hp1035361, r := 133043, t := 984127, hrt := by decide, hc1 := Block80896.hc11035361, hpExp := Block80896.hpExp1035361, ht := by decide },
  { original := ⟨81011, by norm_num⟩, p := 1035403, hp := Block80896.hp1035403, r := 824675, t := 261209, hrt := by decide, hc1 := Block80896.hc11035403, hpExp := Block80896.hpExp1035403, ht := by decide },
  { original := ⟨81012, by norm_num⟩, p := 1035409, hp := Block80896.hp1035409, r := 396862, t := 871881, hrt := by decide, hc1 := Block80896.hc11035409, hpExp := Block80896.hpExp1035409, ht := by decide },
  { original := ⟨81013, by norm_num⟩, p := 1035413, hp := Block80896.hp1035413, r := 558849, t := 532707, hrt := by decide, hc1 := Block80896.hc11035413, hpExp := Block80896.hpExp1035413, ht := by decide },
  { original := ⟨81014, by norm_num⟩, p := 1035449, hp := Block80896.hp1035449, r := 75392, t := 491222, hrt := by decide, hc1 := Block80896.hc11035449, hpExp := Block80896.hpExp1035449, ht := by decide },
  { original := ⟨81015, by norm_num⟩, p := 1035451, hp := Block80896.hp1035451, r := 191573, t := 834158, hrt := by decide, hc1 := Block80896.hc11035451, hpExp := Block80896.hpExp1035451, ht := by decide },
  { original := ⟨81016, by norm_num⟩, p := 1035469, hp := Block80896.hp1035469, r := 191836, t := 732346, hrt := by decide, hc1 := Block80896.hc11035469, hpExp := Block80896.hpExp1035469, ht := by decide },
  { original := ⟨81017, by norm_num⟩, p := 1035527, hp := Block80896.hp1035527, r := 710209, t := 229056, hrt := by decide, hc1 := Block80896.hc11035527, hpExp := Block80896.hpExp1035527, ht := by decide },
  { original := ⟨81018, by norm_num⟩, p := 1035533, hp := Block80896.hp1035533, r := 225338, t := 224764, hrt := by decide, hc1 := Block80896.hc11035533, hpExp := Block80896.hpExp1035533, ht := by decide },
  { original := ⟨81019, by norm_num⟩, p := 1035547, hp := Block80896.hp1035547, r := 694515, t := 418411, hrt := by decide, hc1 := Block80896.hc11035547, hpExp := Block80896.hpExp1035547, ht := by decide },
  { original := ⟨81020, by norm_num⟩, p := 1035547, hp := Block80896.hp1035547, r := 932534, t := 635200, hrt := by decide, hc1 := Block80896.hc11035547, hpExp := Block80896.hpExp1035547, ht := by decide },
  { original := ⟨81021, by norm_num⟩, p := 1035547, hp := Block80896.hp1035547, r := 1003164, t := 1017483, hrt := by decide, hc1 := Block80896.hc11035547, hpExp := Block80896.hpExp1035547, ht := by decide },
  { original := ⟨81022, by norm_num⟩, p := 1035613, hp := Block80896.hp1035613, r := 733251, t := 525637, hrt := by decide, hc1 := Block80896.hc11035613, hpExp := Block80896.hpExp1035613, ht := by decide },
  { original := ⟨81023, by norm_num⟩, p := 1035631, hp := Block80896.hp1035631, r := 1001179, t := 113591, hrt := by decide, hc1 := Block80896.hc11035631, hpExp := Block80896.hpExp1035631, ht := by decide },
  { original := ⟨81024, by norm_num⟩, p := 1035641, hp := Block80896.hp1035641, r := 498902, t := 910032, hrt := by decide, hc1 := Block80896.hc11035641, hpExp := Block80896.hpExp1035641, ht := by decide },
  { original := ⟨81025, by norm_num⟩, p := 1035649, hp := Block80896.hp1035649, r := 489115, t := 43843, hrt := by decide, hc1 := Block80896.hc11035649, hpExp := Block80896.hpExp1035649, ht := by decide },
  { original := ⟨81026, by norm_num⟩, p := 1035659, hp := Block80896.hp1035659, r := 154628, t := 710209, hrt := by decide, hc1 := Block80896.hc11035659, hpExp := Block80896.hpExp1035659, ht := by decide },
  { original := ⟨81027, by norm_num⟩, p := 1035659, hp := Block80896.hp1035659, r := 608652, t := 844046, hrt := by decide, hc1 := Block80896.hc11035659, hpExp := Block80896.hpExp1035659, ht := by decide },
  { original := ⟨81028, by norm_num⟩, p := 1035659, hp := Block80896.hp1035659, r := 797437, t := 517063, hrt := by decide, hc1 := Block80896.hc11035659, hpExp := Block80896.hpExp1035659, ht := by decide },
  { original := ⟨81029, by norm_num⟩, p := 1035707, hp := Block80896.hp1035707, r := 297589, t := 663432, hrt := by decide, hc1 := Block80896.hc11035707, hpExp := Block80896.hpExp1035707, ht := by decide },
  { original := ⟨81030, by norm_num⟩, p := 1035733, hp := Block80896.hp1035733, r := 657500, t := 460209, hrt := by decide, hc1 := Block80896.hc11035733, hpExp := Block80896.hpExp1035733, ht := by decide },
  { original := ⟨81031, by norm_num⟩, p := 1035733, hp := Block80896.hp1035733, r := 731615, t := 423649, hrt := by decide, hc1 := Block80896.hc11035733, hpExp := Block80896.hpExp1035733, ht := by decide },
  { original := ⟨81032, by norm_num⟩, p := 1035733, hp := Block80896.hp1035733, r := 911724, t := 151875, hrt := by decide, hc1 := Block80896.hc11035733, hpExp := Block80896.hpExp1035733, ht := by decide },
  { original := ⟨81033, by norm_num⟩, p := 1035743, hp := Block80896.hp1035743, r := 198997, t := 163910, hrt := by decide, hc1 := Block80896.hc11035743, hpExp := Block80896.hpExp1035743, ht := by decide },
  { original := ⟨81034, by norm_num⟩, p := 1035743, hp := Block80896.hp1035743, r := 354115, t := 28169, hrt := by decide, hc1 := Block80896.hc11035743, hpExp := Block80896.hpExp1035743, ht := by decide },
  { original := ⟨81035, by norm_num⟩, p := 1035743, hp := Block80896.hp1035743, r := 909176, t := 843664, hrt := by decide, hc1 := Block80896.hc11035743, hpExp := Block80896.hpExp1035743, ht := by decide },
  { original := ⟨81036, by norm_num⟩, p := 1035761, hp := Block80896.hp1035761, r := 357100, t := 196554, hrt := by decide, hc1 := Block80896.hc11035761, hpExp := Block80896.hpExp1035761, ht := by decide },
  { original := ⟨81037, by norm_num⟩, p := 1035761, hp := Block80896.hp1035761, r := 618600, t := 956614, hrt := by decide, hc1 := Block80896.hc11035761, hpExp := Block80896.hpExp1035761, ht := by decide },
  { original := ⟨81038, by norm_num⟩, p := 1035761, hp := Block80896.hp1035761, r := 958903, t := 918354, hrt := by decide, hc1 := Block80896.hc11035761, hpExp := Block80896.hpExp1035761, ht := by decide },
  { original := ⟨81039, by norm_num⟩, p := 1035781, hp := Block80896.hp1035781, r := 248515, t := 433810, hrt := by decide, hc1 := Block80896.hc11035781, hpExp := Block80896.hpExp1035781, ht := by decide },
  { original := ⟨81040, by norm_num⟩, p := 1035791, hp := Block80896.hp1035791, r := 897551, t := 52756, hrt := by decide, hc1 := Block80896.hc11035791, hpExp := Block80896.hpExp1035791, ht := by decide },
  { original := ⟨81041, by norm_num⟩, p := 1035829, hp := Block80896.hp1035829, r := 383883, t := 358992, hrt := by decide, hc1 := Block80896.hc11035829, hpExp := Block80896.hpExp1035829, ht := by decide },
  { original := ⟨81042, by norm_num⟩, p := 1035829, hp := Block80896.hp1035829, r := 604432, t := 321851, hrt := by decide, hc1 := Block80896.hc11035829, hpExp := Block80896.hpExp1035829, ht := by decide },
  { original := ⟨81043, by norm_num⟩, p := 1035829, hp := Block80896.hp1035829, r := 729874, t := 354986, hrt := by decide, hc1 := Block80896.hc11035829, hpExp := Block80896.hpExp1035829, ht := by decide },
  { original := ⟨81044, by norm_num⟩, p := 1035869, hp := Block80896.hp1035869, r := 236414, t := 898149, hrt := by decide, hc1 := Block80896.hc11035869, hpExp := Block80896.hpExp1035869, ht := by decide },
  { original := ⟨81045, by norm_num⟩, p := 1035893, hp := Block80896.hp1035893, r := 304402, t := 375142, hrt := by decide, hc1 := Block80896.hc11035893, hpExp := Block80896.hpExp1035893, ht := by decide },
  { original := ⟨81046, by norm_num⟩, p := 1035893, hp := Block80896.hp1035893, r := 934594, t := 872546, hrt := by decide, hc1 := Block80896.hc11035893, hpExp := Block80896.hpExp1035893, ht := by decide },
  { original := ⟨81047, by norm_num⟩, p := 1035893, hp := Block80896.hp1035893, r := 1023176, t := 824098, hrt := by decide, hc1 := Block80896.hc11035893, hpExp := Block80896.hpExp1035893, ht := by decide },
  { original := ⟨81048, by norm_num⟩, p := 1035953, hp := Block80896.hp1035953, r := 204042, t := 868893, hrt := by decide, hc1 := Block80896.hc11035953, hpExp := Block80896.hpExp1035953, ht := by decide },
  { original := ⟨81049, by norm_num⟩, p := 1035953, hp := Block80896.hp1035953, r := 299400, t := 659769, hrt := by decide, hc1 := Block80896.hc11035953, hpExp := Block80896.hpExp1035953, ht := by decide },
  { original := ⟨81050, by norm_num⟩, p := 1035953, hp := Block80896.hp1035953, r := 585292, t := 543244, hrt := by decide, hc1 := Block80896.hc11035953, hpExp := Block80896.hpExp1035953, ht := by decide },
  { original := ⟨81051, by norm_num⟩, p := 1035959, hp := Block80896.hp1035959, r := 934509, t := 982174, hrt := by decide, hc1 := Block80896.hc11035959, hpExp := Block80896.hpExp1035959, ht := by decide },
  { original := ⟨81052, by norm_num⟩, p := 1035959, hp := Block80896.hp1035959, r := 949619, t := 577909, hrt := by decide, hc1 := Block80896.hc11035959, hpExp := Block80896.hpExp1035959, ht := by decide },
  { original := ⟨81053, by norm_num⟩, p := 1035959, hp := Block80896.hp1035959, r := 1017383, t := 511835, hrt := by decide, hc1 := Block80896.hc11035959, hpExp := Block80896.hpExp1035959, ht := by decide },
  { original := ⟨81054, by norm_num⟩, p := 1035977, hp := Block80896.hp1035977, r := 878916, t := 480427, hrt := by decide, hc1 := Block80896.hc11035977, hpExp := Block80896.hpExp1035977, ht := by decide },
  { original := ⟨81055, by norm_num⟩, p := 1036001, hp := Block80896.hp1036001, r := 869052, t := 333692, hrt := by decide, hc1 := Block80896.hc11036001, hpExp := Block80896.hpExp1036001, ht := by decide },
  { original := ⟨81056, by norm_num⟩, p := 1036039, hp := Block80896.hp1036039, r := 672323, t := 482851, hrt := by decide, hc1 := Block80896.hc11036039, hpExp := Block80896.hpExp1036039, ht := by decide },
  { original := ⟨81057, by norm_num⟩, p := 1036067, hp := Block80896.hp1036067, r := 367293, t := 195710, hrt := by decide, hc1 := Block80896.hc11036067, hpExp := Block80896.hpExp1036067, ht := by decide },
  { original := ⟨81058, by norm_num⟩, p := 1036067, hp := Block80896.hp1036067, r := 892690, t := 587035, hrt := by decide, hc1 := Block80896.hc11036067, hpExp := Block80896.hpExp1036067, ht := by decide },
  { original := ⟨81059, by norm_num⟩, p := 1036067, hp := Block80896.hp1036067, r := 955318, t := 253322, hrt := by decide, hc1 := Block80896.hc11036067, hpExp := Block80896.hpExp1036067, ht := by decide },
  { original := ⟨81060, by norm_num⟩, p := 1036073, hp := Block80896.hp1036073, r := 272456, t := 933052, hrt := by decide, hc1 := Block80896.hc11036073, hpExp := Block80896.hpExp1036073, ht := by decide },
  { original := ⟨81061, by norm_num⟩, p := 1036093, hp := Block80896.hp1036093, r := 691656, t := 968472, hrt := by decide, hc1 := Block80896.hc11036093, hpExp := Block80896.hpExp1036093, ht := by decide },
  { original := ⟨81062, by norm_num⟩, p := 1036121, hp := Block80896.hp1036121, r := 61858, t := 470310, hrt := by decide, hc1 := Block80896.hc11036121, hpExp := Block80896.hpExp1036121, ht := by decide },
  { original := ⟨81063, by norm_num⟩, p := 1036129, hp := Block80896.hp1036129, r := 420579, t := 171160, hrt := by decide, hc1 := Block80896.hc11036129, hpExp := Block80896.hpExp1036129, ht := by decide },
  { original := ⟨81064, by norm_num⟩, p := 1036129, hp := Block80896.hp1036129, r := 518163, t := 133414, hrt := by decide, hc1 := Block80896.hc11036129, hpExp := Block80896.hpExp1036129, ht := by decide },
  { original := ⟨81065, by norm_num⟩, p := 1036129, hp := Block80896.hp1036129, r := 963685, t := 731555, hrt := by decide, hc1 := Block80896.hc11036129, hpExp := Block80896.hpExp1036129, ht := by decide },
  { original := ⟨81066, by norm_num⟩, p := 1036183, hp := Block80896.hp1036183, r := 222141, t := 159769, hrt := by decide, hc1 := Block80896.hc11036183, hpExp := Block80896.hpExp1036183, ht := by decide },
  { original := ⟨81067, by norm_num⟩, p := 1036183, hp := Block80896.hp1036183, r := 548593, t := 467665, hrt := by decide, hc1 := Block80896.hc11036183, hpExp := Block80896.hpExp1036183, ht := by decide },
  { original := ⟨81068, by norm_num⟩, p := 1036183, hp := Block80896.hp1036183, r := 1025285, t := 408749, hrt := by decide, hc1 := Block80896.hc11036183, hpExp := Block80896.hpExp1036183, ht := by decide },
  { original := ⟨81069, by norm_num⟩, p := 1036247, hp := Block80896.hp1036247, r := 284153, t := 577939, hrt := by decide, hc1 := Block80896.hc11036247, hpExp := Block80896.hpExp1036247, ht := by decide },
  { original := ⟨81070, by norm_num⟩, p := 1036247, hp := Block80896.hp1036247, r := 504323, t := 166568, hrt := by decide, hc1 := Block80896.hc11036247, hpExp := Block80896.hpExp1036247, ht := by decide },
  { original := ⟨81071, by norm_num⟩, p := 1036247, hp := Block80896.hp1036247, r := 992174, t := 291740, hrt := by decide, hc1 := Block80896.hc11036247, hpExp := Block80896.hpExp1036247, ht := by decide },
  { original := ⟨81072, by norm_num⟩, p := 1036249, hp := Block80896.hp1036249, r := 1029828, t := 772566, hrt := by decide, hc1 := Block80896.hc11036249, hpExp := Block80896.hpExp1036249, ht := by decide },
  { original := ⟨81073, by norm_num⟩, p := 1036253, hp := Block80896.hp1036253, r := 161165, t := 1007038, hrt := by decide, hc1 := Block80896.hc11036253, hpExp := Block80896.hpExp1036253, ht := by decide },
  { original := ⟨81074, by norm_num⟩, p := 1036271, hp := Block80896.hp1036271, r := 228877, t := 469634, hrt := by decide, hc1 := Block80896.hc11036271, hpExp := Block80896.hpExp1036271, ht := by decide },
  { original := ⟨81075, by norm_num⟩, p := 1036297, hp := Block80896.hp1036297, r := 54321, t := 428425, hrt := by decide, hc1 := Block80896.hc11036297, hpExp := Block80896.hpExp1036297, ht := by decide },
  { original := ⟨81076, by norm_num⟩, p := 1036307, hp := Block80896.hp1036307, r := 431560, t := 737048, hrt := by decide, hc1 := Block80896.hc11036307, hpExp := Block80896.hpExp1036307, ht := by decide },
  { original := ⟨81077, by norm_num⟩, p := 1036319, hp := Block80896.hp1036319, r := 171767, t := 748676, hrt := by decide, hc1 := Block80896.hc11036319, hpExp := Block80896.hpExp1036319, ht := by decide },
  { original := ⟨81078, by norm_num⟩, p := 1036319, hp := Block80896.hp1036319, r := 277286, t := 509220, hrt := by decide, hc1 := Block80896.hc11036319, hpExp := Block80896.hpExp1036319, ht := by decide },
  { original := ⟨81079, by norm_num⟩, p := 1036319, hp := Block80896.hp1036319, r := 923953, t := 814742, hrt := by decide, hc1 := Block80896.hc11036319, hpExp := Block80896.hpExp1036319, ht := by decide },
  { original := ⟨81080, by norm_num⟩, p := 1036327, hp := Block80896.hp1036327, r := 448288, t := 130628, hrt := by decide, hc1 := Block80896.hc11036327, hpExp := Block80896.hpExp1036327, ht := by decide },
  { original := ⟨81081, by norm_num⟩, p := 1036331, hp := Block80896.hp1036331, r := 60272, t := 136166, hrt := by decide, hc1 := Block80896.hc11036331, hpExp := Block80896.hpExp1036331, ht := by decide },
  { original := ⟨81082, by norm_num⟩, p := 1036349, hp := Block80896.hp1036349, r := 941322, t := 79015, hrt := by decide, hc1 := Block80896.hc11036349, hpExp := Block80896.hpExp1036349, ht := by decide },
  { original := ⟨81083, by norm_num⟩, p := 1036351, hp := Block80896.hp1036351, r := 652895, t := 323592, hrt := by decide, hc1 := Block80896.hc11036351, hpExp := Block80896.hpExp1036351, ht := by decide },
  { original := ⟨81084, by norm_num⟩, p := 1036363, hp := Block80896.hp1036363, r := 706715, t := 109549, hrt := by decide, hc1 := Block80896.hc11036363, hpExp := Block80896.hpExp1036363, ht := by decide },
  { original := ⟨81085, by norm_num⟩, p := 1036367, hp := Block80896.hp1036367, r := 884545, t := 902419, hrt := by decide, hc1 := Block80896.hc11036367, hpExp := Block80896.hpExp1036367, ht := by decide },
  { original := ⟨81086, by norm_num⟩, p := 1036411, hp := Block80896.hp1036411, r := 28779, t := 360807, hrt := by decide, hc1 := Block80896.hc11036411, hpExp := Block80896.hpExp1036411, ht := by decide },
  { original := ⟨81087, by norm_num⟩, p := 1036411, hp := Block80896.hp1036411, r := 140263, t := 684738, hrt := by decide, hc1 := Block80896.hc11036411, hpExp := Block80896.hpExp1036411, ht := by decide },
  { original := ⟨81088, by norm_num⟩, p := 1036411, hp := Block80896.hp1036411, r := 935478, t := 1027277, hrt := by decide, hc1 := Block80896.hc11036411, hpExp := Block80896.hpExp1036411, ht := by decide },
  { original := ⟨81089, by norm_num⟩, p := 1036459, hp := Block80896.hp1036459, r := 931337, t := 492891, hrt := by decide, hc1 := Block80896.hc11036459, hpExp := Block80896.hpExp1036459, ht := by decide },
  { original := ⟨81090, by norm_num⟩, p := 1036471, hp := Block80896.hp1036471, r := 238291, t := 331373, hrt := by decide, hc1 := Block80896.hc11036471, hpExp := Block80896.hpExp1036471, ht := by decide },
  { original := ⟨81091, by norm_num⟩, p := 1036493, hp := Block80896.hp1036493, r := 741512, t := 10831, hrt := by decide, hc1 := Block80896.hc11036493, hpExp := Block80896.hpExp1036493, ht := by decide },
  { original := ⟨81092, by norm_num⟩, p := 1036499, hp := Block80896.hp1036499, r := 504052, t := 808080, hrt := by decide, hc1 := Block80896.hc11036499, hpExp := Block80896.hpExp1036499, ht := by decide },
  { original := ⟨81093, by norm_num⟩, p := 1036579, hp := Block80896.hp1036579, r := 207272, t := 430181, hrt := by decide, hc1 := Block80896.hc11036579, hpExp := Block80896.hpExp1036579, ht := by decide },
  { original := ⟨81094, by norm_num⟩, p := 1036613, hp := Block80896.hp1036613, r := 166966, t := 886082, hrt := by decide, hc1 := Block80896.hc11036613, hpExp := Block80896.hpExp1036613, ht := by decide },
  { original := ⟨81095, by norm_num⟩, p := 1036613, hp := Block80896.hp1036613, r := 300912, t := 696746, hrt := by decide, hc1 := Block80896.hc11036613, hpExp := Block80896.hpExp1036613, ht := by decide },
  { original := ⟨81096, by norm_num⟩, p := 1036613, hp := Block80896.hp1036613, r := 551575, t := 490398, hrt := by decide, hc1 := Block80896.hc11036613, hpExp := Block80896.hpExp1036613, ht := by decide },
  { original := ⟨81097, by norm_num⟩, p := 1036619, hp := Block80896.hp1036619, r := 178073, t := 588624, hrt := by decide, hc1 := Block80896.hc11036619, hpExp := Block80896.hpExp1036619, ht := by decide },
  { original := ⟨81098, by norm_num⟩, p := 1036619, hp := Block80896.hp1036619, r := 532367, t := 223184, hrt := by decide, hc1 := Block80896.hc11036619, hpExp := Block80896.hpExp1036619, ht := by decide },
  { original := ⟨81099, by norm_num⟩, p := 1036619, hp := Block80896.hp1036619, r := 910280, t := 224811, hrt := by decide, hc1 := Block80896.hc11036619, hpExp := Block80896.hpExp1036619, ht := by decide },
  { original := ⟨81100, by norm_num⟩, p := 1036649, hp := Block80896.hp1036649, r := 419127, t := 63023, hrt := by decide, hc1 := Block80896.hc11036649, hpExp := Block80896.hpExp1036649, ht := by decide },
  { original := ⟨81101, by norm_num⟩, p := 1036667, hp := Block80896.hp1036667, r := 269901, t := 831289, hrt := by decide, hc1 := Block80896.hc11036667, hpExp := Block80896.hpExp1036667, ht := by decide },
  { original := ⟨81102, by norm_num⟩, p := 1036669, hp := Block80896.hp1036669, r := 126968, t := 744236, hrt := by decide, hc1 := Block80896.hc11036669, hpExp := Block80896.hpExp1036669, ht := by decide },
  { original := ⟨81103, by norm_num⟩, p := 1036669, hp := Block80896.hp1036669, r := 292509, t := 839024, hrt := by decide, hc1 := Block80896.hc11036669, hpExp := Block80896.hpExp1036669, ht := by decide },
  { original := ⟨81104, by norm_num⟩, p := 1036669, hp := Block80896.hp1036669, r := 916212, t := 490078, hrt := by decide, hc1 := Block80896.hc11036669, hpExp := Block80896.hpExp1036669, ht := by decide },
  { original := ⟨81105, by norm_num⟩, p := 1036681, hp := Block80896.hp1036681, r := 57528, t := 190622, hrt := by decide, hc1 := Block80896.hc11036681, hpExp := Block80896.hpExp1036681, ht := by decide },
  { original := ⟨81106, by norm_num⟩, p := 1036681, hp := Block80896.hp1036681, r := 598205, t := 585112, hrt := by decide, hc1 := Block80896.hc11036681, hpExp := Block80896.hpExp1036681, ht := by decide },
  { original := ⟨81107, by norm_num⟩, p := 1036681, hp := Block80896.hp1036681, r := 640798, t := 260947, hrt := by decide, hc1 := Block80896.hc11036681, hpExp := Block80896.hpExp1036681, ht := by decide },
  { original := ⟨81108, by norm_num⟩, p := 1036729, hp := Block80896.hp1036729, r := 245475, t := 880295, hrt := by decide, hc1 := Block80896.hc11036729, hpExp := Block80896.hpExp1036729, ht := by decide },
  { original := ⟨81109, by norm_num⟩, p := 1036747, hp := Block80896.hp1036747, r := 332298, t := 814250, hrt := by decide, hc1 := Block80896.hc11036747, hpExp := Block80896.hpExp1036747, ht := by decide },
  { original := ⟨81110, by norm_num⟩, p := 1036747, hp := Block80896.hp1036747, r := 547730, t := 604725, hrt := by decide, hc1 := Block80896.hc11036747, hpExp := Block80896.hpExp1036747, ht := by decide },
  { original := ⟨81111, by norm_num⟩, p := 1036747, hp := Block80896.hp1036747, r := 612634, t := 654519, hrt := by decide, hc1 := Block80896.hc11036747, hpExp := Block80896.hpExp1036747, ht := by decide },
  { original := ⟨81112, by norm_num⟩, p := 1036751, hp := Block80896.hp1036751, r := 279901, t := 361456, hrt := by decide, hc1 := Block80896.hc11036751, hpExp := Block80896.hpExp1036751, ht := by decide },
  { original := ⟨81113, by norm_num⟩, p := 1036757, hp := Block80896.hp1036757, r := 1028800, t := 309394, hrt := by decide, hc1 := Block80896.hc11036757, hpExp := Block80896.hpExp1036757, ht := by decide },
  { original := ⟨81114, by norm_num⟩, p := 1036769, hp := Block80896.hp1036769, r := 962038, t := 666722, hrt := by decide, hc1 := Block80896.hc11036769, hpExp := Block80896.hpExp1036769, ht := by decide },
  { original := ⟨81115, by norm_num⟩, p := 1036787, hp := Block80896.hp1036787, r := 634810, t := 283692, hrt := by decide, hc1 := Block80896.hc11036787, hpExp := Block80896.hpExp1036787, ht := by decide },
  { original := ⟨81116, by norm_num⟩, p := 1036799, hp := Block80896.hp1036799, r := 60379, t := 741665, hrt := by decide, hc1 := Block80896.hc11036799, hpExp := Block80896.hpExp1036799, ht := by decide },
  { original := ⟨81117, by norm_num⟩, p := 1036799, hp := Block80896.hp1036799, r := 139386, t := 133895, hrt := by decide, hc1 := Block80896.hc11036799, hpExp := Block80896.hpExp1036799, ht := by decide },
  { original := ⟨81118, by norm_num⟩, p := 1036799, hp := Block80896.hp1036799, r := 438548, t := 161239, hrt := by decide, hc1 := Block80896.hc11036799, hpExp := Block80896.hpExp1036799, ht := by decide },
  { original := ⟨81119, by norm_num⟩, p := 1036829, hp := Block80896.hp1036829, r := 17800, t := 201491, hrt := by decide, hc1 := Block80896.hc11036829, hpExp := Block80896.hpExp1036829, ht := by decide },
  { original := ⟨81120, by norm_num⟩, p := 1036829, hp := Block80896.hp1036829, r := 98334, t := 825636, hrt := by decide, hc1 := Block80896.hc11036829, hpExp := Block80896.hpExp1036829, ht := by decide },
  { original := ⟨81121, by norm_num⟩, p := 1036829, hp := Block80896.hp1036829, r := 415752, t := 9702, hrt := by decide, hc1 := Block80896.hc11036829, hpExp := Block80896.hpExp1036829, ht := by decide },
  { original := ⟨81122, by norm_num⟩, p := 1036831, hp := Block80896.hp1036831, r := 309467, t := 595805, hrt := by decide, hc1 := Block80896.hc11036831, hpExp := Block80896.hpExp1036831, ht := by decide },
  { original := ⟨81123, by norm_num⟩, p := 1036831, hp := Block80896.hp1036831, r := 437117, t := 363013, hrt := by decide, hc1 := Block80896.hc11036831, hpExp := Block80896.hpExp1036831, ht := by decide },
  { original := ⟨81124, by norm_num⟩, p := 1036831, hp := Block80896.hp1036831, r := 755196, t := 78013, hrt := by decide, hc1 := Block80896.hc11036831, hpExp := Block80896.hpExp1036831, ht := by decide },
  { original := ⟨81125, by norm_num⟩, p := 1036853, hp := Block80896.hp1036853, r := 63997, t := 174468, hrt := by decide, hc1 := Block80896.hc11036853, hpExp := Block80896.hpExp1036853, ht := by decide },
  { original := ⟨81126, by norm_num⟩, p := 1036873, hp := Block80896.hp1036873, r := 716394, t := 492081, hrt := by decide, hc1 := Block80896.hc11036873, hpExp := Block80896.hpExp1036873, ht := by decide },
  { original := ⟨81127, by norm_num⟩, p := 1036877, hp := Block80896.hp1036877, r := 439400, t := 382720, hrt := by decide, hc1 := Block80896.hc11036877, hpExp := Block80896.hpExp1036877, ht := by decide },
  { original := ⟨81128, by norm_num⟩, p := 1036913, hp := Block80896.hp1036913, r := 1022203, t := 363101, hrt := by decide, hc1 := Block80896.hc11036913, hpExp := Block80896.hpExp1036913, ht := by decide },
  { original := ⟨81129, by norm_num⟩, p := 1036921, hp := Block80896.hp1036921, r := 677242, t := 86253, hrt := by decide, hc1 := Block80896.hc11036921, hpExp := Block80896.hpExp1036921, ht := by decide },
  { original := ⟨81130, by norm_num⟩, p := 1036943, hp := Block80896.hp1036943, r := 445627, t := 49812, hrt := by decide, hc1 := Block80896.hc11036943, hpExp := Block80896.hpExp1036943, ht := by decide },
  { original := ⟨81131, by norm_num⟩, p := 1036951, hp := Block80896.hp1036951, r := 428644, t := 95843, hrt := by decide, hc1 := Block80896.hc11036951, hpExp := Block80896.hpExp1036951, ht := by decide },
  { original := ⟨81132, by norm_num⟩, p := 1036951, hp := Block80896.hp1036951, r := 600618, t := 61937, hrt := by decide, hc1 := Block80896.hc11036951, hpExp := Block80896.hpExp1036951, ht := by decide },
  { original := ⟨81133, by norm_num⟩, p := 1036951, hp := Block80896.hp1036951, r := 963063, t := 879171, hrt := by decide, hc1 := Block80896.hc11036951, hpExp := Block80896.hpExp1036951, ht := by decide },
  { original := ⟨81134, by norm_num⟩, p := 1036957, hp := Block80896.hp1036957, r := 95463, t := 711199, hrt := by decide, hc1 := Block80896.hc11036957, hpExp := Block80896.hpExp1036957, ht := by decide },
  { original := ⟨81135, by norm_num⟩, p := 1036979, hp := Block80896.hp1036979, r := 812143, t := 938013, hrt := by decide, hc1 := Block80896.hc11036979, hpExp := Block80896.hpExp1036979, ht := by decide },
  { original := ⟨81136, by norm_num⟩, p := 1036991, hp := Block80896.hp1036991, r := 254188, t := 84134, hrt := by decide, hc1 := Block80896.hc11036991, hpExp := Block80896.hpExp1036991, ht := by decide },
  { original := ⟨81137, by norm_num⟩, p := 1036991, hp := Block80896.hp1036991, r := 310438, t := 142449, hrt := by decide, hc1 := Block80896.hc11036991, hpExp := Block80896.hpExp1036991, ht := by decide },
  { original := ⟨81138, by norm_num⟩, p := 1036991, hp := Block80896.hp1036991, r := 505467, t := 810408, hrt := by decide, hc1 := Block80896.hc11036991, hpExp := Block80896.hpExp1036991, ht := by decide },
  { original := ⟨81139, by norm_num⟩, p := 1037041, hp := Block80896.hp1037041, r := 70777, t := 430135, hrt := by decide, hc1 := Block80896.hc11037041, hpExp := Block80896.hpExp1037041, ht := by decide },
  { original := ⟨81140, by norm_num⟩, p := 1037059, hp := Block80896.hp1037059, r := 729253, t := 691139, hrt := by decide, hc1 := Block80896.hc11037059, hpExp := Block80896.hpExp1037059, ht := by decide },
  { original := ⟨81141, by norm_num⟩, p := 1037087, hp := Block80896.hp1037087, r := 396113, t := 175274, hrt := by decide, hc1 := Block80896.hc11037087, hpExp := Block80896.hpExp1037087, ht := by decide },
  { original := ⟨81142, by norm_num⟩, p := 1037089, hp := Block80896.hp1037089, r := 259035, t := 251137, hrt := by decide, hc1 := Block80896.hc11037089, hpExp := Block80896.hpExp1037089, ht := by decide },
  { original := ⟨81143, by norm_num⟩, p := 1037089, hp := Block80896.hp1037089, r := 626240, t := 690897, hrt := by decide, hc1 := Block80896.hc11037089, hpExp := Block80896.hpExp1037089, ht := by decide },
  { original := ⟨81144, by norm_num⟩, p := 1037089, hp := Block80896.hp1037089, r := 886971, t := 95055, hrt := by decide, hc1 := Block80896.hc11037089, hpExp := Block80896.hpExp1037089, ht := by decide },
  { original := ⟨81145, by norm_num⟩, p := 1037129, hp := Block80896.hp1037129, r := 294816, t := 25712, hrt := by decide, hc1 := Block80896.hc11037129, hpExp := Block80896.hpExp1037129, ht := by decide },
  { original := ⟨81146, by norm_num⟩, p := 1037143, hp := Block80896.hp1037143, r := 287304, t := 576715, hrt := by decide, hc1 := Block80896.hc11037143, hpExp := Block80896.hpExp1037143, ht := by decide },
  { original := ⟨81147, by norm_num⟩, p := 1037233, hp := Block80896.hp1037233, r := 203230, t := 1000640, hrt := by decide, hc1 := Block80896.hc11037233, hpExp := Block80896.hpExp1037233, ht := by decide },
  { original := ⟨81148, by norm_num⟩, p := 1037261, hp := Block80896.hp1037261, r := 799005, t := 675458, hrt := by decide, hc1 := Block80896.hc11037261, hpExp := Block80896.hpExp1037261, ht := by decide },
  { original := ⟨81149, by norm_num⟩, p := 1037273, hp := Block80896.hp1037273, r := 149560, t := 844841, hrt := by decide, hc1 := Block80896.hc11037273, hpExp := Block80896.hpExp1037273, ht := by decide },
  { original := ⟨81150, by norm_num⟩, p := 1037293, hp := Block80896.hp1037293, r := 102520, t := 588193, hrt := by decide, hc1 := Block80896.hc11037293, hpExp := Block80896.hpExp1037293, ht := by decide },
  { original := ⟨81151, by norm_num⟩, p := 1037297, hp := Block80896.hp1037297, r := 398309, t := 621452, hrt := by decide, hc1 := Block80896.hc11037297, hpExp := Block80896.hpExp1037297, ht := by decide },
  { original := ⟨81152, by norm_num⟩, p := 1037327, hp := Block80896.hp1037327, r := 592092, t := 311117, hrt := by decide, hc1 := Block80896.hc11037327, hpExp := Block80896.hpExp1037327, ht := by decide },
  { original := ⟨81153, by norm_num⟩, p := 1037329, hp := Block80896.hp1037329, r := 76843, t := 479233, hrt := by decide, hc1 := Block80896.hc11037329, hpExp := Block80896.hpExp1037329, ht := by decide },
  { original := ⟨81154, by norm_num⟩, p := 1037329, hp := Block80896.hp1037329, r := 230614, t := 74258, hrt := by decide, hc1 := Block80896.hc11037329, hpExp := Block80896.hpExp1037329, ht := by decide },
  { original := ⟨81155, by norm_num⟩, p := 1037329, hp := Block80896.hp1037329, r := 381817, t := 483838, hrt := by decide, hc1 := Block80896.hc11037329, hpExp := Block80896.hpExp1037329, ht := by decide },
  { original := ⟨81156, by norm_num⟩, p := 1037339, hp := Block80896.hp1037339, r := 510518, t := 800241, hrt := by decide, hc1 := Block80896.hc11037339, hpExp := Block80896.hpExp1037339, ht := by decide },
  { original := ⟨81157, by norm_num⟩, p := 1037401, hp := Block80896.hp1037401, r := 938682, t := 1007198, hrt := by decide, hc1 := Block80896.hc11037401, hpExp := Block80896.hpExp1037401, ht := by decide },
  { original := ⟨81158, by norm_num⟩, p := 1037411, hp := Block80896.hp1037411, r := 901459, t := 404570, hrt := by decide, hc1 := Block80896.hc11037411, hpExp := Block80896.hpExp1037411, ht := by decide },
  { original := ⟨81159, by norm_num⟩, p := 1037447, hp := Block80896.hp1037447, r := 205037, t := 101133, hrt := by decide, hc1 := Block80896.hc11037447, hpExp := Block80896.hpExp1037447, ht := by decide },
  { original := ⟨81160, by norm_num⟩, p := 1037447, hp := Block80896.hp1037447, r := 968177, t := 808225, hrt := by decide, hc1 := Block80896.hc11037447, hpExp := Block80896.hpExp1037447, ht := by decide },
  { original := ⟨81161, by norm_num⟩, p := 1037447, hp := Block80896.hp1037447, r := 1021718, t := 128089, hrt := by decide, hc1 := Block80896.hc11037447, hpExp := Block80896.hpExp1037447, ht := by decide },
  { original := ⟨81162, by norm_num⟩, p := 1037471, hp := Block80896.hp1037471, r := 421301, t := 669123, hrt := by decide, hc1 := Block80896.hc11037471, hpExp := Block80896.hpExp1037471, ht := by decide },
  { original := ⟨81163, by norm_num⟩, p := 1037497, hp := Block80896.hp1037497, r := 363943, t := 396554, hrt := by decide, hc1 := Block80896.hc11037497, hpExp := Block80896.hpExp1037497, ht := by decide },
  { original := ⟨81164, by norm_num⟩, p := 1037503, hp := Block80896.hp1037503, r := 740307, t := 577293, hrt := by decide, hc1 := Block80896.hc11037503, hpExp := Block80896.hpExp1037503, ht := by decide },
  { original := ⟨81165, by norm_num⟩, p := 1037537, hp := Block80896.hp1037537, r := 911411, t := 1011548, hrt := by decide, hc1 := Block80896.hc11037537, hpExp := Block80896.hpExp1037537, ht := by decide },
  { original := ⟨81166, by norm_num⟩, p := 1037557, hp := Block80896.hp1037557, r := 422448, t := 413315, hrt := by decide, hc1 := Block80896.hc11037557, hpExp := Block80896.hpExp1037557, ht := by decide },
  { original := ⟨81167, by norm_num⟩, p := 1037563, hp := Block80896.hp1037563, r := 911756, t := 1009230, hrt := by decide, hc1 := Block80896.hc11037563, hpExp := Block80896.hpExp1037563, ht := by decide },
  { original := ⟨81168, by norm_num⟩, p := 1037611, hp := Block80896.hp1037611, r := 927058, t := 475236, hrt := by decide, hc1 := Block80896.hc11037611, hpExp := Block80896.hpExp1037611, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime80896 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert80896 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert80896_original : CertSeq 80896 cert80896 := by intro i; fin_cases i <;> rfl

theorem cert80896_rawRoot (i : Fin 256) : rawEval (cert80896 i).p (cert80896 i).r = 0 := by
  exact cert_rawRoot (cert80896 i)

@[simp] theorem prime80896_absNorm (i : Fin 256) :
    (prime80896 i).asIdeal.absNorm = (cert80896 i).p := by
  simp [prime80896]

@[simp] theorem prime80896_inertiaDeg (i : Fin 256) :
    (prime80896 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime80896]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert80896_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert80896_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime80896_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime80896_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
