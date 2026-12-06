import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block90368
theorem hp1165873 : Nat.Prime 1165873 := by norm_num
theorem hc11165873 : (K28Cubic.c1 : ZMod 1165873) ≠ 0 := by decide
theorem hpExp1165873 : ¬ 1165873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1165873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1165889 : Nat.Prime 1165889 := by norm_num
theorem hc11165889 : (K28Cubic.c1 : ZMod 1165889) ≠ 0 := by decide
theorem hpExp1165889 : ¬ 1165889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1165889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1165903 : Nat.Prime 1165903 := by norm_num
theorem hc11165903 : (K28Cubic.c1 : ZMod 1165903) ≠ 0 := by decide
theorem hpExp1165903 : ¬ 1165903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1165903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1165919 : Nat.Prime 1165919 := by norm_num
theorem hc11165919 : (K28Cubic.c1 : ZMod 1165919) ≠ 0 := by decide
theorem hpExp1165919 : ¬ 1165919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1165919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1165921 : Nat.Prime 1165921 := by norm_num
theorem hc11165921 : (K28Cubic.c1 : ZMod 1165921) ≠ 0 := by decide
theorem hpExp1165921 : ¬ 1165921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1165921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1165933 : Nat.Prime 1165933 := by norm_num
theorem hc11165933 : (K28Cubic.c1 : ZMod 1165933) ≠ 0 := by decide
theorem hpExp1165933 : ¬ 1165933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1165933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1165937 : Nat.Prime 1165937 := by norm_num
theorem hc11165937 : (K28Cubic.c1 : ZMod 1165937) ≠ 0 := by decide
theorem hpExp1165937 : ¬ 1165937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1165937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1165943 : Nat.Prime 1165943 := by norm_num
theorem hc11165943 : (K28Cubic.c1 : ZMod 1165943) ≠ 0 := by decide
theorem hpExp1165943 : ¬ 1165943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1165943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1165949 : Nat.Prime 1165949 := by norm_num
theorem hc11165949 : (K28Cubic.c1 : ZMod 1165949) ≠ 0 := by decide
theorem hpExp1165949 : ¬ 1165949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1165949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1165951 : Nat.Prime 1165951 := by norm_num
theorem hc11165951 : (K28Cubic.c1 : ZMod 1165951) ≠ 0 := by decide
theorem hpExp1165951 : ¬ 1165951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1165951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1166027 : Nat.Prime 1166027 := by norm_num
theorem hc11166027 : (K28Cubic.c1 : ZMod 1166027) ≠ 0 := by decide
theorem hpExp1166027 : ¬ 1166027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1166027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1166057 : Nat.Prime 1166057 := by norm_num
theorem hc11166057 : (K28Cubic.c1 : ZMod 1166057) ≠ 0 := by decide
theorem hpExp1166057 : ¬ 1166057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1166057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1166083 : Nat.Prime 1166083 := by norm_num
theorem hc11166083 : (K28Cubic.c1 : ZMod 1166083) ≠ 0 := by decide
theorem hpExp1166083 : ¬ 1166083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1166083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1166089 : Nat.Prime 1166089 := by norm_num
theorem hc11166089 : (K28Cubic.c1 : ZMod 1166089) ≠ 0 := by decide
theorem hpExp1166089 : ¬ 1166089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1166089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1166093 : Nat.Prime 1166093 := by norm_num
theorem hc11166093 : (K28Cubic.c1 : ZMod 1166093) ≠ 0 := by decide
theorem hpExp1166093 : ¬ 1166093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1166093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1166131 : Nat.Prime 1166131 := by norm_num
theorem hc11166131 : (K28Cubic.c1 : ZMod 1166131) ≠ 0 := by decide
theorem hpExp1166131 : ¬ 1166131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1166131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1166147 : Nat.Prime 1166147 := by norm_num
theorem hc11166147 : (K28Cubic.c1 : ZMod 1166147) ≠ 0 := by decide
theorem hpExp1166147 : ¬ 1166147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1166147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1166153 : Nat.Prime 1166153 := by norm_num
theorem hc11166153 : (K28Cubic.c1 : ZMod 1166153) ≠ 0 := by decide
theorem hpExp1166153 : ¬ 1166153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1166153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1166219 : Nat.Prime 1166219 := by norm_num
theorem hc11166219 : (K28Cubic.c1 : ZMod 1166219) ≠ 0 := by decide
theorem hpExp1166219 : ¬ 1166219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1166219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1166227 : Nat.Prime 1166227 := by norm_num
theorem hc11166227 : (K28Cubic.c1 : ZMod 1166227) ≠ 0 := by decide
theorem hpExp1166227 : ¬ 1166227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1166227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1166287 : Nat.Prime 1166287 := by norm_num
theorem hc11166287 : (K28Cubic.c1 : ZMod 1166287) ≠ 0 := by decide
theorem hpExp1166287 : ¬ 1166287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1166287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1166311 : Nat.Prime 1166311 := by norm_num
theorem hc11166311 : (K28Cubic.c1 : ZMod 1166311) ≠ 0 := by decide
theorem hpExp1166311 : ¬ 1166311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1166311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1166359 : Nat.Prime 1166359 := by norm_num
theorem hc11166359 : (K28Cubic.c1 : ZMod 1166359) ≠ 0 := by decide
theorem hpExp1166359 : ¬ 1166359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1166359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1166393 : Nat.Prime 1166393 := by norm_num
theorem hc11166393 : (K28Cubic.c1 : ZMod 1166393) ≠ 0 := by decide
theorem hpExp1166393 : ¬ 1166393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1166393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1166413 : Nat.Prime 1166413 := by norm_num
theorem hc11166413 : (K28Cubic.c1 : ZMod 1166413) ≠ 0 := by decide
theorem hpExp1166413 : ¬ 1166413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1166413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1166441 : Nat.Prime 1166441 := by norm_num
theorem hc11166441 : (K28Cubic.c1 : ZMod 1166441) ≠ 0 := by decide
theorem hpExp1166441 : ¬ 1166441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1166441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1166453 : Nat.Prime 1166453 := by norm_num
theorem hc11166453 : (K28Cubic.c1 : ZMod 1166453) ≠ 0 := by decide
theorem hpExp1166453 : ¬ 1166453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1166453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1166483 : Nat.Prime 1166483 := by norm_num
theorem hc11166483 : (K28Cubic.c1 : ZMod 1166483) ≠ 0 := by decide
theorem hpExp1166483 : ¬ 1166483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1166483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1166531 : Nat.Prime 1166531 := by norm_num
theorem hc11166531 : (K28Cubic.c1 : ZMod 1166531) ≠ 0 := by decide
theorem hpExp1166531 : ¬ 1166531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1166531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1166563 : Nat.Prime 1166563 := by norm_num
theorem hc11166563 : (K28Cubic.c1 : ZMod 1166563) ≠ 0 := by decide
theorem hpExp1166563 : ¬ 1166563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1166563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1166569 : Nat.Prime 1166569 := by norm_num
theorem hc11166569 : (K28Cubic.c1 : ZMod 1166569) ≠ 0 := by decide
theorem hpExp1166569 : ¬ 1166569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1166569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1166579 : Nat.Prime 1166579 := by norm_num
theorem hc11166579 : (K28Cubic.c1 : ZMod 1166579) ≠ 0 := by decide
theorem hpExp1166579 : ¬ 1166579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1166579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1166617 : Nat.Prime 1166617 := by norm_num
theorem hc11166617 : (K28Cubic.c1 : ZMod 1166617) ≠ 0 := by decide
theorem hpExp1166617 : ¬ 1166617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1166617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1166677 : Nat.Prime 1166677 := by norm_num
theorem hc11166677 : (K28Cubic.c1 : ZMod 1166677) ≠ 0 := by decide
theorem hpExp1166677 : ¬ 1166677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1166677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1166713 : Nat.Prime 1166713 := by norm_num
theorem hc11166713 : (K28Cubic.c1 : ZMod 1166713) ≠ 0 := by decide
theorem hpExp1166713 : ¬ 1166713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1166713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1166723 : Nat.Prime 1166723 := by norm_num
theorem hc11166723 : (K28Cubic.c1 : ZMod 1166723) ≠ 0 := by decide
theorem hpExp1166723 : ¬ 1166723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1166723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1166741 : Nat.Prime 1166741 := by norm_num
theorem hc11166741 : (K28Cubic.c1 : ZMod 1166741) ≠ 0 := by decide
theorem hpExp1166741 : ¬ 1166741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1166741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1166773 : Nat.Prime 1166773 := by norm_num
theorem hc11166773 : (K28Cubic.c1 : ZMod 1166773) ≠ 0 := by decide
theorem hpExp1166773 : ¬ 1166773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1166773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1166779 : Nat.Prime 1166779 := by norm_num
theorem hc11166779 : (K28Cubic.c1 : ZMod 1166779) ≠ 0 := by decide
theorem hpExp1166779 : ¬ 1166779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1166779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1166807 : Nat.Prime 1166807 := by norm_num
theorem hc11166807 : (K28Cubic.c1 : ZMod 1166807) ≠ 0 := by decide
theorem hpExp1166807 : ¬ 1166807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1166807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1166839 : Nat.Prime 1166839 := by norm_num
theorem hc11166839 : (K28Cubic.c1 : ZMod 1166839) ≠ 0 := by decide
theorem hpExp1166839 : ¬ 1166839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1166839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1166857 : Nat.Prime 1166857 := by norm_num
theorem hc11166857 : (K28Cubic.c1 : ZMod 1166857) ≠ 0 := by decide
theorem hpExp1166857 : ¬ 1166857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1166857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1166861 : Nat.Prime 1166861 := by norm_num
theorem hc11166861 : (K28Cubic.c1 : ZMod 1166861) ≠ 0 := by decide
theorem hpExp1166861 : ¬ 1166861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1166861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1166903 : Nat.Prime 1166903 := by norm_num
theorem hc11166903 : (K28Cubic.c1 : ZMod 1166903) ≠ 0 := by decide
theorem hpExp1166903 : ¬ 1166903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1166903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1166927 : Nat.Prime 1166927 := by norm_num
theorem hc11166927 : (K28Cubic.c1 : ZMod 1166927) ≠ 0 := by decide
theorem hpExp1166927 : ¬ 1166927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1166927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1166929 : Nat.Prime 1166929 := by norm_num
theorem hc11166929 : (K28Cubic.c1 : ZMod 1166929) ≠ 0 := by decide
theorem hpExp1166929 : ¬ 1166929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1166929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1166947 : Nat.Prime 1166947 := by norm_num
theorem hc11166947 : (K28Cubic.c1 : ZMod 1166947) ≠ 0 := by decide
theorem hpExp1166947 : ¬ 1166947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1166947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1166953 : Nat.Prime 1166953 := by norm_num
theorem hc11166953 : (K28Cubic.c1 : ZMod 1166953) ≠ 0 := by decide
theorem hpExp1166953 : ¬ 1166953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1166953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1167011 : Nat.Prime 1167011 := by norm_num
theorem hc11167011 : (K28Cubic.c1 : ZMod 1167011) ≠ 0 := by decide
theorem hpExp1167011 : ¬ 1167011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1167011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1167013 : Nat.Prime 1167013 := by norm_num
theorem hc11167013 : (K28Cubic.c1 : ZMod 1167013) ≠ 0 := by decide
theorem hpExp1167013 : ¬ 1167013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1167013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1167053 : Nat.Prime 1167053 := by norm_num
theorem hc11167053 : (K28Cubic.c1 : ZMod 1167053) ≠ 0 := by decide
theorem hpExp1167053 : ¬ 1167053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1167053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1167059 : Nat.Prime 1167059 := by norm_num
theorem hc11167059 : (K28Cubic.c1 : ZMod 1167059) ≠ 0 := by decide
theorem hpExp1167059 : ¬ 1167059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1167059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1167077 : Nat.Prime 1167077 := by norm_num
theorem hc11167077 : (K28Cubic.c1 : ZMod 1167077) ≠ 0 := by decide
theorem hpExp1167077 : ¬ 1167077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1167077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1167139 : Nat.Prime 1167139 := by norm_num
theorem hc11167139 : (K28Cubic.c1 : ZMod 1167139) ≠ 0 := by decide
theorem hpExp1167139 : ¬ 1167139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1167139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1167143 : Nat.Prime 1167143 := by norm_num
theorem hc11167143 : (K28Cubic.c1 : ZMod 1167143) ≠ 0 := by decide
theorem hpExp1167143 : ¬ 1167143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1167143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1167157 : Nat.Prime 1167157 := by norm_num
theorem hc11167157 : (K28Cubic.c1 : ZMod 1167157) ≠ 0 := by decide
theorem hpExp1167157 : ¬ 1167157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1167157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1167167 : Nat.Prime 1167167 := by norm_num
theorem hc11167167 : (K28Cubic.c1 : ZMod 1167167) ≠ 0 := by decide
theorem hpExp1167167 : ¬ 1167167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1167167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1167209 : Nat.Prime 1167209 := by norm_num
theorem hc11167209 : (K28Cubic.c1 : ZMod 1167209) ≠ 0 := by decide
theorem hpExp1167209 : ¬ 1167209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1167209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1167211 : Nat.Prime 1167211 := by norm_num
theorem hc11167211 : (K28Cubic.c1 : ZMod 1167211) ≠ 0 := by decide
theorem hpExp1167211 : ¬ 1167211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1167211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1167233 : Nat.Prime 1167233 := by norm_num
theorem hc11167233 : (K28Cubic.c1 : ZMod 1167233) ≠ 0 := by decide
theorem hpExp1167233 : ¬ 1167233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1167233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1167241 : Nat.Prime 1167241 := by norm_num
theorem hc11167241 : (K28Cubic.c1 : ZMod 1167241) ≠ 0 := by decide
theorem hpExp1167241 : ¬ 1167241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1167241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1167293 : Nat.Prime 1167293 := by norm_num
theorem hc11167293 : (K28Cubic.c1 : ZMod 1167293) ≠ 0 := by decide
theorem hpExp1167293 : ¬ 1167293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1167293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1167307 : Nat.Prime 1167307 := by norm_num
theorem hc11167307 : (K28Cubic.c1 : ZMod 1167307) ≠ 0 := by decide
theorem hpExp1167307 : ¬ 1167307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1167307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1167317 : Nat.Prime 1167317 := by norm_num
theorem hc11167317 : (K28Cubic.c1 : ZMod 1167317) ≠ 0 := by decide
theorem hpExp1167317 : ¬ 1167317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1167317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1167329 : Nat.Prime 1167329 := by norm_num
theorem hc11167329 : (K28Cubic.c1 : ZMod 1167329) ≠ 0 := by decide
theorem hpExp1167329 : ¬ 1167329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1167329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1167347 : Nat.Prime 1167347 := by norm_num
theorem hc11167347 : (K28Cubic.c1 : ZMod 1167347) ≠ 0 := by decide
theorem hpExp1167347 : ¬ 1167347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1167347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1167391 : Nat.Prime 1167391 := by norm_num
theorem hc11167391 : (K28Cubic.c1 : ZMod 1167391) ≠ 0 := by decide
theorem hpExp1167391 : ¬ 1167391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1167391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1167409 : Nat.Prime 1167409 := by norm_num
theorem hc11167409 : (K28Cubic.c1 : ZMod 1167409) ≠ 0 := by decide
theorem hpExp1167409 : ¬ 1167409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1167409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1167421 : Nat.Prime 1167421 := by norm_num
theorem hc11167421 : (K28Cubic.c1 : ZMod 1167421) ≠ 0 := by decide
theorem hpExp1167421 : ¬ 1167421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1167421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1167449 : Nat.Prime 1167449 := by norm_num
theorem hc11167449 : (K28Cubic.c1 : ZMod 1167449) ≠ 0 := by decide
theorem hpExp1167449 : ¬ 1167449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1167449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1167571 : Nat.Prime 1167571 := by norm_num
theorem hc11167571 : (K28Cubic.c1 : ZMod 1167571) ≠ 0 := by decide
theorem hpExp1167571 : ¬ 1167571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1167571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1167581 : Nat.Prime 1167581 := by norm_num
theorem hc11167581 : (K28Cubic.c1 : ZMod 1167581) ≠ 0 := by decide
theorem hpExp1167581 : ¬ 1167581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1167581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1167599 : Nat.Prime 1167599 := by norm_num
theorem hc11167599 : (K28Cubic.c1 : ZMod 1167599) ≠ 0 := by decide
theorem hpExp1167599 : ¬ 1167599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1167599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1167613 : Nat.Prime 1167613 := by norm_num
theorem hc11167613 : (K28Cubic.c1 : ZMod 1167613) ≠ 0 := by decide
theorem hpExp1167613 : ¬ 1167613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1167613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1167637 : Nat.Prime 1167637 := by norm_num
theorem hc11167637 : (K28Cubic.c1 : ZMod 1167637) ≠ 0 := by decide
theorem hpExp1167637 : ¬ 1167637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1167637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1167653 : Nat.Prime 1167653 := by norm_num
theorem hc11167653 : (K28Cubic.c1 : ZMod 1167653) ≠ 0 := by decide
theorem hpExp1167653 : ¬ 1167653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1167653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1167659 : Nat.Prime 1167659 := by norm_num
theorem hc11167659 : (K28Cubic.c1 : ZMod 1167659) ≠ 0 := by decide
theorem hpExp1167659 : ¬ 1167659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1167659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1167667 : Nat.Prime 1167667 := by norm_num
theorem hc11167667 : (K28Cubic.c1 : ZMod 1167667) ≠ 0 := by decide
theorem hpExp1167667 : ¬ 1167667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1167667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1167689 : Nat.Prime 1167689 := by norm_num
theorem hc11167689 : (K28Cubic.c1 : ZMod 1167689) ≠ 0 := by decide
theorem hpExp1167689 : ¬ 1167689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1167689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1167697 : Nat.Prime 1167697 := by norm_num
theorem hc11167697 : (K28Cubic.c1 : ZMod 1167697) ≠ 0 := by decide
theorem hpExp1167697 : ¬ 1167697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1167697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1167701 : Nat.Prime 1167701 := by norm_num
theorem hc11167701 : (K28Cubic.c1 : ZMod 1167701) ≠ 0 := by decide
theorem hpExp1167701 : ¬ 1167701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1167701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1167707 : Nat.Prime 1167707 := by norm_num
theorem hc11167707 : (K28Cubic.c1 : ZMod 1167707) ≠ 0 := by decide
theorem hpExp1167707 : ¬ 1167707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1167707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1167773 : Nat.Prime 1167773 := by norm_num
theorem hc11167773 : (K28Cubic.c1 : ZMod 1167773) ≠ 0 := by decide
theorem hpExp1167773 : ¬ 1167773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1167773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1167791 : Nat.Prime 1167791 := by norm_num
theorem hc11167791 : (K28Cubic.c1 : ZMod 1167791) ≠ 0 := by decide
theorem hpExp1167791 : ¬ 1167791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1167791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1167799 : Nat.Prime 1167799 := by norm_num
theorem hc11167799 : (K28Cubic.c1 : ZMod 1167799) ≠ 0 := by decide
theorem hpExp1167799 : ¬ 1167799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1167799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1167821 : Nat.Prime 1167821 := by norm_num
theorem hc11167821 : (K28Cubic.c1 : ZMod 1167821) ≠ 0 := by decide
theorem hpExp1167821 : ¬ 1167821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1167821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1167823 : Nat.Prime 1167823 := by norm_num
theorem hc11167823 : (K28Cubic.c1 : ZMod 1167823) ≠ 0 := by decide
theorem hpExp1167823 : ¬ 1167823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1167823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1167833 : Nat.Prime 1167833 := by norm_num
theorem hc11167833 : (K28Cubic.c1 : ZMod 1167833) ≠ 0 := by decide
theorem hpExp1167833 : ¬ 1167833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1167833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1167853 : Nat.Prime 1167853 := by norm_num
theorem hc11167853 : (K28Cubic.c1 : ZMod 1167853) ≠ 0 := by decide
theorem hpExp1167853 : ¬ 1167853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1167853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1167913 : Nat.Prime 1167913 := by norm_num
theorem hc11167913 : (K28Cubic.c1 : ZMod 1167913) ≠ 0 := by decide
theorem hpExp1167913 : ¬ 1167913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1167913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1167919 : Nat.Prime 1167919 := by norm_num
theorem hc11167919 : (K28Cubic.c1 : ZMod 1167919) ≠ 0 := by decide
theorem hpExp1167919 : ¬ 1167919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1167919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1167937 : Nat.Prime 1167937 := by norm_num
theorem hc11167937 : (K28Cubic.c1 : ZMod 1167937) ≠ 0 := by decide
theorem hpExp1167937 : ¬ 1167937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1167937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1167953 : Nat.Prime 1167953 := by norm_num
theorem hc11167953 : (K28Cubic.c1 : ZMod 1167953) ≠ 0 := by decide
theorem hpExp1167953 : ¬ 1167953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1167953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1167973 : Nat.Prime 1167973 := by norm_num
theorem hc11167973 : (K28Cubic.c1 : ZMod 1167973) ≠ 0 := by decide
theorem hpExp1167973 : ¬ 1167973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1167973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1168001 : Nat.Prime 1168001 := by norm_num
theorem hc11168001 : (K28Cubic.c1 : ZMod 1168001) ≠ 0 := by decide
theorem hpExp1168001 : ¬ 1168001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1168001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1168007 : Nat.Prime 1168007 := by norm_num
theorem hc11168007 : (K28Cubic.c1 : ZMod 1168007) ≠ 0 := by decide
theorem hpExp1168007 : ¬ 1168007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1168007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1168093 : Nat.Prime 1168093 := by norm_num
theorem hc11168093 : (K28Cubic.c1 : ZMod 1168093) ≠ 0 := by decide
theorem hpExp1168093 : ¬ 1168093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1168093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1168133 : Nat.Prime 1168133 := by norm_num
theorem hc11168133 : (K28Cubic.c1 : ZMod 1168133) ≠ 0 := by decide
theorem hpExp1168133 : ¬ 1168133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1168133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1168169 : Nat.Prime 1168169 := by norm_num
theorem hc11168169 : (K28Cubic.c1 : ZMod 1168169) ≠ 0 := by decide
theorem hpExp1168169 : ¬ 1168169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1168169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1168183 : Nat.Prime 1168183 := by norm_num
theorem hc11168183 : (K28Cubic.c1 : ZMod 1168183) ≠ 0 := by decide
theorem hpExp1168183 : ¬ 1168183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1168183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1168187 : Nat.Prime 1168187 := by norm_num
theorem hc11168187 : (K28Cubic.c1 : ZMod 1168187) ≠ 0 := by decide
theorem hpExp1168187 : ¬ 1168187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1168187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1168241 : Nat.Prime 1168241 := by norm_num
theorem hc11168241 : (K28Cubic.c1 : ZMod 1168241) ≠ 0 := by decide
theorem hpExp1168241 : ¬ 1168241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1168241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1168243 : Nat.Prime 1168243 := by norm_num
theorem hc11168243 : (K28Cubic.c1 : ZMod 1168243) ≠ 0 := by decide
theorem hpExp1168243 : ¬ 1168243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1168243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1168247 : Nat.Prime 1168247 := by norm_num
theorem hc11168247 : (K28Cubic.c1 : ZMod 1168247) ≠ 0 := by decide
theorem hpExp1168247 : ¬ 1168247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1168247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1168249 : Nat.Prime 1168249 := by norm_num
theorem hc11168249 : (K28Cubic.c1 : ZMod 1168249) ≠ 0 := by decide
theorem hpExp1168249 : ¬ 1168249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1168249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1168319 : Nat.Prime 1168319 := by norm_num
theorem hc11168319 : (K28Cubic.c1 : ZMod 1168319) ≠ 0 := by decide
theorem hpExp1168319 : ¬ 1168319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1168319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1168351 : Nat.Prime 1168351 := by norm_num
theorem hc11168351 : (K28Cubic.c1 : ZMod 1168351) ≠ 0 := by decide
theorem hpExp1168351 : ¬ 1168351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1168351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1168361 : Nat.Prime 1168361 := by norm_num
theorem hc11168361 : (K28Cubic.c1 : ZMod 1168361) ≠ 0 := by decide
theorem hpExp1168361 : ¬ 1168361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1168361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1168403 : Nat.Prime 1168403 := by norm_num
theorem hc11168403 : (K28Cubic.c1 : ZMod 1168403) ≠ 0 := by decide
theorem hpExp1168403 : ¬ 1168403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1168403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1168411 : Nat.Prime 1168411 := by norm_num
theorem hc11168411 : (K28Cubic.c1 : ZMod 1168411) ≠ 0 := by decide
theorem hpExp1168411 : ¬ 1168411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1168411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1168451 : Nat.Prime 1168451 := by norm_num
theorem hc11168451 : (K28Cubic.c1 : ZMod 1168451) ≠ 0 := by decide
theorem hpExp1168451 : ¬ 1168451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1168451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1168463 : Nat.Prime 1168463 := by norm_num
theorem hc11168463 : (K28Cubic.c1 : ZMod 1168463) ≠ 0 := by decide
theorem hpExp1168463 : ¬ 1168463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1168463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1168493 : Nat.Prime 1168493 := by norm_num
theorem hc11168493 : (K28Cubic.c1 : ZMod 1168493) ≠ 0 := by decide
theorem hpExp1168493 : ¬ 1168493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1168493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1168501 : Nat.Prime 1168501 := by norm_num
theorem hc11168501 : (K28Cubic.c1 : ZMod 1168501) ≠ 0 := by decide
theorem hpExp1168501 : ¬ 1168501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1168501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1168523 : Nat.Prime 1168523 := by norm_num
theorem hc11168523 : (K28Cubic.c1 : ZMod 1168523) ≠ 0 := by decide
theorem hpExp1168523 : ¬ 1168523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1168523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1168537 : Nat.Prime 1168537 := by norm_num
theorem hc11168537 : (K28Cubic.c1 : ZMod 1168537) ≠ 0 := by decide
theorem hpExp1168537 : ¬ 1168537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1168537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1168553 : Nat.Prime 1168553 := by norm_num
theorem hc11168553 : (K28Cubic.c1 : ZMod 1168553) ≠ 0 := by decide
theorem hpExp1168553 : ¬ 1168553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1168553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1168619 : Nat.Prime 1168619 := by norm_num
theorem hc11168619 : (K28Cubic.c1 : ZMod 1168619) ≠ 0 := by decide
theorem hpExp1168619 : ¬ 1168619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1168619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1168639 : Nat.Prime 1168639 := by norm_num
theorem hc11168639 : (K28Cubic.c1 : ZMod 1168639) ≠ 0 := by decide
theorem hpExp1168639 : ¬ 1168639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1168639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1168711 : Nat.Prime 1168711 := by norm_num
theorem hc11168711 : (K28Cubic.c1 : ZMod 1168711) ≠ 0 := by decide
theorem hpExp1168711 : ¬ 1168711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1168711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1168771 : Nat.Prime 1168771 := by norm_num
theorem hc11168771 : (K28Cubic.c1 : ZMod 1168771) ≠ 0 := by decide
theorem hpExp1168771 : ¬ 1168771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1168771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1168829 : Nat.Prime 1168829 := by norm_num
theorem hc11168829 : (K28Cubic.c1 : ZMod 1168829) ≠ 0 := by decide
theorem hpExp1168829 : ¬ 1168829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1168829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1168831 : Nat.Prime 1168831 := by norm_num
theorem hc11168831 : (K28Cubic.c1 : ZMod 1168831) ≠ 0 := by decide
theorem hpExp1168831 : ¬ 1168831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1168831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1168877 : Nat.Prime 1168877 := by norm_num
theorem hc11168877 : (K28Cubic.c1 : ZMod 1168877) ≠ 0 := by decide
theorem hpExp1168877 : ¬ 1168877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1168877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1168879 : Nat.Prime 1168879 := by norm_num
theorem hc11168879 : (K28Cubic.c1 : ZMod 1168879) ≠ 0 := by decide
theorem hpExp1168879 : ¬ 1168879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1168879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1168897 : Nat.Prime 1168897 := by norm_num
theorem hc11168897 : (K28Cubic.c1 : ZMod 1168897) ≠ 0 := by decide
theorem hpExp1168897 : ¬ 1168897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1168897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1168919 : Nat.Prime 1168919 := by norm_num
theorem hc11168919 : (K28Cubic.c1 : ZMod 1168919) ≠ 0 := by decide
theorem hpExp1168919 : ¬ 1168919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1168919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1168927 : Nat.Prime 1168927 := by norm_num
theorem hc11168927 : (K28Cubic.c1 : ZMod 1168927) ≠ 0 := by decide
theorem hpExp1168927 : ¬ 1168927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1168927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1168931 : Nat.Prime 1168931 := by norm_num
theorem hc11168931 : (K28Cubic.c1 : ZMod 1168931) ≠ 0 := by decide
theorem hpExp1168931 : ¬ 1168931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1168931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1168933 : Nat.Prime 1168933 := by norm_num
theorem hc11168933 : (K28Cubic.c1 : ZMod 1168933) ≠ 0 := by decide
theorem hpExp1168933 : ¬ 1168933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1168933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1168957 : Nat.Prime 1168957 := by norm_num
theorem hc11168957 : (K28Cubic.c1 : ZMod 1168957) ≠ 0 := by decide
theorem hpExp1168957 : ¬ 1168957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1168957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1168969 : Nat.Prime 1168969 := by norm_num
theorem hc11168969 : (K28Cubic.c1 : ZMod 1168969) ≠ 0 := by decide
theorem hpExp1168969 : ¬ 1168969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1168969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1168987 : Nat.Prime 1168987 := by norm_num
theorem hc11168987 : (K28Cubic.c1 : ZMod 1168987) ≠ 0 := by decide
theorem hpExp1168987 : ¬ 1168987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1168987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1168997 : Nat.Prime 1168997 := by norm_num
theorem hc11168997 : (K28Cubic.c1 : ZMod 1168997) ≠ 0 := by decide
theorem hpExp1168997 : ¬ 1168997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1168997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1169011 : Nat.Prime 1169011 := by norm_num
theorem hc11169011 : (K28Cubic.c1 : ZMod 1169011) ≠ 0 := by decide
theorem hpExp1169011 : ¬ 1169011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1169011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1169023 : Nat.Prime 1169023 := by norm_num
theorem hc11169023 : (K28Cubic.c1 : ZMod 1169023) ≠ 0 := by decide
theorem hpExp1169023 : ¬ 1169023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1169023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1169029 : Nat.Prime 1169029 := by norm_num
theorem hc11169029 : (K28Cubic.c1 : ZMod 1169029) ≠ 0 := by decide
theorem hpExp1169029 : ¬ 1169029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1169029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1169081 : Nat.Prime 1169081 := by norm_num
theorem hc11169081 : (K28Cubic.c1 : ZMod 1169081) ≠ 0 := by decide
theorem hpExp1169081 : ¬ 1169081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1169081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1169131 : Nat.Prime 1169131 := by norm_num
theorem hc11169131 : (K28Cubic.c1 : ZMod 1169131) ≠ 0 := by decide
theorem hpExp1169131 : ¬ 1169131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1169131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1169137 : Nat.Prime 1169137 := by norm_num
theorem hc11169137 : (K28Cubic.c1 : ZMod 1169137) ≠ 0 := by decide
theorem hpExp1169137 : ¬ 1169137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1169137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1169171 : Nat.Prime 1169171 := by norm_num
theorem hc11169171 : (K28Cubic.c1 : ZMod 1169171) ≠ 0 := by decide
theorem hpExp1169171 : ¬ 1169171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1169171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1169183 : Nat.Prime 1169183 := by norm_num
theorem hc11169183 : (K28Cubic.c1 : ZMod 1169183) ≠ 0 := by decide
theorem hpExp1169183 : ¬ 1169183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1169183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1169191 : Nat.Prime 1169191 := by norm_num
theorem hc11169191 : (K28Cubic.c1 : ZMod 1169191) ≠ 0 := by decide
theorem hpExp1169191 : ¬ 1169191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1169191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1169261 : Nat.Prime 1169261 := by norm_num
theorem hc11169261 : (K28Cubic.c1 : ZMod 1169261) ≠ 0 := by decide
theorem hpExp1169261 : ¬ 1169261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1169261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1169269 : Nat.Prime 1169269 := by norm_num
theorem hc11169269 : (K28Cubic.c1 : ZMod 1169269) ≠ 0 := by decide
theorem hpExp1169269 : ¬ 1169269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1169269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1169281 : Nat.Prime 1169281 := by norm_num
theorem hc11169281 : (K28Cubic.c1 : ZMod 1169281) ≠ 0 := by decide
theorem hpExp1169281 : ¬ 1169281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1169281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1169293 : Nat.Prime 1169293 := by norm_num
theorem hc11169293 : (K28Cubic.c1 : ZMod 1169293) ≠ 0 := by decide
theorem hpExp1169293 : ¬ 1169293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1169293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1169347 : Nat.Prime 1169347 := by norm_num
theorem hc11169347 : (K28Cubic.c1 : ZMod 1169347) ≠ 0 := by decide
theorem hpExp1169347 : ¬ 1169347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1169347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1169353 : Nat.Prime 1169353 := by norm_num
theorem hc11169353 : (K28Cubic.c1 : ZMod 1169353) ≠ 0 := by decide
theorem hpExp1169353 : ¬ 1169353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1169353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1169381 : Nat.Prime 1169381 := by norm_num
theorem hc11169381 : (K28Cubic.c1 : ZMod 1169381) ≠ 0 := by decide
theorem hpExp1169381 : ¬ 1169381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1169381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1169417 : Nat.Prime 1169417 := by norm_num
theorem hc11169417 : (K28Cubic.c1 : ZMod 1169417) ≠ 0 := by decide
theorem hpExp1169417 : ¬ 1169417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1169417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1169419 : Nat.Prime 1169419 := by norm_num
theorem hc11169419 : (K28Cubic.c1 : ZMod 1169419) ≠ 0 := by decide
theorem hpExp1169419 : ¬ 1169419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1169419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1169449 : Nat.Prime 1169449 := by norm_num
theorem hc11169449 : (K28Cubic.c1 : ZMod 1169449) ≠ 0 := by decide
theorem hpExp1169449 : ¬ 1169449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1169449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1169453 : Nat.Prime 1169453 := by norm_num
theorem hc11169453 : (K28Cubic.c1 : ZMod 1169453) ≠ 0 := by decide
theorem hpExp1169453 : ¬ 1169453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1169453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1169473 : Nat.Prime 1169473 := by norm_num
theorem hc11169473 : (K28Cubic.c1 : ZMod 1169473) ≠ 0 := by decide
theorem hpExp1169473 : ¬ 1169473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1169473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1169477 : Nat.Prime 1169477 := by norm_num
theorem hc11169477 : (K28Cubic.c1 : ZMod 1169477) ≠ 0 := by decide
theorem hpExp1169477 : ¬ 1169477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1169477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1169521 : Nat.Prime 1169521 := by norm_num
theorem hc11169521 : (K28Cubic.c1 : ZMod 1169521) ≠ 0 := by decide
theorem hpExp1169521 : ¬ 1169521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1169521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1169563 : Nat.Prime 1169563 := by norm_num
theorem hc11169563 : (K28Cubic.c1 : ZMod 1169563) ≠ 0 := by decide
theorem hpExp1169563 : ¬ 1169563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1169563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1169587 : Nat.Prime 1169587 := by norm_num
theorem hc11169587 : (K28Cubic.c1 : ZMod 1169587) ≠ 0 := by decide
theorem hpExp1169587 : ¬ 1169587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1169587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1169591 : Nat.Prime 1169591 := by norm_num
theorem hc11169591 : (K28Cubic.c1 : ZMod 1169591) ≠ 0 := by decide
theorem hpExp1169591 : ¬ 1169591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1169591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1169603 : Nat.Prime 1169603 := by norm_num
theorem hc11169603 : (K28Cubic.c1 : ZMod 1169603) ≠ 0 := by decide
theorem hpExp1169603 : ¬ 1169603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1169603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1169627 : Nat.Prime 1169627 := by norm_num
theorem hc11169627 : (K28Cubic.c1 : ZMod 1169627) ≠ 0 := by decide
theorem hpExp1169627 : ¬ 1169627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1169627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1169633 : Nat.Prime 1169633 := by norm_num
theorem hc11169633 : (K28Cubic.c1 : ZMod 1169633) ≠ 0 := by decide
theorem hpExp1169633 : ¬ 1169633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1169633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1169647 : Nat.Prime 1169647 := by norm_num
theorem hc11169647 : (K28Cubic.c1 : ZMod 1169647) ≠ 0 := by decide
theorem hpExp1169647 : ¬ 1169647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1169647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1169669 : Nat.Prime 1169669 := by norm_num
theorem hc11169669 : (K28Cubic.c1 : ZMod 1169669) ≠ 0 := by decide
theorem hpExp1169669 : ¬ 1169669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1169669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1169677 : Nat.Prime 1169677 := by norm_num
theorem hc11169677 : (K28Cubic.c1 : ZMod 1169677) ≠ 0 := by decide
theorem hpExp1169677 : ¬ 1169677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1169677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1169687 : Nat.Prime 1169687 := by norm_num
theorem hc11169687 : (K28Cubic.c1 : ZMod 1169687) ≠ 0 := by decide
theorem hpExp1169687 : ¬ 1169687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1169687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1169713 : Nat.Prime 1169713 := by norm_num
theorem hc11169713 : (K28Cubic.c1 : ZMod 1169713) ≠ 0 := by decide
theorem hpExp1169713 : ¬ 1169713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1169713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1169747 : Nat.Prime 1169747 := by norm_num
theorem hc11169747 : (K28Cubic.c1 : ZMod 1169747) ≠ 0 := by decide
theorem hpExp1169747 : ¬ 1169747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1169747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1169761 : Nat.Prime 1169761 := by norm_num
theorem hc11169761 : (K28Cubic.c1 : ZMod 1169761) ≠ 0 := by decide
theorem hpExp1169761 : ¬ 1169761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1169761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1169789 : Nat.Prime 1169789 := by norm_num
theorem hc11169789 : (K28Cubic.c1 : ZMod 1169789) ≠ 0 := by decide
theorem hpExp1169789 : ¬ 1169789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1169789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1169873 : Nat.Prime 1169873 := by norm_num
theorem hc11169873 : (K28Cubic.c1 : ZMod 1169873) ≠ 0 := by decide
theorem hpExp1169873 : ¬ 1169873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1169873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1169933 : Nat.Prime 1169933 := by norm_num
theorem hc11169933 : (K28Cubic.c1 : ZMod 1169933) ≠ 0 := by decide
theorem hpExp1169933 : ¬ 1169933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1169933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1170007 : Nat.Prime 1170007 := by norm_num
theorem hc11170007 : (K28Cubic.c1 : ZMod 1170007) ≠ 0 := by decide
theorem hpExp1170007 : ¬ 1170007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1170007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1170011 : Nat.Prime 1170011 := by norm_num
theorem hc11170011 : (K28Cubic.c1 : ZMod 1170011) ≠ 0 := by decide
theorem hpExp1170011 : ¬ 1170011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1170011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1170019 : Nat.Prime 1170019 := by norm_num
theorem hc11170019 : (K28Cubic.c1 : ZMod 1170019) ≠ 0 := by decide
theorem hpExp1170019 : ¬ 1170019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1170019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1170023 : Nat.Prime 1170023 := by norm_num
theorem hc11170023 : (K28Cubic.c1 : ZMod 1170023) ≠ 0 := by decide
theorem hpExp1170023 : ¬ 1170023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1170023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1170049 : Nat.Prime 1170049 := by norm_num
theorem hc11170049 : (K28Cubic.c1 : ZMod 1170049) ≠ 0 := by decide
theorem hpExp1170049 : ¬ 1170049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1170049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1170061 : Nat.Prime 1170061 := by norm_num
theorem hc11170061 : (K28Cubic.c1 : ZMod 1170061) ≠ 0 := by decide
theorem hpExp1170061 : ¬ 1170061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1170061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1170067 : Nat.Prime 1170067 := by norm_num
theorem hc11170067 : (K28Cubic.c1 : ZMod 1170067) ≠ 0 := by decide
theorem hpExp1170067 : ¬ 1170067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1170067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1170107 : Nat.Prime 1170107 := by norm_num
theorem hc11170107 : (K28Cubic.c1 : ZMod 1170107) ≠ 0 := by decide
theorem hpExp1170107 : ¬ 1170107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1170107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1170137 : Nat.Prime 1170137 := by norm_num
theorem hc11170137 : (K28Cubic.c1 : ZMod 1170137) ≠ 0 := by decide
theorem hpExp1170137 : ¬ 1170137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1170137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1170139 : Nat.Prime 1170139 := by norm_num
theorem hc11170139 : (K28Cubic.c1 : ZMod 1170139) ≠ 0 := by decide
theorem hpExp1170139 : ¬ 1170139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1170139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1170167 : Nat.Prime 1170167 := by norm_num
theorem hc11170167 : (K28Cubic.c1 : ZMod 1170167) ≠ 0 := by decide
theorem hpExp1170167 : ¬ 1170167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1170167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block90368

/-- Raw-root certificates 90368 through 90623; original columns are stored explicitly. -/
def cert90368 : Fin 256 → RootCert := ![
  { original := ⟨90385, by norm_num⟩, p := 1165873, hp := Block90368.hp1165873, r := 1098292, t := 283249, hrt := by decide, hc1 := Block90368.hc11165873, hpExp := Block90368.hpExp1165873, ht := by decide },
  { original := ⟨90386, by norm_num⟩, p := 1165889, hp := Block90368.hp1165889, r := 48641, t := 627569, hrt := by decide, hc1 := Block90368.hc11165889, hpExp := Block90368.hpExp1165889, ht := by decide },
  { original := ⟨90387, by norm_num⟩, p := 1165903, hp := Block90368.hp1165903, r := 892677, t := 959946, hrt := by decide, hc1 := Block90368.hc11165903, hpExp := Block90368.hpExp1165903, ht := by decide },
  { original := ⟨90388, by norm_num⟩, p := 1165919, hp := Block90368.hp1165919, r := 490623, t := 550258, hrt := by decide, hc1 := Block90368.hc11165919, hpExp := Block90368.hpExp1165919, ht := by decide },
  { original := ⟨90389, by norm_num⟩, p := 1165919, hp := Block90368.hp1165919, r := 540688, t := 101972, hrt := by decide, hc1 := Block90368.hc11165919, hpExp := Block90368.hpExp1165919, ht := by decide },
  { original := ⟨90390, by norm_num⟩, p := 1165919, hp := Block90368.hp1165919, r := 918152, t := 513689, hrt := by decide, hc1 := Block90368.hc11165919, hpExp := Block90368.hpExp1165919, ht := by decide },
  { original := ⟨90391, by norm_num⟩, p := 1165921, hp := Block90368.hp1165921, r := 475913, t := 814482, hrt := by decide, hc1 := Block90368.hc11165921, hpExp := Block90368.hpExp1165921, ht := by decide },
  { original := ⟨90392, by norm_num⟩, p := 1165933, hp := Block90368.hp1165933, r := 302773, t := 100305, hrt := by decide, hc1 := Block90368.hc11165933, hpExp := Block90368.hpExp1165933, ht := by decide },
  { original := ⟨90393, by norm_num⟩, p := 1165937, hp := Block90368.hp1165937, r := 558719, t := 1047652, hrt := by decide, hc1 := Block90368.hc11165937, hpExp := Block90368.hpExp1165937, ht := by decide },
  { original := ⟨90394, by norm_num⟩, p := 1165943, hp := Block90368.hp1165943, r := 984067, t := 578136, hrt := by decide, hc1 := Block90368.hc11165943, hpExp := Block90368.hpExp1165943, ht := by decide },
  { original := ⟨90395, by norm_num⟩, p := 1165949, hp := Block90368.hp1165949, r := 63220, t := 969297, hrt := by decide, hc1 := Block90368.hc11165949, hpExp := Block90368.hpExp1165949, ht := by decide },
  { original := ⟨90396, by norm_num⟩, p := 1165949, hp := Block90368.hp1165949, r := 309996, t := 706410, hrt := by decide, hc1 := Block90368.hc11165949, hpExp := Block90368.hpExp1165949, ht := by decide },
  { original := ⟨90397, by norm_num⟩, p := 1165949, hp := Block90368.hp1165949, r := 473738, t := 656191, hrt := by decide, hc1 := Block90368.hc11165949, hpExp := Block90368.hpExp1165949, ht := by decide },
  { original := ⟨90398, by norm_num⟩, p := 1165951, hp := Block90368.hp1165951, r := 31857, t := 754451, hrt := by decide, hc1 := Block90368.hc11165951, hpExp := Block90368.hpExp1165951, ht := by decide },
  { original := ⟨90399, by norm_num⟩, p := 1165951, hp := Block90368.hp1165951, r := 485607, t := 495434, hrt := by decide, hc1 := Block90368.hc11165951, hpExp := Block90368.hpExp1165951, ht := by decide },
  { original := ⟨90400, by norm_num⟩, p := 1165951, hp := Block90368.hp1165951, r := 1055801, t := 1082017, hrt := by decide, hc1 := Block90368.hc11165951, hpExp := Block90368.hpExp1165951, ht := by decide },
  { original := ⟨90401, by norm_num⟩, p := 1166027, hp := Block90368.hp1166027, r := 544887, t := 559909, hrt := by decide, hc1 := Block90368.hc11166027, hpExp := Block90368.hpExp1166027, ht := by decide },
  { original := ⟨90402, by norm_num⟩, p := 1166057, hp := Block90368.hp1166057, r := 1067040, t := 147783, hrt := by decide, hc1 := Block90368.hc11166057, hpExp := Block90368.hpExp1166057, ht := by decide },
  { original := ⟨90403, by norm_num⟩, p := 1166083, hp := Block90368.hp1166083, r := 736553, t := 529498, hrt := by decide, hc1 := Block90368.hc11166083, hpExp := Block90368.hpExp1166083, ht := by decide },
  { original := ⟨90404, by norm_num⟩, p := 1166089, hp := Block90368.hp1166089, r := 273998, t := 311141, hrt := by decide, hc1 := Block90368.hc11166089, hpExp := Block90368.hpExp1166089, ht := by decide },
  { original := ⟨90405, by norm_num⟩, p := 1166093, hp := Block90368.hp1166093, r := 254430, t := 1072087, hrt := by decide, hc1 := Block90368.hc11166093, hpExp := Block90368.hpExp1166093, ht := by decide },
  { original := ⟨90406, by norm_num⟩, p := 1166131, hp := Block90368.hp1166131, r := 416309, t := 742730, hrt := by decide, hc1 := Block90368.hc11166131, hpExp := Block90368.hpExp1166131, ht := by decide },
  { original := ⟨90407, by norm_num⟩, p := 1166147, hp := Block90368.hp1166147, r := 371588, t := 855394, hrt := by decide, hc1 := Block90368.hc11166147, hpExp := Block90368.hpExp1166147, ht := by decide },
  { original := ⟨90408, by norm_num⟩, p := 1166153, hp := Block90368.hp1166153, r := 810078, t := 1020151, hrt := by decide, hc1 := Block90368.hc11166153, hpExp := Block90368.hpExp1166153, ht := by decide },
  { original := ⟨90409, by norm_num⟩, p := 1166219, hp := Block90368.hp1166219, r := 595329, t := 1097754, hrt := by decide, hc1 := Block90368.hc11166219, hpExp := Block90368.hpExp1166219, ht := by decide },
  { original := ⟨90410, by norm_num⟩, p := 1166227, hp := Block90368.hp1166227, r := 319076, t := 325498, hrt := by decide, hc1 := Block90368.hc11166227, hpExp := Block90368.hpExp1166227, ht := by decide },
  { original := ⟨90411, by norm_num⟩, p := 1166227, hp := Block90368.hp1166227, r := 513966, t := 524810, hrt := by decide, hc1 := Block90368.hc11166227, hpExp := Block90368.hpExp1166227, ht := by decide },
  { original := ⟨90412, by norm_num⟩, p := 1166227, hp := Block90368.hp1166227, r := 662529, t := 315919, hrt := by decide, hc1 := Block90368.hc11166227, hpExp := Block90368.hpExp1166227, ht := by decide },
  { original := ⟨90413, by norm_num⟩, p := 1166287, hp := Block90368.hp1166287, r := 431517, t := 393914, hrt := by decide, hc1 := Block90368.hc11166287, hpExp := Block90368.hpExp1166287, ht := by decide },
  { original := ⟨90414, by norm_num⟩, p := 1166311, hp := Block90368.hp1166311, r := 613275, t := 1124965, hrt := by decide, hc1 := Block90368.hc11166311, hpExp := Block90368.hpExp1166311, ht := by decide },
  { original := ⟨90415, by norm_num⟩, p := 1166359, hp := Block90368.hp1166359, r := 786272, t := 449527, hrt := by decide, hc1 := Block90368.hc11166359, hpExp := Block90368.hpExp1166359, ht := by decide },
  { original := ⟨90416, by norm_num⟩, p := 1166393, hp := Block90368.hp1166393, r := 594953, t := 704413, hrt := by decide, hc1 := Block90368.hc11166393, hpExp := Block90368.hpExp1166393, ht := by decide },
  { original := ⟨90417, by norm_num⟩, p := 1166393, hp := Block90368.hp1166393, r := 907428, t := 899076, hrt := by decide, hc1 := Block90368.hc11166393, hpExp := Block90368.hpExp1166393, ht := by decide },
  { original := ⟨90418, by norm_num⟩, p := 1166393, hp := Block90368.hp1166393, r := 1153001, t := 729297, hrt := by decide, hc1 := Block90368.hc11166393, hpExp := Block90368.hpExp1166393, ht := by decide },
  { original := ⟨90419, by norm_num⟩, p := 1166413, hp := Block90368.hp1166413, r := 149715, t := 234585, hrt := by decide, hc1 := Block90368.hc11166413, hpExp := Block90368.hpExp1166413, ht := by decide },
  { original := ⟨90420, by norm_num⟩, p := 1166413, hp := Block90368.hp1166413, r := 362706, t := 1156954, hrt := by decide, hc1 := Block90368.hc11166413, hpExp := Block90368.hpExp1166413, ht := by decide },
  { original := ⟨90421, by norm_num⟩, p := 1166413, hp := Block90368.hp1166413, r := 587193, t := 941287, hrt := by decide, hc1 := Block90368.hc11166413, hpExp := Block90368.hpExp1166413, ht := by decide },
  { original := ⟨90422, by norm_num⟩, p := 1166441, hp := Block90368.hp1166441, r := 508356, t := 226762, hrt := by decide, hc1 := Block90368.hc11166441, hpExp := Block90368.hpExp1166441, ht := by decide },
  { original := ⟨90423, by norm_num⟩, p := 1166453, hp := Block90368.hp1166453, r := 913085, t := 671733, hrt := by decide, hc1 := Block90368.hc11166453, hpExp := Block90368.hpExp1166453, ht := by decide },
  { original := ⟨90424, by norm_num⟩, p := 1166483, hp := Block90368.hp1166483, r := 1003652, t := 1128441, hrt := by decide, hc1 := Block90368.hc11166483, hpExp := Block90368.hpExp1166483, ht := by decide },
  { original := ⟨90425, by norm_num⟩, p := 1166531, hp := Block90368.hp1166531, r := 74328, t := 714519, hrt := by decide, hc1 := Block90368.hc11166531, hpExp := Block90368.hpExp1166531, ht := by decide },
  { original := ⟨90426, by norm_num⟩, p := 1166563, hp := Block90368.hp1166563, r := 466725, t := 379296, hrt := by decide, hc1 := Block90368.hc11166563, hpExp := Block90368.hpExp1166563, ht := by decide },
  { original := ⟨90427, by norm_num⟩, p := 1166569, hp := Block90368.hp1166569, r := 209592, t := 971858, hrt := by decide, hc1 := Block90368.hc11166569, hpExp := Block90368.hpExp1166569, ht := by decide },
  { original := ⟨90428, by norm_num⟩, p := 1166579, hp := Block90368.hp1166579, r := 270406, t := 277735, hrt := by decide, hc1 := Block90368.hc11166579, hpExp := Block90368.hpExp1166579, ht := by decide },
  { original := ⟨90429, by norm_num⟩, p := 1166579, hp := Block90368.hp1166579, r := 329108, t := 175106, hrt := by decide, hc1 := Block90368.hc11166579, hpExp := Block90368.hpExp1166579, ht := by decide },
  { original := ⟨90430, by norm_num⟩, p := 1166579, hp := Block90368.hp1166579, r := 1075839, t := 713738, hrt := by decide, hc1 := Block90368.hc11166579, hpExp := Block90368.hpExp1166579, ht := by decide },
  { original := ⟨90431, by norm_num⟩, p := 1166617, hp := Block90368.hp1166617, r := 537016, t := 891883, hrt := by decide, hc1 := Block90368.hc11166617, hpExp := Block90368.hpExp1166617, ht := by decide },
  { original := ⟨90432, by norm_num⟩, p := 1166677, hp := Block90368.hp1166677, r := 121166, t := 970812, hrt := by decide, hc1 := Block90368.hc11166677, hpExp := Block90368.hpExp1166677, ht := by decide },
  { original := ⟨90433, by norm_num⟩, p := 1166713, hp := Block90368.hp1166713, r := 1123029, t := 982201, hrt := by decide, hc1 := Block90368.hc11166713, hpExp := Block90368.hpExp1166713, ht := by decide },
  { original := ⟨90434, by norm_num⟩, p := 1166723, hp := Block90368.hp1166723, r := 221935, t := 537429, hrt := by decide, hc1 := Block90368.hc11166723, hpExp := Block90368.hpExp1166723, ht := by decide },
  { original := ⟨90435, by norm_num⟩, p := 1166741, hp := Block90368.hp1166741, r := 294832, t := 290769, hrt := by decide, hc1 := Block90368.hc11166741, hpExp := Block90368.hpExp1166741, ht := by decide },
  { original := ⟨90436, by norm_num⟩, p := 1166773, hp := Block90368.hp1166773, r := 47944, t := 588144, hrt := by decide, hc1 := Block90368.hc11166773, hpExp := Block90368.hpExp1166773, ht := by decide },
  { original := ⟨90437, by norm_num⟩, p := 1166779, hp := Block90368.hp1166779, r := 325664, t := 727474, hrt := by decide, hc1 := Block90368.hc11166779, hpExp := Block90368.hpExp1166779, ht := by decide },
  { original := ⟨90438, by norm_num⟩, p := 1166807, hp := Block90368.hp1166807, r := 1106195, t := 651059, hrt := by decide, hc1 := Block90368.hc11166807, hpExp := Block90368.hpExp1166807, ht := by decide },
  { original := ⟨90439, by norm_num⟩, p := 1166839, hp := Block90368.hp1166839, r := 820068, t := 579479, hrt := by decide, hc1 := Block90368.hc11166839, hpExp := Block90368.hpExp1166839, ht := by decide },
  { original := ⟨90440, by norm_num⟩, p := 1166857, hp := Block90368.hp1166857, r := 258330, t := 703085, hrt := by decide, hc1 := Block90368.hc11166857, hpExp := Block90368.hpExp1166857, ht := by decide },
  { original := ⟨90441, by norm_num⟩, p := 1166861, hp := Block90368.hp1166861, r := 852477, t := 386556, hrt := by decide, hc1 := Block90368.hc11166861, hpExp := Block90368.hpExp1166861, ht := by decide },
  { original := ⟨90442, by norm_num⟩, p := 1166903, hp := Block90368.hp1166903, r := 666040, t := 532868, hrt := by decide, hc1 := Block90368.hc11166903, hpExp := Block90368.hpExp1166903, ht := by decide },
  { original := ⟨90443, by norm_num⟩, p := 1166927, hp := Block90368.hp1166927, r := 101498, t := 215001, hrt := by decide, hc1 := Block90368.hc11166927, hpExp := Block90368.hpExp1166927, ht := by decide },
  { original := ⟨90444, by norm_num⟩, p := 1166927, hp := Block90368.hp1166927, r := 283616, t := 78757, hrt := by decide, hc1 := Block90368.hc11166927, hpExp := Block90368.hpExp1166927, ht := by decide },
  { original := ⟨90445, by norm_num⟩, p := 1166927, hp := Block90368.hp1166927, r := 1122085, t := 873169, hrt := by decide, hc1 := Block90368.hc11166927, hpExp := Block90368.hpExp1166927, ht := by decide },
  { original := ⟨90446, by norm_num⟩, p := 1166929, hp := Block90368.hp1166929, r := 1048164, t := 757736, hrt := by decide, hc1 := Block90368.hc11166929, hpExp := Block90368.hpExp1166929, ht := by decide },
  { original := ⟨90447, by norm_num⟩, p := 1166947, hp := Block90368.hp1166947, r := 73662, t := 373631, hrt := by decide, hc1 := Block90368.hc11166947, hpExp := Block90368.hpExp1166947, ht := by decide },
  { original := ⟨90448, by norm_num⟩, p := 1166947, hp := Block90368.hp1166947, r := 165521, t := 1040710, hrt := by decide, hc1 := Block90368.hc11166947, hpExp := Block90368.hpExp1166947, ht := by decide },
  { original := ⟨90449, by norm_num⟩, p := 1166947, hp := Block90368.hp1166947, r := 491391, t := 919553, hrt := by decide, hc1 := Block90368.hc11166947, hpExp := Block90368.hpExp1166947, ht := by decide },
  { original := ⟨90450, by norm_num⟩, p := 1166953, hp := Block90368.hp1166953, r := 6071, t := 693577, hrt := by decide, hc1 := Block90368.hc11166953, hpExp := Block90368.hpExp1166953, ht := by decide },
  { original := ⟨90451, by norm_num⟩, p := 1166953, hp := Block90368.hp1166953, r := 839760, t := 600242, hrt := by decide, hc1 := Block90368.hc11166953, hpExp := Block90368.hpExp1166953, ht := by decide },
  { original := ⟨90452, by norm_num⟩, p := 1166953, hp := Block90368.hp1166953, r := 857802, t := 1040087, hrt := by decide, hc1 := Block90368.hc11166953, hpExp := Block90368.hpExp1166953, ht := by decide },
  { original := ⟨90453, by norm_num⟩, p := 1167011, hp := Block90368.hp1167011, r := 207567, t := 44199, hrt := by decide, hc1 := Block90368.hc11167011, hpExp := Block90368.hpExp1167011, ht := by decide },
  { original := ⟨90454, by norm_num⟩, p := 1167013, hp := Block90368.hp1167013, r := 493339, t := 404240, hrt := by decide, hc1 := Block90368.hc11167013, hpExp := Block90368.hpExp1167013, ht := by decide },
  { original := ⟨90455, by norm_num⟩, p := 1167053, hp := Block90368.hp1167053, r := 225960, t := 634446, hrt := by decide, hc1 := Block90368.hc11167053, hpExp := Block90368.hpExp1167053, ht := by decide },
  { original := ⟨90456, by norm_num⟩, p := 1167059, hp := Block90368.hp1167059, r := 436279, t := 394510, hrt := by decide, hc1 := Block90368.hc11167059, hpExp := Block90368.hpExp1167059, ht := by decide },
  { original := ⟨90457, by norm_num⟩, p := 1167077, hp := Block90368.hp1167077, r := 1053082, t := 78775, hrt := by decide, hc1 := Block90368.hc11167077, hpExp := Block90368.hpExp1167077, ht := by decide },
  { original := ⟨90458, by norm_num⟩, p := 1167139, hp := Block90368.hp1167139, r := 459799, t := 287385, hrt := by decide, hc1 := Block90368.hc11167139, hpExp := Block90368.hpExp1167139, ht := by decide },
  { original := ⟨90459, by norm_num⟩, p := 1167139, hp := Block90368.hp1167139, r := 556617, t := 670887, hrt := by decide, hc1 := Block90368.hc11167139, hpExp := Block90368.hpExp1167139, ht := by decide },
  { original := ⟨90460, by norm_num⟩, p := 1167139, hp := Block90368.hp1167139, r := 868538, t := 208867, hrt := by decide, hc1 := Block90368.hc11167139, hpExp := Block90368.hpExp1167139, ht := by decide },
  { original := ⟨90461, by norm_num⟩, p := 1167143, hp := Block90368.hp1167143, r := 790879, t := 814958, hrt := by decide, hc1 := Block90368.hc11167143, hpExp := Block90368.hpExp1167143, ht := by decide },
  { original := ⟨90462, by norm_num⟩, p := 1167157, hp := Block90368.hp1167157, r := 495098, t := 215333, hrt := by decide, hc1 := Block90368.hc11167157, hpExp := Block90368.hpExp1167157, ht := by decide },
  { original := ⟨90463, by norm_num⟩, p := 1167167, hp := Block90368.hp1167167, r := 520368, t := 768773, hrt := by decide, hc1 := Block90368.hc11167167, hpExp := Block90368.hpExp1167167, ht := by decide },
  { original := ⟨90464, by norm_num⟩, p := 1167167, hp := Block90368.hp1167167, r := 579764, t := 254386, hrt := by decide, hc1 := Block90368.hc11167167, hpExp := Block90368.hpExp1167167, ht := by decide },
  { original := ⟨90465, by norm_num⟩, p := 1167167, hp := Block90368.hp1167167, r := 1138632, t := 144008, hrt := by decide, hc1 := Block90368.hc11167167, hpExp := Block90368.hpExp1167167, ht := by decide },
  { original := ⟨90466, by norm_num⟩, p := 1167209, hp := Block90368.hp1167209, r := 952035, t := 823750, hrt := by decide, hc1 := Block90368.hc11167209, hpExp := Block90368.hpExp1167209, ht := by decide },
  { original := ⟨90467, by norm_num⟩, p := 1167211, hp := Block90368.hp1167211, r := 742034, t := 302971, hrt := by decide, hc1 := Block90368.hc11167211, hpExp := Block90368.hpExp1167211, ht := by decide },
  { original := ⟨90468, by norm_num⟩, p := 1167211, hp := Block90368.hp1167211, r := 938013, t := 657825, hrt := by decide, hc1 := Block90368.hc11167211, hpExp := Block90368.hpExp1167211, ht := by decide },
  { original := ⟨90469, by norm_num⟩, p := 1167211, hp := Block90368.hp1167211, r := 968796, t := 206415, hrt := by decide, hc1 := Block90368.hc11167211, hpExp := Block90368.hpExp1167211, ht := by decide },
  { original := ⟨90470, by norm_num⟩, p := 1167233, hp := Block90368.hp1167233, r := 668876, t := 331573, hrt := by decide, hc1 := Block90368.hc11167233, hpExp := Block90368.hpExp1167233, ht := by decide },
  { original := ⟨90471, by norm_num⟩, p := 1167241, hp := Block90368.hp1167241, r := 993054, t := 507386, hrt := by decide, hc1 := Block90368.hc11167241, hpExp := Block90368.hpExp1167241, ht := by decide },
  { original := ⟨90472, by norm_num⟩, p := 1167293, hp := Block90368.hp1167293, r := 1162166, t := 638634, hrt := by decide, hc1 := Block90368.hc11167293, hpExp := Block90368.hpExp1167293, ht := by decide },
  { original := ⟨90473, by norm_num⟩, p := 1167307, hp := Block90368.hp1167307, r := 282236, t := 628949, hrt := by decide, hc1 := Block90368.hc11167307, hpExp := Block90368.hpExp1167307, ht := by decide },
  { original := ⟨90474, by norm_num⟩, p := 1167307, hp := Block90368.hp1167307, r := 516338, t := 909746, hrt := by decide, hc1 := Block90368.hc11167307, hpExp := Block90368.hpExp1167307, ht := by decide },
  { original := ⟨90475, by norm_num⟩, p := 1167307, hp := Block90368.hp1167307, r := 1060859, t := 795919, hrt := by decide, hc1 := Block90368.hc11167307, hpExp := Block90368.hpExp1167307, ht := by decide },
  { original := ⟨90476, by norm_num⟩, p := 1167317, hp := Block90368.hp1167317, r := 275869, t := 763176, hrt := by decide, hc1 := Block90368.hc11167317, hpExp := Block90368.hpExp1167317, ht := by decide },
  { original := ⟨90477, by norm_num⟩, p := 1167317, hp := Block90368.hp1167317, r := 296491, t := 42748, hrt := by decide, hc1 := Block90368.hc11167317, hpExp := Block90368.hpExp1167317, ht := by decide },
  { original := ⟨90478, by norm_num⟩, p := 1167317, hp := Block90368.hp1167317, r := 498357, t := 361393, hrt := by decide, hc1 := Block90368.hc11167317, hpExp := Block90368.hpExp1167317, ht := by decide },
  { original := ⟨90479, by norm_num⟩, p := 1167329, hp := Block90368.hp1167329, r := 548946, t := 923092, hrt := by decide, hc1 := Block90368.hc11167329, hpExp := Block90368.hpExp1167329, ht := by decide },
  { original := ⟨90480, by norm_num⟩, p := 1167347, hp := Block90368.hp1167347, r := 562453, t := 164539, hrt := by decide, hc1 := Block90368.hc11167347, hpExp := Block90368.hpExp1167347, ht := by decide },
  { original := ⟨90481, by norm_num⟩, p := 1167391, hp := Block90368.hp1167391, r := 257869, t := 344182, hrt := by decide, hc1 := Block90368.hc11167391, hpExp := Block90368.hpExp1167391, ht := by decide },
  { original := ⟨90482, by norm_num⟩, p := 1167391, hp := Block90368.hp1167391, r := 485290, t := 1053692, hrt := by decide, hc1 := Block90368.hc11167391, hpExp := Block90368.hpExp1167391, ht := by decide },
  { original := ⟨90483, by norm_num⟩, p := 1167391, hp := Block90368.hp1167391, r := 699174, t := 936908, hrt := by decide, hc1 := Block90368.hc11167391, hpExp := Block90368.hpExp1167391, ht := by decide },
  { original := ⟨90484, by norm_num⟩, p := 1167409, hp := Block90368.hp1167409, r := 245012, t := 991637, hrt := by decide, hc1 := Block90368.hc11167409, hpExp := Block90368.hpExp1167409, ht := by decide },
  { original := ⟨90485, by norm_num⟩, p := 1167421, hp := Block90368.hp1167421, r := 714379, t := 383399, hrt := by decide, hc1 := Block90368.hc11167421, hpExp := Block90368.hpExp1167421, ht := by decide },
  { original := ⟨90486, by norm_num⟩, p := 1167449, hp := Block90368.hp1167449, r := 1001777, t := 889874, hrt := by decide, hc1 := Block90368.hc11167449, hpExp := Block90368.hpExp1167449, ht := by decide },
  { original := ⟨90487, by norm_num⟩, p := 1167571, hp := Block90368.hp1167571, r := 215149, t := 832320, hrt := by decide, hc1 := Block90368.hc11167571, hpExp := Block90368.hpExp1167571, ht := by decide },
  { original := ⟨90488, by norm_num⟩, p := 1167581, hp := Block90368.hp1167581, r := 686433, t := 202480, hrt := by decide, hc1 := Block90368.hc11167581, hpExp := Block90368.hpExp1167581, ht := by decide },
  { original := ⟨90489, by norm_num⟩, p := 1167599, hp := Block90368.hp1167599, r := 533803, t := 967374, hrt := by decide, hc1 := Block90368.hc11167599, hpExp := Block90368.hpExp1167599, ht := by decide },
  { original := ⟨90490, by norm_num⟩, p := 1167613, hp := Block90368.hp1167613, r := 89975, t := 686104, hrt := by decide, hc1 := Block90368.hc11167613, hpExp := Block90368.hpExp1167613, ht := by decide },
  { original := ⟨90491, by norm_num⟩, p := 1167637, hp := Block90368.hp1167637, r := 1056750, t := 279415, hrt := by decide, hc1 := Block90368.hc11167637, hpExp := Block90368.hpExp1167637, ht := by decide },
  { original := ⟨90492, by norm_num⟩, p := 1167653, hp := Block90368.hp1167653, r := 535591, t := 173990, hrt := by decide, hc1 := Block90368.hc11167653, hpExp := Block90368.hpExp1167653, ht := by decide },
  { original := ⟨90493, by norm_num⟩, p := 1167659, hp := Block90368.hp1167659, r := 727517, t := 1031466, hrt := by decide, hc1 := Block90368.hc11167659, hpExp := Block90368.hpExp1167659, ht := by decide },
  { original := ⟨90494, by norm_num⟩, p := 1167667, hp := Block90368.hp1167667, r := 434375, t := 38901, hrt := by decide, hc1 := Block90368.hc11167667, hpExp := Block90368.hpExp1167667, ht := by decide },
  { original := ⟨90495, by norm_num⟩, p := 1167667, hp := Block90368.hp1167667, r := 975709, t := 109075, hrt := by decide, hc1 := Block90368.hc11167667, hpExp := Block90368.hpExp1167667, ht := by decide },
  { original := ⟨90496, by norm_num⟩, p := 1167667, hp := Block90368.hp1167667, r := 1142577, t := 1019691, hrt := by decide, hc1 := Block90368.hc11167667, hpExp := Block90368.hpExp1167667, ht := by decide },
  { original := ⟨90497, by norm_num⟩, p := 1167689, hp := Block90368.hp1167689, r := 154638, t := 868994, hrt := by decide, hc1 := Block90368.hc11167689, hpExp := Block90368.hpExp1167689, ht := by decide },
  { original := ⟨90498, by norm_num⟩, p := 1167697, hp := Block90368.hp1167697, r := 257323, t := 157360, hrt := by decide, hc1 := Block90368.hc11167697, hpExp := Block90368.hpExp1167697, ht := by decide },
  { original := ⟨90499, by norm_num⟩, p := 1167701, hp := Block90368.hp1167701, r := 1031670, t := 666788, hrt := by decide, hc1 := Block90368.hc11167701, hpExp := Block90368.hpExp1167701, ht := by decide },
  { original := ⟨90500, by norm_num⟩, p := 1167707, hp := Block90368.hp1167707, r := 740094, t := 745449, hrt := by decide, hc1 := Block90368.hc11167707, hpExp := Block90368.hpExp1167707, ht := by decide },
  { original := ⟨90501, by norm_num⟩, p := 1167773, hp := Block90368.hp1167773, r := 25989, t := 503260, hrt := by decide, hc1 := Block90368.hc11167773, hpExp := Block90368.hpExp1167773, ht := by decide },
  { original := ⟨90502, by norm_num⟩, p := 1167791, hp := Block90368.hp1167791, r := 995177, t := 493892, hrt := by decide, hc1 := Block90368.hc11167791, hpExp := Block90368.hpExp1167791, ht := by decide },
  { original := ⟨90503, by norm_num⟩, p := 1167799, hp := Block90368.hp1167799, r := 586090, t := 1061356, hrt := by decide, hc1 := Block90368.hc11167799, hpExp := Block90368.hpExp1167799, ht := by decide },
  { original := ⟨90504, by norm_num⟩, p := 1167821, hp := Block90368.hp1167821, r := 238703, t := 366183, hrt := by decide, hc1 := Block90368.hc11167821, hpExp := Block90368.hpExp1167821, ht := by decide },
  { original := ⟨90505, by norm_num⟩, p := 1167823, hp := Block90368.hp1167823, r := 954881, t := 1133611, hrt := by decide, hc1 := Block90368.hc11167823, hpExp := Block90368.hpExp1167823, ht := by decide },
  { original := ⟨90506, by norm_num⟩, p := 1167833, hp := Block90368.hp1167833, r := 684327, t := 114005, hrt := by decide, hc1 := Block90368.hc11167833, hpExp := Block90368.hpExp1167833, ht := by decide },
  { original := ⟨90507, by norm_num⟩, p := 1167853, hp := Block90368.hp1167853, r := 142153, t := 792486, hrt := by decide, hc1 := Block90368.hc11167853, hpExp := Block90368.hpExp1167853, ht := by decide },
  { original := ⟨90508, by norm_num⟩, p := 1167913, hp := Block90368.hp1167913, r := 537198, t := 233521, hrt := by decide, hc1 := Block90368.hc11167913, hpExp := Block90368.hpExp1167913, ht := by decide },
  { original := ⟨90509, by norm_num⟩, p := 1167919, hp := Block90368.hp1167919, r := 1123303, t := 590709, hrt := by decide, hc1 := Block90368.hc11167919, hpExp := Block90368.hpExp1167919, ht := by decide },
  { original := ⟨90510, by norm_num⟩, p := 1167937, hp := Block90368.hp1167937, r := 199914, t := 952197, hrt := by decide, hc1 := Block90368.hc11167937, hpExp := Block90368.hpExp1167937, ht := by decide },
  { original := ⟨90511, by norm_num⟩, p := 1167953, hp := Block90368.hp1167953, r := 213139, t := 296145, hrt := by decide, hc1 := Block90368.hc11167953, hpExp := Block90368.hpExp1167953, ht := by decide },
  { original := ⟨90512, by norm_num⟩, p := 1167953, hp := Block90368.hp1167953, r := 990860, t := 138263, hrt := by decide, hc1 := Block90368.hc11167953, hpExp := Block90368.hpExp1167953, ht := by decide },
  { original := ⟨90513, by norm_num⟩, p := 1167953, hp := Block90368.hp1167953, r := 1064580, t := 733545, hrt := by decide, hc1 := Block90368.hc11167953, hpExp := Block90368.hpExp1167953, ht := by decide },
  { original := ⟨90514, by norm_num⟩, p := 1167973, hp := Block90368.hp1167973, r := 1040791, t := 582609, hrt := by decide, hc1 := Block90368.hc11167973, hpExp := Block90368.hpExp1167973, ht := by decide },
  { original := ⟨90515, by norm_num⟩, p := 1168001, hp := Block90368.hp1168001, r := 113835, t := 682323, hrt := by decide, hc1 := Block90368.hc11168001, hpExp := Block90368.hpExp1168001, ht := by decide },
  { original := ⟨90516, by norm_num⟩, p := 1168007, hp := Block90368.hp1168007, r := 91699, t := 861147, hrt := by decide, hc1 := Block90368.hc11168007, hpExp := Block90368.hpExp1168007, ht := by decide },
  { original := ⟨90517, by norm_num⟩, p := 1168007, hp := Block90368.hp1168007, r := 680971, t := 928815, hrt := by decide, hc1 := Block90368.hc11168007, hpExp := Block90368.hpExp1168007, ht := by decide },
  { original := ⟨90518, by norm_num⟩, p := 1168007, hp := Block90368.hp1168007, r := 756297, t := 546052, hrt := by decide, hc1 := Block90368.hc11168007, hpExp := Block90368.hpExp1168007, ht := by decide },
  { original := ⟨90519, by norm_num⟩, p := 1168093, hp := Block90368.hp1168093, r := 532095, t := 309281, hrt := by decide, hc1 := Block90368.hc11168093, hpExp := Block90368.hpExp1168093, ht := by decide },
  { original := ⟨90520, by norm_num⟩, p := 1168133, hp := Block90368.hp1168133, r := 74347, t := 203578, hrt := by decide, hc1 := Block90368.hc11168133, hpExp := Block90368.hpExp1168133, ht := by decide },
  { original := ⟨90521, by norm_num⟩, p := 1168133, hp := Block90368.hp1168133, r := 726542, t := 668159, hrt := by decide, hc1 := Block90368.hc11168133, hpExp := Block90368.hpExp1168133, ht := by decide },
  { original := ⟨90522, by norm_num⟩, p := 1168133, hp := Block90368.hp1168133, r := 743183, t := 296396, hrt := by decide, hc1 := Block90368.hc11168133, hpExp := Block90368.hpExp1168133, ht := by decide },
  { original := ⟨90523, by norm_num⟩, p := 1168169, hp := Block90368.hp1168169, r := 724420, t := 596740, hrt := by decide, hc1 := Block90368.hc11168169, hpExp := Block90368.hpExp1168169, ht := by decide },
  { original := ⟨90524, by norm_num⟩, p := 1168169, hp := Block90368.hp1168169, r := 948203, t := 211959, hrt := by decide, hc1 := Block90368.hc11168169, hpExp := Block90368.hpExp1168169, ht := by decide },
  { original := ⟨90525, by norm_num⟩, p := 1168169, hp := Block90368.hp1168169, r := 967286, t := 359470, hrt := by decide, hc1 := Block90368.hc11168169, hpExp := Block90368.hpExp1168169, ht := by decide },
  { original := ⟨90526, by norm_num⟩, p := 1168183, hp := Block90368.hp1168183, r := 572906, t := 69481, hrt := by decide, hc1 := Block90368.hc11168183, hpExp := Block90368.hpExp1168183, ht := by decide },
  { original := ⟨90527, by norm_num⟩, p := 1168183, hp := Block90368.hp1168183, r := 711029, t := 563642, hrt := by decide, hc1 := Block90368.hc11168183, hpExp := Block90368.hpExp1168183, ht := by decide },
  { original := ⟨90528, by norm_num⟩, p := 1168183, hp := Block90368.hp1168183, r := 1038431, t := 535060, hrt := by decide, hc1 := Block90368.hc11168183, hpExp := Block90368.hpExp1168183, ht := by decide },
  { original := ⟨90529, by norm_num⟩, p := 1168187, hp := Block90368.hp1168187, r := 423403, t := 919069, hrt := by decide, hc1 := Block90368.hc11168187, hpExp := Block90368.hpExp1168187, ht := by decide },
  { original := ⟨90530, by norm_num⟩, p := 1168241, hp := Block90368.hp1168241, r := 520503, t := 916005, hrt := by decide, hc1 := Block90368.hc11168241, hpExp := Block90368.hpExp1168241, ht := by decide },
  { original := ⟨90531, by norm_num⟩, p := 1168241, hp := Block90368.hp1168241, r := 711276, t := 466143, hrt := by decide, hc1 := Block90368.hc11168241, hpExp := Block90368.hpExp1168241, ht := by decide },
  { original := ⟨90532, by norm_num⟩, p := 1168241, hp := Block90368.hp1168241, r := 1081794, t := 954334, hrt := by decide, hc1 := Block90368.hc11168241, hpExp := Block90368.hpExp1168241, ht := by decide },
  { original := ⟨90533, by norm_num⟩, p := 1168243, hp := Block90368.hp1168243, r := 711725, t := 867179, hrt := by decide, hc1 := Block90368.hc11168243, hpExp := Block90368.hpExp1168243, ht := by decide },
  { original := ⟨90534, by norm_num⟩, p := 1168247, hp := Block90368.hp1168247, r := 338611, t := 556646, hrt := by decide, hc1 := Block90368.hc11168247, hpExp := Block90368.hpExp1168247, ht := by decide },
  { original := ⟨90535, by norm_num⟩, p := 1168247, hp := Block90368.hp1168247, r := 490079, t := 413126, hrt := by decide, hc1 := Block90368.hc11168247, hpExp := Block90368.hpExp1168247, ht := by decide },
  { original := ⟨90536, by norm_num⟩, p := 1168247, hp := Block90368.hp1168247, r := 597090, t := 198475, hrt := by decide, hc1 := Block90368.hc11168247, hpExp := Block90368.hpExp1168247, ht := by decide },
  { original := ⟨90537, by norm_num⟩, p := 1168249, hp := Block90368.hp1168249, r := 590197, t := 934447, hrt := by decide, hc1 := Block90368.hc11168249, hpExp := Block90368.hpExp1168249, ht := by decide },
  { original := ⟨90538, by norm_num⟩, p := 1168319, hp := Block90368.hp1168319, r := 1077393, t := 679072, hrt := by decide, hc1 := Block90368.hc11168319, hpExp := Block90368.hpExp1168319, ht := by decide },
  { original := ⟨90539, by norm_num⟩, p := 1168351, hp := Block90368.hp1168351, r := 604361, t := 159181, hrt := by decide, hc1 := Block90368.hc11168351, hpExp := Block90368.hpExp1168351, ht := by decide },
  { original := ⟨90540, by norm_num⟩, p := 1168361, hp := Block90368.hp1168361, r := 343946, t := 129794, hrt := by decide, hc1 := Block90368.hc11168361, hpExp := Block90368.hpExp1168361, ht := by decide },
  { original := ⟨90541, by norm_num⟩, p := 1168361, hp := Block90368.hp1168361, r := 356059, t := 234884, hrt := by decide, hc1 := Block90368.hc11168361, hpExp := Block90368.hpExp1168361, ht := by decide },
  { original := ⟨90542, by norm_num⟩, p := 1168361, hp := Block90368.hp1168361, r := 1155868, t := 803683, hrt := by decide, hc1 := Block90368.hc11168361, hpExp := Block90368.hpExp1168361, ht := by decide },
  { original := ⟨90543, by norm_num⟩, p := 1168403, hp := Block90368.hp1168403, r := 11864, t := 954872, hrt := by decide, hc1 := Block90368.hc11168403, hpExp := Block90368.hpExp1168403, ht := by decide },
  { original := ⟨90544, by norm_num⟩, p := 1168403, hp := Block90368.hp1168403, r := 274162, t := 74473, hrt := by decide, hc1 := Block90368.hc11168403, hpExp := Block90368.hpExp1168403, ht := by decide },
  { original := ⟨90545, by norm_num⟩, p := 1168403, hp := Block90368.hp1168403, r := 739865, t := 139058, hrt := by decide, hc1 := Block90368.hc11168403, hpExp := Block90368.hpExp1168403, ht := by decide },
  { original := ⟨90546, by norm_num⟩, p := 1168411, hp := Block90368.hp1168411, r := 659325, t := 930632, hrt := by decide, hc1 := Block90368.hc11168411, hpExp := Block90368.hpExp1168411, ht := by decide },
  { original := ⟨90547, by norm_num⟩, p := 1168451, hp := Block90368.hp1168451, r := 945985, t := 572840, hrt := by decide, hc1 := Block90368.hc11168451, hpExp := Block90368.hpExp1168451, ht := by decide },
  { original := ⟨90548, by norm_num⟩, p := 1168451, hp := Block90368.hp1168451, r := 957478, t := 680249, hrt := by decide, hc1 := Block90368.hc11168451, hpExp := Block90368.hpExp1168451, ht := by decide },
  { original := ⟨90549, by norm_num⟩, p := 1168451, hp := Block90368.hp1168451, r := 958593, t := 1083813, hrt := by decide, hc1 := Block90368.hc11168451, hpExp := Block90368.hpExp1168451, ht := by decide },
  { original := ⟨90550, by norm_num⟩, p := 1168463, hp := Block90368.hp1168463, r := 783837, t := 367020, hrt := by decide, hc1 := Block90368.hc11168463, hpExp := Block90368.hpExp1168463, ht := by decide },
  { original := ⟨90551, by norm_num⟩, p := 1168493, hp := Block90368.hp1168493, r := 693427, t := 1020041, hrt := by decide, hc1 := Block90368.hc11168493, hpExp := Block90368.hpExp1168493, ht := by decide },
  { original := ⟨90552, by norm_num⟩, p := 1168501, hp := Block90368.hp1168501, r := 640134, t := 1039660, hrt := by decide, hc1 := Block90368.hc11168501, hpExp := Block90368.hpExp1168501, ht := by decide },
  { original := ⟨90553, by norm_num⟩, p := 1168523, hp := Block90368.hp1168523, r := 152736, t := 1034454, hrt := by decide, hc1 := Block90368.hc11168523, hpExp := Block90368.hpExp1168523, ht := by decide },
  { original := ⟨90554, by norm_num⟩, p := 1168537, hp := Block90368.hp1168537, r := 671552, t := 582303, hrt := by decide, hc1 := Block90368.hc11168537, hpExp := Block90368.hpExp1168537, ht := by decide },
  { original := ⟨90555, by norm_num⟩, p := 1168537, hp := Block90368.hp1168537, r := 795588, t := 244106, hrt := by decide, hc1 := Block90368.hc11168537, hpExp := Block90368.hpExp1168537, ht := by decide },
  { original := ⟨90556, by norm_num⟩, p := 1168537, hp := Block90368.hp1168537, r := 861687, t := 342128, hrt := by decide, hc1 := Block90368.hc11168537, hpExp := Block90368.hpExp1168537, ht := by decide },
  { original := ⟨90557, by norm_num⟩, p := 1168553, hp := Block90368.hp1168553, r := 699282, t := 1021142, hrt := by decide, hc1 := Block90368.hc11168553, hpExp := Block90368.hpExp1168553, ht := by decide },
  { original := ⟨90558, by norm_num⟩, p := 1168619, hp := Block90368.hp1168619, r := 104031, t := 945983, hrt := by decide, hc1 := Block90368.hc11168619, hpExp := Block90368.hpExp1168619, ht := by decide },
  { original := ⟨90559, by norm_num⟩, p := 1168639, hp := Block90368.hp1168639, r := 569009, t := 1054455, hrt := by decide, hc1 := Block90368.hc11168639, hpExp := Block90368.hpExp1168639, ht := by decide },
  { original := ⟨90560, by norm_num⟩, p := 1168711, hp := Block90368.hp1168711, r := 42290, t := 65430, hrt := by decide, hc1 := Block90368.hc11168711, hpExp := Block90368.hpExp1168711, ht := by decide },
  { original := ⟨90561, by norm_num⟩, p := 1168771, hp := Block90368.hp1168771, r := 282157, t := 703256, hrt := by decide, hc1 := Block90368.hc11168771, hpExp := Block90368.hpExp1168771, ht := by decide },
  { original := ⟨90562, by norm_num⟩, p := 1168829, hp := Block90368.hp1168829, r := 769406, t := 662044, hrt := by decide, hc1 := Block90368.hc11168829, hpExp := Block90368.hpExp1168829, ht := by decide },
  { original := ⟨90563, by norm_num⟩, p := 1168831, hp := Block90368.hp1168831, r := 300248, t := 751845, hrt := by decide, hc1 := Block90368.hc11168831, hpExp := Block90368.hpExp1168831, ht := by decide },
  { original := ⟨90564, by norm_num⟩, p := 1168831, hp := Block90368.hp1168831, r := 715821, t := 1084297, hrt := by decide, hc1 := Block90368.hc11168831, hpExp := Block90368.hpExp1168831, ht := by decide },
  { original := ⟨90565, by norm_num⟩, p := 1168831, hp := Block90368.hp1168831, r := 851049, t := 501520, hrt := by decide, hc1 := Block90368.hc11168831, hpExp := Block90368.hpExp1168831, ht := by decide },
  { original := ⟨90566, by norm_num⟩, p := 1168877, hp := Block90368.hp1168877, r := 818500, t := 1157058, hrt := by decide, hc1 := Block90368.hc11168877, hpExp := Block90368.hpExp1168877, ht := by decide },
  { original := ⟨90567, by norm_num⟩, p := 1168879, hp := Block90368.hp1168879, r := 985689, t := 1084039, hrt := by decide, hc1 := Block90368.hc11168879, hpExp := Block90368.hpExp1168879, ht := by decide },
  { original := ⟨90568, by norm_num⟩, p := 1168897, hp := Block90368.hp1168897, r := 983601, t := 214859, hrt := by decide, hc1 := Block90368.hc11168897, hpExp := Block90368.hpExp1168897, ht := by decide },
  { original := ⟨90569, by norm_num⟩, p := 1168919, hp := Block90368.hp1168919, r := 543666, t := 372940, hrt := by decide, hc1 := Block90368.hc11168919, hpExp := Block90368.hpExp1168919, ht := by decide },
  { original := ⟨90570, by norm_num⟩, p := 1168927, hp := Block90368.hp1168927, r := 442062, t := 519189, hrt := by decide, hc1 := Block90368.hc11168927, hpExp := Block90368.hpExp1168927, ht := by decide },
  { original := ⟨90571, by norm_num⟩, p := 1168931, hp := Block90368.hp1168931, r := 1055554, t := 236031, hrt := by decide, hc1 := Block90368.hc11168931, hpExp := Block90368.hpExp1168931, ht := by decide },
  { original := ⟨90572, by norm_num⟩, p := 1168933, hp := Block90368.hp1168933, r := 230179, t := 1022744, hrt := by decide, hc1 := Block90368.hc11168933, hpExp := Block90368.hpExp1168933, ht := by decide },
  { original := ⟨90573, by norm_num⟩, p := 1168957, hp := Block90368.hp1168957, r := 1129812, t := 144573, hrt := by decide, hc1 := Block90368.hc11168957, hpExp := Block90368.hpExp1168957, ht := by decide },
  { original := ⟨90574, by norm_num⟩, p := 1168969, hp := Block90368.hp1168969, r := 770355, t := 264244, hrt := by decide, hc1 := Block90368.hc11168969, hpExp := Block90368.hpExp1168969, ht := by decide },
  { original := ⟨90575, by norm_num⟩, p := 1168969, hp := Block90368.hp1168969, r := 967243, t := 799336, hrt := by decide, hc1 := Block90368.hc11168969, hpExp := Block90368.hpExp1168969, ht := by decide },
  { original := ⟨90576, by norm_num⟩, p := 1168969, hp := Block90368.hp1168969, r := 968465, t := 105389, hrt := by decide, hc1 := Block90368.hc11168969, hpExp := Block90368.hpExp1168969, ht := by decide },
  { original := ⟨90577, by norm_num⟩, p := 1168987, hp := Block90368.hp1168987, r := 801934, t := 63314, hrt := by decide, hc1 := Block90368.hc11168987, hpExp := Block90368.hpExp1168987, ht := by decide },
  { original := ⟨90578, by norm_num⟩, p := 1168997, hp := Block90368.hp1168997, r := 664145, t := 217449, hrt := by decide, hc1 := Block90368.hc11168997, hpExp := Block90368.hpExp1168997, ht := by decide },
  { original := ⟨90579, by norm_num⟩, p := 1168997, hp := Block90368.hp1168997, r := 783554, t := 75061, hrt := by decide, hc1 := Block90368.hc11168997, hpExp := Block90368.hpExp1168997, ht := by decide },
  { original := ⟨90580, by norm_num⟩, p := 1168997, hp := Block90368.hp1168997, r := 1034738, t := 876487, hrt := by decide, hc1 := Block90368.hc11168997, hpExp := Block90368.hpExp1168997, ht := by decide },
  { original := ⟨90581, by norm_num⟩, p := 1169011, hp := Block90368.hp1169011, r := 88672, t := 773206, hrt := by decide, hc1 := Block90368.hc11169011, hpExp := Block90368.hpExp1169011, ht := by decide },
  { original := ⟨90582, by norm_num⟩, p := 1169011, hp := Block90368.hp1169011, r := 268599, t := 183624, hrt := by decide, hc1 := Block90368.hc11169011, hpExp := Block90368.hpExp1169011, ht := by decide },
  { original := ⟨90583, by norm_num⟩, p := 1169011, hp := Block90368.hp1169011, r := 933341, t := 212181, hrt := by decide, hc1 := Block90368.hc11169011, hpExp := Block90368.hpExp1169011, ht := by decide },
  { original := ⟨90584, by norm_num⟩, p := 1169023, hp := Block90368.hp1169023, r := 706075, t := 1111282, hrt := by decide, hc1 := Block90368.hc11169023, hpExp := Block90368.hpExp1169023, ht := by decide },
  { original := ⟨90585, by norm_num⟩, p := 1169029, hp := Block90368.hp1169029, r := 393791, t := 221010, hrt := by decide, hc1 := Block90368.hc11169029, hpExp := Block90368.hpExp1169029, ht := by decide },
  { original := ⟨90586, by norm_num⟩, p := 1169081, hp := Block90368.hp1169081, r := 686503, t := 358005, hrt := by decide, hc1 := Block90368.hc11169081, hpExp := Block90368.hpExp1169081, ht := by decide },
  { original := ⟨90587, by norm_num⟩, p := 1169131, hp := Block90368.hp1169131, r := 32956, t := 1140171, hrt := by decide, hc1 := Block90368.hc11169131, hpExp := Block90368.hpExp1169131, ht := by decide },
  { original := ⟨90588, by norm_num⟩, p := 1169137, hp := Block90368.hp1169137, r := 1090474, t := 861325, hrt := by decide, hc1 := Block90368.hc11169137, hpExp := Block90368.hpExp1169137, ht := by decide },
  { original := ⟨90589, by norm_num⟩, p := 1169171, hp := Block90368.hp1169171, r := 199787, t := 894672, hrt := by decide, hc1 := Block90368.hc11169171, hpExp := Block90368.hpExp1169171, ht := by decide },
  { original := ⟨90590, by norm_num⟩, p := 1169183, hp := Block90368.hp1169183, r := 992617, t := 6434, hrt := by decide, hc1 := Block90368.hc11169183, hpExp := Block90368.hpExp1169183, ht := by decide },
  { original := ⟨90591, by norm_num⟩, p := 1169191, hp := Block90368.hp1169191, r := 372888, t := 835147, hrt := by decide, hc1 := Block90368.hc11169191, hpExp := Block90368.hpExp1169191, ht := by decide },
  { original := ⟨90592, by norm_num⟩, p := 1169191, hp := Block90368.hp1169191, r := 777319, t := 156292, hrt := by decide, hc1 := Block90368.hc11169191, hpExp := Block90368.hpExp1169191, ht := by decide },
  { original := ⟨90593, by norm_num⟩, p := 1169191, hp := Block90368.hp1169191, r := 881194, t := 177752, hrt := by decide, hc1 := Block90368.hc11169191, hpExp := Block90368.hpExp1169191, ht := by decide },
  { original := ⟨90594, by norm_num⟩, p := 1169261, hp := Block90368.hp1169261, r := 294568, t := 520111, hrt := by decide, hc1 := Block90368.hc11169261, hpExp := Block90368.hpExp1169261, ht := by decide },
  { original := ⟨90595, by norm_num⟩, p := 1169269, hp := Block90368.hp1169269, r := 284049, t := 456683, hrt := by decide, hc1 := Block90368.hc11169269, hpExp := Block90368.hpExp1169269, ht := by decide },
  { original := ⟨90596, by norm_num⟩, p := 1169281, hp := Block90368.hp1169281, r := 740669, t := 353067, hrt := by decide, hc1 := Block90368.hc11169281, hpExp := Block90368.hpExp1169281, ht := by decide },
  { original := ⟨90597, by norm_num⟩, p := 1169293, hp := Block90368.hp1169293, r := 407641, t := 320268, hrt := by decide, hc1 := Block90368.hc11169293, hpExp := Block90368.hpExp1169293, ht := by decide },
  { original := ⟨90598, by norm_num⟩, p := 1169347, hp := Block90368.hp1169347, r := 43341, t := 319604, hrt := by decide, hc1 := Block90368.hc11169347, hpExp := Block90368.hpExp1169347, ht := by decide },
  { original := ⟨90599, by norm_num⟩, p := 1169353, hp := Block90368.hp1169353, r := 172092, t := 907498, hrt := by decide, hc1 := Block90368.hc11169353, hpExp := Block90368.hpExp1169353, ht := by decide },
  { original := ⟨90600, by norm_num⟩, p := 1169353, hp := Block90368.hp1169353, r := 259982, t := 784598, hrt := by decide, hc1 := Block90368.hc11169353, hpExp := Block90368.hpExp1169353, ht := by decide },
  { original := ⟨90601, by norm_num⟩, p := 1169353, hp := Block90368.hp1169353, r := 628498, t := 646610, hrt := by decide, hc1 := Block90368.hc11169353, hpExp := Block90368.hpExp1169353, ht := by decide },
  { original := ⟨90602, by norm_num⟩, p := 1169381, hp := Block90368.hp1169381, r := 1150673, t := 565956, hrt := by decide, hc1 := Block90368.hc11169381, hpExp := Block90368.hpExp1169381, ht := by decide },
  { original := ⟨90603, by norm_num⟩, p := 1169417, hp := Block90368.hp1169417, r := 214084, t := 1122094, hrt := by decide, hc1 := Block90368.hc11169417, hpExp := Block90368.hpExp1169417, ht := by decide },
  { original := ⟨90604, by norm_num⟩, p := 1169419, hp := Block90368.hp1169419, r := 246943, t := 679893, hrt := by decide, hc1 := Block90368.hc11169419, hpExp := Block90368.hpExp1169419, ht := by decide },
  { original := ⟨90605, by norm_num⟩, p := 1169449, hp := Block90368.hp1169449, r := 1120796, t := 682128, hrt := by decide, hc1 := Block90368.hc11169449, hpExp := Block90368.hpExp1169449, ht := by decide },
  { original := ⟨90606, by norm_num⟩, p := 1169453, hp := Block90368.hp1169453, r := 198532, t := 687376, hrt := by decide, hc1 := Block90368.hc11169453, hpExp := Block90368.hpExp1169453, ht := by decide },
  { original := ⟨90607, by norm_num⟩, p := 1169473, hp := Block90368.hp1169473, r := 214949, t := 230402, hrt := by decide, hc1 := Block90368.hc11169473, hpExp := Block90368.hpExp1169473, ht := by decide },
  { original := ⟨90608, by norm_num⟩, p := 1169473, hp := Block90368.hp1169473, r := 361410, t := 1094969, hrt := by decide, hc1 := Block90368.hc11169473, hpExp := Block90368.hpExp1169473, ht := by decide },
  { original := ⟨90609, by norm_num⟩, p := 1169473, hp := Block90368.hp1169473, r := 385687, t := 1013575, hrt := by decide, hc1 := Block90368.hc11169473, hpExp := Block90368.hpExp1169473, ht := by decide },
  { original := ⟨90610, by norm_num⟩, p := 1169477, hp := Block90368.hp1169477, r := 1108743, t := 341913, hrt := by decide, hc1 := Block90368.hc11169477, hpExp := Block90368.hpExp1169477, ht := by decide },
  { original := ⟨90611, by norm_num⟩, p := 1169521, hp := Block90368.hp1169521, r := 80654, t := 100395, hrt := by decide, hc1 := Block90368.hc11169521, hpExp := Block90368.hpExp1169521, ht := by decide },
  { original := ⟨90612, by norm_num⟩, p := 1169521, hp := Block90368.hp1169521, r := 308379, t := 244474, hrt := by decide, hc1 := Block90368.hc11169521, hpExp := Block90368.hpExp1169521, ht := by decide },
  { original := ⟨90613, by norm_num⟩, p := 1169521, hp := Block90368.hp1169521, r := 1102115, t := 824652, hrt := by decide, hc1 := Block90368.hc11169521, hpExp := Block90368.hpExp1169521, ht := by decide },
  { original := ⟨90614, by norm_num⟩, p := 1169563, hp := Block90368.hp1169563, r := 1076808, t := 945401, hrt := by decide, hc1 := Block90368.hc11169563, hpExp := Block90368.hpExp1169563, ht := by decide },
  { original := ⟨90615, by norm_num⟩, p := 1169587, hp := Block90368.hp1169587, r := 913222, t := 295369, hrt := by decide, hc1 := Block90368.hc11169587, hpExp := Block90368.hpExp1169587, ht := by decide },
  { original := ⟨90616, by norm_num⟩, p := 1169591, hp := Block90368.hp1169591, r := 895053, t := 442417, hrt := by decide, hc1 := Block90368.hc11169591, hpExp := Block90368.hpExp1169591, ht := by decide },
  { original := ⟨90617, by norm_num⟩, p := 1169603, hp := Block90368.hp1169603, r := 978300, t := 844403, hrt := by decide, hc1 := Block90368.hc11169603, hpExp := Block90368.hpExp1169603, ht := by decide },
  { original := ⟨90618, by norm_num⟩, p := 1169627, hp := Block90368.hp1169627, r := 400546, t := 497494, hrt := by decide, hc1 := Block90368.hc11169627, hpExp := Block90368.hpExp1169627, ht := by decide },
  { original := ⟨90619, by norm_num⟩, p := 1169633, hp := Block90368.hp1169633, r := 144386, t := 182254, hrt := by decide, hc1 := Block90368.hc11169633, hpExp := Block90368.hpExp1169633, ht := by decide },
  { original := ⟨90620, by norm_num⟩, p := 1169647, hp := Block90368.hp1169647, r := 847887, t := 500105, hrt := by decide, hc1 := Block90368.hc11169647, hpExp := Block90368.hpExp1169647, ht := by decide },
  { original := ⟨90621, by norm_num⟩, p := 1169669, hp := Block90368.hp1169669, r := 741898, t := 518038, hrt := by decide, hc1 := Block90368.hc11169669, hpExp := Block90368.hpExp1169669, ht := by decide },
  { original := ⟨90622, by norm_num⟩, p := 1169677, hp := Block90368.hp1169677, r := 902454, t := 370732, hrt := by decide, hc1 := Block90368.hc11169677, hpExp := Block90368.hpExp1169677, ht := by decide },
  { original := ⟨90623, by norm_num⟩, p := 1169687, hp := Block90368.hp1169687, r := 253342, t := 766492, hrt := by decide, hc1 := Block90368.hc11169687, hpExp := Block90368.hpExp1169687, ht := by decide },
  { original := ⟨90624, by norm_num⟩, p := 1169713, hp := Block90368.hp1169713, r := 1074179, t := 48848, hrt := by decide, hc1 := Block90368.hc11169713, hpExp := Block90368.hpExp1169713, ht := by decide },
  { original := ⟨90625, by norm_num⟩, p := 1169747, hp := Block90368.hp1169747, r := 191556, t := 67409, hrt := by decide, hc1 := Block90368.hc11169747, hpExp := Block90368.hpExp1169747, ht := by decide },
  { original := ⟨90626, by norm_num⟩, p := 1169761, hp := Block90368.hp1169761, r := 12078, t := 735195, hrt := by decide, hc1 := Block90368.hc11169761, hpExp := Block90368.hpExp1169761, ht := by decide },
  { original := ⟨90627, by norm_num⟩, p := 1169789, hp := Block90368.hp1169789, r := 128192, t := 1140694, hrt := by decide, hc1 := Block90368.hc11169789, hpExp := Block90368.hpExp1169789, ht := by decide },
  { original := ⟨90628, by norm_num⟩, p := 1169873, hp := Block90368.hp1169873, r := 632638, t := 1004898, hrt := by decide, hc1 := Block90368.hc11169873, hpExp := Block90368.hpExp1169873, ht := by decide },
  { original := ⟨90629, by norm_num⟩, p := 1169933, hp := Block90368.hp1169933, r := 334388, t := 738841, hrt := by decide, hc1 := Block90368.hc11169933, hpExp := Block90368.hpExp1169933, ht := by decide },
  { original := ⟨90630, by norm_num⟩, p := 1170007, hp := Block90368.hp1170007, r := 1157280, t := 121024, hrt := by decide, hc1 := Block90368.hc11170007, hpExp := Block90368.hpExp1170007, ht := by decide },
  { original := ⟨90631, by norm_num⟩, p := 1170011, hp := Block90368.hp1170011, r := 562107, t := 149241, hrt := by decide, hc1 := Block90368.hc11170011, hpExp := Block90368.hpExp1170011, ht := by decide },
  { original := ⟨90632, by norm_num⟩, p := 1170019, hp := Block90368.hp1170019, r := 902119, t := 1148213, hrt := by decide, hc1 := Block90368.hc11170019, hpExp := Block90368.hpExp1170019, ht := by decide },
  { original := ⟨90633, by norm_num⟩, p := 1170023, hp := Block90368.hp1170023, r := 795817, t := 798362, hrt := by decide, hc1 := Block90368.hc11170023, hpExp := Block90368.hpExp1170023, ht := by decide },
  { original := ⟨90634, by norm_num⟩, p := 1170049, hp := Block90368.hp1170049, r := 817790, t := 1026960, hrt := by decide, hc1 := Block90368.hc11170049, hpExp := Block90368.hpExp1170049, ht := by decide },
  { original := ⟨90635, by norm_num⟩, p := 1170061, hp := Block90368.hp1170061, r := 827741, t := 27626, hrt := by decide, hc1 := Block90368.hc11170061, hpExp := Block90368.hpExp1170061, ht := by decide },
  { original := ⟨90636, by norm_num⟩, p := 1170067, hp := Block90368.hp1170067, r := 890108, t := 355801, hrt := by decide, hc1 := Block90368.hc11170067, hpExp := Block90368.hpExp1170067, ht := by decide },
  { original := ⟨90637, by norm_num⟩, p := 1170107, hp := Block90368.hp1170107, r := 1132499, t := 63430, hrt := by decide, hc1 := Block90368.hc11170107, hpExp := Block90368.hpExp1170107, ht := by decide },
  { original := ⟨90638, by norm_num⟩, p := 1170137, hp := Block90368.hp1170137, r := 305498, t := 717847, hrt := by decide, hc1 := Block90368.hc11170137, hpExp := Block90368.hpExp1170137, ht := by decide },
  { original := ⟨90639, by norm_num⟩, p := 1170139, hp := Block90368.hp1170139, r := 655387, t := 777986, hrt := by decide, hc1 := Block90368.hc11170139, hpExp := Block90368.hpExp1170139, ht := by decide },
  { original := ⟨90640, by norm_num⟩, p := 1170167, hp := Block90368.hp1170167, r := 352125, t := 85056, hrt := by decide, hc1 := Block90368.hc11170167, hpExp := Block90368.hpExp1170167, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime90368 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert90368 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert90368_original : CertSeq 90368 cert90368 := by intro i; fin_cases i <;> rfl

theorem cert90368_rawRoot (i : Fin 256) : rawEval (cert90368 i).p (cert90368 i).r = 0 := by
  exact cert_rawRoot (cert90368 i)

@[simp] theorem prime90368_absNorm (i : Fin 256) :
    (prime90368 i).asIdeal.absNorm = (cert90368 i).p := by
  simp [prime90368]

@[simp] theorem prime90368_inertiaDeg (i : Fin 256) :
    (prime90368 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime90368]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert90368_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert90368_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime90368_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime90368_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
