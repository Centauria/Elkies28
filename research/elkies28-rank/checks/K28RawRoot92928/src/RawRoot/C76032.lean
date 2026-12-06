import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block76032
theorem hp967129 : Nat.Prime 967129 := by norm_num
theorem hc1967129 : (K28Cubic.c1 : ZMod 967129) ≠ 0 := by decide
theorem hpExp967129 : ¬ 967129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 967129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp967139 : Nat.Prime 967139 := by norm_num
theorem hc1967139 : (K28Cubic.c1 : ZMod 967139) ≠ 0 := by decide
theorem hpExp967139 : ¬ 967139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 967139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp967171 : Nat.Prime 967171 := by norm_num
theorem hc1967171 : (K28Cubic.c1 : ZMod 967171) ≠ 0 := by decide
theorem hpExp967171 : ¬ 967171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 967171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp967201 : Nat.Prime 967201 := by norm_num
theorem hc1967201 : (K28Cubic.c1 : ZMod 967201) ≠ 0 := by decide
theorem hpExp967201 : ¬ 967201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 967201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp967229 : Nat.Prime 967229 := by norm_num
theorem hc1967229 : (K28Cubic.c1 : ZMod 967229) ≠ 0 := by decide
theorem hpExp967229 : ¬ 967229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 967229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp967259 : Nat.Prime 967259 := by norm_num
theorem hc1967259 : (K28Cubic.c1 : ZMod 967259) ≠ 0 := by decide
theorem hpExp967259 : ¬ 967259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 967259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp967289 : Nat.Prime 967289 := by norm_num
theorem hc1967289 : (K28Cubic.c1 : ZMod 967289) ≠ 0 := by decide
theorem hpExp967289 : ¬ 967289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 967289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp967319 : Nat.Prime 967319 := by norm_num
theorem hc1967319 : (K28Cubic.c1 : ZMod 967319) ≠ 0 := by decide
theorem hpExp967319 : ¬ 967319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 967319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp967333 : Nat.Prime 967333 := by norm_num
theorem hc1967333 : (K28Cubic.c1 : ZMod 967333) ≠ 0 := by decide
theorem hpExp967333 : ¬ 967333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 967333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp967361 : Nat.Prime 967361 := by norm_num
theorem hc1967361 : (K28Cubic.c1 : ZMod 967361) ≠ 0 := by decide
theorem hpExp967361 : ¬ 967361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 967361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp967363 : Nat.Prime 967363 := by norm_num
theorem hc1967363 : (K28Cubic.c1 : ZMod 967363) ≠ 0 := by decide
theorem hpExp967363 : ¬ 967363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 967363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp967391 : Nat.Prime 967391 := by norm_num
theorem hc1967391 : (K28Cubic.c1 : ZMod 967391) ≠ 0 := by decide
theorem hpExp967391 : ¬ 967391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 967391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp967397 : Nat.Prime 967397 := by norm_num
theorem hc1967397 : (K28Cubic.c1 : ZMod 967397) ≠ 0 := by decide
theorem hpExp967397 : ¬ 967397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 967397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp967427 : Nat.Prime 967427 := by norm_num
theorem hc1967427 : (K28Cubic.c1 : ZMod 967427) ≠ 0 := by decide
theorem hpExp967427 : ¬ 967427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 967427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp967441 : Nat.Prime 967441 := by norm_num
theorem hc1967441 : (K28Cubic.c1 : ZMod 967441) ≠ 0 := by decide
theorem hpExp967441 : ¬ 967441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 967441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp967451 : Nat.Prime 967451 := by norm_num
theorem hc1967451 : (K28Cubic.c1 : ZMod 967451) ≠ 0 := by decide
theorem hpExp967451 : ¬ 967451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 967451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp967459 : Nat.Prime 967459 := by norm_num
theorem hc1967459 : (K28Cubic.c1 : ZMod 967459) ≠ 0 := by decide
theorem hpExp967459 : ¬ 967459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 967459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp967493 : Nat.Prime 967493 := by norm_num
theorem hc1967493 : (K28Cubic.c1 : ZMod 967493) ≠ 0 := by decide
theorem hpExp967493 : ¬ 967493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 967493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp967507 : Nat.Prime 967507 := by norm_num
theorem hc1967507 : (K28Cubic.c1 : ZMod 967507) ≠ 0 := by decide
theorem hpExp967507 : ¬ 967507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 967507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp967511 : Nat.Prime 967511 := by norm_num
theorem hc1967511 : (K28Cubic.c1 : ZMod 967511) ≠ 0 := by decide
theorem hpExp967511 : ¬ 967511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 967511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp967529 : Nat.Prime 967529 := by norm_num
theorem hc1967529 : (K28Cubic.c1 : ZMod 967529) ≠ 0 := by decide
theorem hpExp967529 : ¬ 967529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 967529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp967567 : Nat.Prime 967567 := by norm_num
theorem hc1967567 : (K28Cubic.c1 : ZMod 967567) ≠ 0 := by decide
theorem hpExp967567 : ¬ 967567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 967567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp967663 : Nat.Prime 967663 := by norm_num
theorem hc1967663 : (K28Cubic.c1 : ZMod 967663) ≠ 0 := by decide
theorem hpExp967663 : ¬ 967663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 967663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp967667 : Nat.Prime 967667 := by norm_num
theorem hc1967667 : (K28Cubic.c1 : ZMod 967667) ≠ 0 := by decide
theorem hpExp967667 : ¬ 967667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 967667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp967693 : Nat.Prime 967693 := by norm_num
theorem hc1967693 : (K28Cubic.c1 : ZMod 967693) ≠ 0 := by decide
theorem hpExp967693 : ¬ 967693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 967693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp967721 : Nat.Prime 967721 := by norm_num
theorem hc1967721 : (K28Cubic.c1 : ZMod 967721) ≠ 0 := by decide
theorem hpExp967721 : ¬ 967721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 967721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp967739 : Nat.Prime 967739 := by norm_num
theorem hc1967739 : (K28Cubic.c1 : ZMod 967739) ≠ 0 := by decide
theorem hpExp967739 : ¬ 967739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 967739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp967751 : Nat.Prime 967751 := by norm_num
theorem hc1967751 : (K28Cubic.c1 : ZMod 967751) ≠ 0 := by decide
theorem hpExp967751 : ¬ 967751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 967751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp967753 : Nat.Prime 967753 := by norm_num
theorem hc1967753 : (K28Cubic.c1 : ZMod 967753) ≠ 0 := by decide
theorem hpExp967753 : ¬ 967753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 967753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp967763 : Nat.Prime 967763 := by norm_num
theorem hc1967763 : (K28Cubic.c1 : ZMod 967763) ≠ 0 := by decide
theorem hpExp967763 : ¬ 967763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 967763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp967781 : Nat.Prime 967781 := by norm_num
theorem hc1967781 : (K28Cubic.c1 : ZMod 967781) ≠ 0 := by decide
theorem hpExp967781 : ¬ 967781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 967781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp967787 : Nat.Prime 967787 := by norm_num
theorem hc1967787 : (K28Cubic.c1 : ZMod 967787) ≠ 0 := by decide
theorem hpExp967787 : ¬ 967787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 967787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp967819 : Nat.Prime 967819 := by norm_num
theorem hc1967819 : (K28Cubic.c1 : ZMod 967819) ≠ 0 := by decide
theorem hpExp967819 : ¬ 967819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 967819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp967831 : Nat.Prime 967831 := by norm_num
theorem hc1967831 : (K28Cubic.c1 : ZMod 967831) ≠ 0 := by decide
theorem hpExp967831 : ¬ 967831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 967831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp967859 : Nat.Prime 967859 := by norm_num
theorem hc1967859 : (K28Cubic.c1 : ZMod 967859) ≠ 0 := by decide
theorem hpExp967859 : ¬ 967859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 967859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp967873 : Nat.Prime 967873 := by norm_num
theorem hc1967873 : (K28Cubic.c1 : ZMod 967873) ≠ 0 := by decide
theorem hpExp967873 : ¬ 967873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 967873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp967877 : Nat.Prime 967877 := by norm_num
theorem hc1967877 : (K28Cubic.c1 : ZMod 967877) ≠ 0 := by decide
theorem hpExp967877 : ¬ 967877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 967877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp967919 : Nat.Prime 967919 := by norm_num
theorem hc1967919 : (K28Cubic.c1 : ZMod 967919) ≠ 0 := by decide
theorem hpExp967919 : ¬ 967919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 967919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp967951 : Nat.Prime 967951 := by norm_num
theorem hc1967951 : (K28Cubic.c1 : ZMod 967951) ≠ 0 := by decide
theorem hpExp967951 : ¬ 967951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 967951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp967961 : Nat.Prime 967961 := by norm_num
theorem hc1967961 : (K28Cubic.c1 : ZMod 967961) ≠ 0 := by decide
theorem hpExp967961 : ¬ 967961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 967961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp967979 : Nat.Prime 967979 := by norm_num
theorem hc1967979 : (K28Cubic.c1 : ZMod 967979) ≠ 0 := by decide
theorem hpExp967979 : ¬ 967979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 967979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp967999 : Nat.Prime 967999 := by norm_num
theorem hc1967999 : (K28Cubic.c1 : ZMod 967999) ≠ 0 := by decide
theorem hpExp967999 : ¬ 967999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 967999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp968003 : Nat.Prime 968003 := by norm_num
theorem hc1968003 : (K28Cubic.c1 : ZMod 968003) ≠ 0 := by decide
theorem hpExp968003 : ¬ 968003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 968003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp968021 : Nat.Prime 968021 := by norm_num
theorem hc1968021 : (K28Cubic.c1 : ZMod 968021) ≠ 0 := by decide
theorem hpExp968021 : ¬ 968021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 968021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp968027 : Nat.Prime 968027 := by norm_num
theorem hc1968027 : (K28Cubic.c1 : ZMod 968027) ≠ 0 := by decide
theorem hpExp968027 : ¬ 968027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 968027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp968041 : Nat.Prime 968041 := by norm_num
theorem hc1968041 : (K28Cubic.c1 : ZMod 968041) ≠ 0 := by decide
theorem hpExp968041 : ¬ 968041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 968041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp968089 : Nat.Prime 968089 := by norm_num
theorem hc1968089 : (K28Cubic.c1 : ZMod 968089) ≠ 0 := by decide
theorem hpExp968089 : ¬ 968089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 968089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp968101 : Nat.Prime 968101 := by norm_num
theorem hc1968101 : (K28Cubic.c1 : ZMod 968101) ≠ 0 := by decide
theorem hpExp968101 : ¬ 968101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 968101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp968117 : Nat.Prime 968117 := by norm_num
theorem hc1968117 : (K28Cubic.c1 : ZMod 968117) ≠ 0 := by decide
theorem hpExp968117 : ¬ 968117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 968117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp968147 : Nat.Prime 968147 := by norm_num
theorem hc1968147 : (K28Cubic.c1 : ZMod 968147) ≠ 0 := by decide
theorem hpExp968147 : ¬ 968147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 968147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp968159 : Nat.Prime 968159 := by norm_num
theorem hc1968159 : (K28Cubic.c1 : ZMod 968159) ≠ 0 := by decide
theorem hpExp968159 : ¬ 968159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 968159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp968173 : Nat.Prime 968173 := by norm_num
theorem hc1968173 : (K28Cubic.c1 : ZMod 968173) ≠ 0 := by decide
theorem hpExp968173 : ¬ 968173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 968173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp968197 : Nat.Prime 968197 := by norm_num
theorem hc1968197 : (K28Cubic.c1 : ZMod 968197) ≠ 0 := by decide
theorem hpExp968197 : ¬ 968197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 968197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp968213 : Nat.Prime 968213 := by norm_num
theorem hc1968213 : (K28Cubic.c1 : ZMod 968213) ≠ 0 := by decide
theorem hpExp968213 : ¬ 968213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 968213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp968237 : Nat.Prime 968237 := by norm_num
theorem hc1968237 : (K28Cubic.c1 : ZMod 968237) ≠ 0 := by decide
theorem hpExp968237 : ¬ 968237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 968237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp968239 : Nat.Prime 968239 := by norm_num
theorem hc1968239 : (K28Cubic.c1 : ZMod 968239) ≠ 0 := by decide
theorem hpExp968239 : ¬ 968239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 968239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp968273 : Nat.Prime 968273 := by norm_num
theorem hc1968273 : (K28Cubic.c1 : ZMod 968273) ≠ 0 := by decide
theorem hpExp968273 : ¬ 968273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 968273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp968291 : Nat.Prime 968291 := by norm_num
theorem hc1968291 : (K28Cubic.c1 : ZMod 968291) ≠ 0 := by decide
theorem hpExp968291 : ¬ 968291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 968291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp968329 : Nat.Prime 968329 := by norm_num
theorem hc1968329 : (K28Cubic.c1 : ZMod 968329) ≠ 0 := by decide
theorem hpExp968329 : ¬ 968329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 968329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp968333 : Nat.Prime 968333 := by norm_num
theorem hc1968333 : (K28Cubic.c1 : ZMod 968333) ≠ 0 := by decide
theorem hpExp968333 : ¬ 968333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 968333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp968353 : Nat.Prime 968353 := by norm_num
theorem hc1968353 : (K28Cubic.c1 : ZMod 968353) ≠ 0 := by decide
theorem hpExp968353 : ¬ 968353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 968353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp968377 : Nat.Prime 968377 := by norm_num
theorem hc1968377 : (K28Cubic.c1 : ZMod 968377) ≠ 0 := by decide
theorem hpExp968377 : ¬ 968377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 968377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp968381 : Nat.Prime 968381 := by norm_num
theorem hc1968381 : (K28Cubic.c1 : ZMod 968381) ≠ 0 := by decide
theorem hpExp968381 : ¬ 968381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 968381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp968389 : Nat.Prime 968389 := by norm_num
theorem hc1968389 : (K28Cubic.c1 : ZMod 968389) ≠ 0 := by decide
theorem hpExp968389 : ¬ 968389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 968389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp968419 : Nat.Prime 968419 := by norm_num
theorem hc1968419 : (K28Cubic.c1 : ZMod 968419) ≠ 0 := by decide
theorem hpExp968419 : ¬ 968419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 968419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp968423 : Nat.Prime 968423 := by norm_num
theorem hc1968423 : (K28Cubic.c1 : ZMod 968423) ≠ 0 := by decide
theorem hpExp968423 : ¬ 968423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 968423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp968431 : Nat.Prime 968431 := by norm_num
theorem hc1968431 : (K28Cubic.c1 : ZMod 968431) ≠ 0 := by decide
theorem hpExp968431 : ¬ 968431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 968431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp968437 : Nat.Prime 968437 := by norm_num
theorem hc1968437 : (K28Cubic.c1 : ZMod 968437) ≠ 0 := by decide
theorem hpExp968437 : ¬ 968437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 968437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp968467 : Nat.Prime 968467 := by norm_num
theorem hc1968467 : (K28Cubic.c1 : ZMod 968467) ≠ 0 := by decide
theorem hpExp968467 : ¬ 968467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 968467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp968479 : Nat.Prime 968479 := by norm_num
theorem hc1968479 : (K28Cubic.c1 : ZMod 968479) ≠ 0 := by decide
theorem hpExp968479 : ¬ 968479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 968479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp968501 : Nat.Prime 968501 := by norm_num
theorem hc1968501 : (K28Cubic.c1 : ZMod 968501) ≠ 0 := by decide
theorem hpExp968501 : ¬ 968501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 968501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp968503 : Nat.Prime 968503 := by norm_num
theorem hc1968503 : (K28Cubic.c1 : ZMod 968503) ≠ 0 := by decide
theorem hpExp968503 : ¬ 968503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 968503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp968521 : Nat.Prime 968521 := by norm_num
theorem hc1968521 : (K28Cubic.c1 : ZMod 968521) ≠ 0 := by decide
theorem hpExp968521 : ¬ 968521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 968521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp968557 : Nat.Prime 968557 := by norm_num
theorem hc1968557 : (K28Cubic.c1 : ZMod 968557) ≠ 0 := by decide
theorem hpExp968557 : ¬ 968557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 968557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp968567 : Nat.Prime 968567 := by norm_num
theorem hc1968567 : (K28Cubic.c1 : ZMod 968567) ≠ 0 := by decide
theorem hpExp968567 : ¬ 968567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 968567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp968573 : Nat.Prime 968573 := by norm_num
theorem hc1968573 : (K28Cubic.c1 : ZMod 968573) ≠ 0 := by decide
theorem hpExp968573 : ¬ 968573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 968573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp968593 : Nat.Prime 968593 := by norm_num
theorem hc1968593 : (K28Cubic.c1 : ZMod 968593) ≠ 0 := by decide
theorem hpExp968593 : ¬ 968593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 968593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp968641 : Nat.Prime 968641 := by norm_num
theorem hc1968641 : (K28Cubic.c1 : ZMod 968641) ≠ 0 := by decide
theorem hpExp968641 : ¬ 968641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 968641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp968647 : Nat.Prime 968647 := by norm_num
theorem hc1968647 : (K28Cubic.c1 : ZMod 968647) ≠ 0 := by decide
theorem hpExp968647 : ¬ 968647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 968647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp968663 : Nat.Prime 968663 := by norm_num
theorem hc1968663 : (K28Cubic.c1 : ZMod 968663) ≠ 0 := by decide
theorem hpExp968663 : ¬ 968663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 968663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp968689 : Nat.Prime 968689 := by norm_num
theorem hc1968689 : (K28Cubic.c1 : ZMod 968689) ≠ 0 := by decide
theorem hpExp968689 : ¬ 968689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 968689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp968699 : Nat.Prime 968699 := by norm_num
theorem hc1968699 : (K28Cubic.c1 : ZMod 968699) ≠ 0 := by decide
theorem hpExp968699 : ¬ 968699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 968699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp968761 : Nat.Prime 968761 := by norm_num
theorem hc1968761 : (K28Cubic.c1 : ZMod 968761) ≠ 0 := by decide
theorem hpExp968761 : ¬ 968761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 968761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp968801 : Nat.Prime 968801 := by norm_num
theorem hc1968801 : (K28Cubic.c1 : ZMod 968801) ≠ 0 := by decide
theorem hpExp968801 : ¬ 968801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 968801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp968809 : Nat.Prime 968809 := by norm_num
theorem hc1968809 : (K28Cubic.c1 : ZMod 968809) ≠ 0 := by decide
theorem hpExp968809 : ¬ 968809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 968809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp968819 : Nat.Prime 968819 := by norm_num
theorem hc1968819 : (K28Cubic.c1 : ZMod 968819) ≠ 0 := by decide
theorem hpExp968819 : ¬ 968819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 968819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp968827 : Nat.Prime 968827 := by norm_num
theorem hc1968827 : (K28Cubic.c1 : ZMod 968827) ≠ 0 := by decide
theorem hpExp968827 : ¬ 968827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 968827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp968857 : Nat.Prime 968857 := by norm_num
theorem hc1968857 : (K28Cubic.c1 : ZMod 968857) ≠ 0 := by decide
theorem hpExp968857 : ¬ 968857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 968857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp968879 : Nat.Prime 968879 := by norm_num
theorem hc1968879 : (K28Cubic.c1 : ZMod 968879) ≠ 0 := by decide
theorem hpExp968879 : ¬ 968879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 968879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp968909 : Nat.Prime 968909 := by norm_num
theorem hc1968909 : (K28Cubic.c1 : ZMod 968909) ≠ 0 := by decide
theorem hpExp968909 : ¬ 968909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 968909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp968911 : Nat.Prime 968911 := by norm_num
theorem hc1968911 : (K28Cubic.c1 : ZMod 968911) ≠ 0 := by decide
theorem hpExp968911 : ¬ 968911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 968911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp968959 : Nat.Prime 968959 := by norm_num
theorem hc1968959 : (K28Cubic.c1 : ZMod 968959) ≠ 0 := by decide
theorem hpExp968959 : ¬ 968959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 968959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp968963 : Nat.Prime 968963 := by norm_num
theorem hc1968963 : (K28Cubic.c1 : ZMod 968963) ≠ 0 := by decide
theorem hpExp968963 : ¬ 968963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 968963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp969037 : Nat.Prime 969037 := by norm_num
theorem hc1969037 : (K28Cubic.c1 : ZMod 969037) ≠ 0 := by decide
theorem hpExp969037 : ¬ 969037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 969037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp969041 : Nat.Prime 969041 := by norm_num
theorem hc1969041 : (K28Cubic.c1 : ZMod 969041) ≠ 0 := by decide
theorem hpExp969041 : ¬ 969041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 969041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp969071 : Nat.Prime 969071 := by norm_num
theorem hc1969071 : (K28Cubic.c1 : ZMod 969071) ≠ 0 := by decide
theorem hpExp969071 : ¬ 969071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 969071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp969083 : Nat.Prime 969083 := by norm_num
theorem hc1969083 : (K28Cubic.c1 : ZMod 969083) ≠ 0 := by decide
theorem hpExp969083 : ¬ 969083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 969083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp969109 : Nat.Prime 969109 := by norm_num
theorem hc1969109 : (K28Cubic.c1 : ZMod 969109) ≠ 0 := by decide
theorem hpExp969109 : ¬ 969109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 969109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp969139 : Nat.Prime 969139 := by norm_num
theorem hc1969139 : (K28Cubic.c1 : ZMod 969139) ≠ 0 := by decide
theorem hpExp969139 : ¬ 969139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 969139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp969167 : Nat.Prime 969167 := by norm_num
theorem hc1969167 : (K28Cubic.c1 : ZMod 969167) ≠ 0 := by decide
theorem hpExp969167 : ¬ 969167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 969167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp969181 : Nat.Prime 969181 := by norm_num
theorem hc1969181 : (K28Cubic.c1 : ZMod 969181) ≠ 0 := by decide
theorem hpExp969181 : ¬ 969181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 969181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp969233 : Nat.Prime 969233 := by norm_num
theorem hc1969233 : (K28Cubic.c1 : ZMod 969233) ≠ 0 := by decide
theorem hpExp969233 : ¬ 969233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 969233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp969239 : Nat.Prime 969239 := by norm_num
theorem hc1969239 : (K28Cubic.c1 : ZMod 969239) ≠ 0 := by decide
theorem hpExp969239 : ¬ 969239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 969239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp969253 : Nat.Prime 969253 := by norm_num
theorem hc1969253 : (K28Cubic.c1 : ZMod 969253) ≠ 0 := by decide
theorem hpExp969253 : ¬ 969253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 969253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp969259 : Nat.Prime 969259 := by norm_num
theorem hc1969259 : (K28Cubic.c1 : ZMod 969259) ≠ 0 := by decide
theorem hpExp969259 : ¬ 969259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 969259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp969271 : Nat.Prime 969271 := by norm_num
theorem hc1969271 : (K28Cubic.c1 : ZMod 969271) ≠ 0 := by decide
theorem hpExp969271 : ¬ 969271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 969271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp969301 : Nat.Prime 969301 := by norm_num
theorem hc1969301 : (K28Cubic.c1 : ZMod 969301) ≠ 0 := by decide
theorem hpExp969301 : ¬ 969301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 969301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp969359 : Nat.Prime 969359 := by norm_num
theorem hc1969359 : (K28Cubic.c1 : ZMod 969359) ≠ 0 := by decide
theorem hpExp969359 : ¬ 969359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 969359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp969403 : Nat.Prime 969403 := by norm_num
theorem hc1969403 : (K28Cubic.c1 : ZMod 969403) ≠ 0 := by decide
theorem hpExp969403 : ¬ 969403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 969403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp969407 : Nat.Prime 969407 := by norm_num
theorem hc1969407 : (K28Cubic.c1 : ZMod 969407) ≠ 0 := by decide
theorem hpExp969407 : ¬ 969407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 969407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp969421 : Nat.Prime 969421 := by norm_num
theorem hc1969421 : (K28Cubic.c1 : ZMod 969421) ≠ 0 := by decide
theorem hpExp969421 : ¬ 969421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 969421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp969433 : Nat.Prime 969433 := by norm_num
theorem hc1969433 : (K28Cubic.c1 : ZMod 969433) ≠ 0 := by decide
theorem hpExp969433 : ¬ 969433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 969433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp969443 : Nat.Prime 969443 := by norm_num
theorem hc1969443 : (K28Cubic.c1 : ZMod 969443) ≠ 0 := by decide
theorem hpExp969443 : ¬ 969443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 969443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp969461 : Nat.Prime 969461 := by norm_num
theorem hc1969461 : (K28Cubic.c1 : ZMod 969461) ≠ 0 := by decide
theorem hpExp969461 : ¬ 969461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 969461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp969467 : Nat.Prime 969467 := by norm_num
theorem hc1969467 : (K28Cubic.c1 : ZMod 969467) ≠ 0 := by decide
theorem hpExp969467 : ¬ 969467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 969467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp969497 : Nat.Prime 969497 := by norm_num
theorem hc1969497 : (K28Cubic.c1 : ZMod 969497) ≠ 0 := by decide
theorem hpExp969497 : ¬ 969497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 969497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp969503 : Nat.Prime 969503 := by norm_num
theorem hc1969503 : (K28Cubic.c1 : ZMod 969503) ≠ 0 := by decide
theorem hpExp969503 : ¬ 969503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 969503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp969509 : Nat.Prime 969509 := by norm_num
theorem hc1969509 : (K28Cubic.c1 : ZMod 969509) ≠ 0 := by decide
theorem hpExp969509 : ¬ 969509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 969509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp969533 : Nat.Prime 969533 := by norm_num
theorem hc1969533 : (K28Cubic.c1 : ZMod 969533) ≠ 0 := by decide
theorem hpExp969533 : ¬ 969533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 969533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp969593 : Nat.Prime 969593 := by norm_num
theorem hc1969593 : (K28Cubic.c1 : ZMod 969593) ≠ 0 := by decide
theorem hpExp969593 : ¬ 969593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 969593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp969599 : Nat.Prime 969599 := by norm_num
theorem hc1969599 : (K28Cubic.c1 : ZMod 969599) ≠ 0 := by decide
theorem hpExp969599 : ¬ 969599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 969599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp969641 : Nat.Prime 969641 := by norm_num
theorem hc1969641 : (K28Cubic.c1 : ZMod 969641) ≠ 0 := by decide
theorem hpExp969641 : ¬ 969641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 969641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp969667 : Nat.Prime 969667 := by norm_num
theorem hc1969667 : (K28Cubic.c1 : ZMod 969667) ≠ 0 := by decide
theorem hpExp969667 : ¬ 969667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 969667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp969671 : Nat.Prime 969671 := by norm_num
theorem hc1969671 : (K28Cubic.c1 : ZMod 969671) ≠ 0 := by decide
theorem hpExp969671 : ¬ 969671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 969671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp969679 : Nat.Prime 969679 := by norm_num
theorem hc1969679 : (K28Cubic.c1 : ZMod 969679) ≠ 0 := by decide
theorem hpExp969679 : ¬ 969679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 969679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp969719 : Nat.Prime 969719 := by norm_num
theorem hc1969719 : (K28Cubic.c1 : ZMod 969719) ≠ 0 := by decide
theorem hpExp969719 : ¬ 969719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 969719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp969757 : Nat.Prime 969757 := by norm_num
theorem hc1969757 : (K28Cubic.c1 : ZMod 969757) ≠ 0 := by decide
theorem hpExp969757 : ¬ 969757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 969757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp969791 : Nat.Prime 969791 := by norm_num
theorem hc1969791 : (K28Cubic.c1 : ZMod 969791) ≠ 0 := by decide
theorem hpExp969791 : ¬ 969791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 969791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp969797 : Nat.Prime 969797 := by norm_num
theorem hc1969797 : (K28Cubic.c1 : ZMod 969797) ≠ 0 := by decide
theorem hpExp969797 : ¬ 969797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 969797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp969863 : Nat.Prime 969863 := by norm_num
theorem hc1969863 : (K28Cubic.c1 : ZMod 969863) ≠ 0 := by decide
theorem hpExp969863 : ¬ 969863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 969863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp969869 : Nat.Prime 969869 := by norm_num
theorem hc1969869 : (K28Cubic.c1 : ZMod 969869) ≠ 0 := by decide
theorem hpExp969869 : ¬ 969869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 969869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp969877 : Nat.Prime 969877 := by norm_num
theorem hc1969877 : (K28Cubic.c1 : ZMod 969877) ≠ 0 := by decide
theorem hpExp969877 : ¬ 969877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 969877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp969889 : Nat.Prime 969889 := by norm_num
theorem hc1969889 : (K28Cubic.c1 : ZMod 969889) ≠ 0 := by decide
theorem hpExp969889 : ¬ 969889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 969889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp969911 : Nat.Prime 969911 := by norm_num
theorem hc1969911 : (K28Cubic.c1 : ZMod 969911) ≠ 0 := by decide
theorem hpExp969911 : ¬ 969911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 969911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp969919 : Nat.Prime 969919 := by norm_num
theorem hc1969919 : (K28Cubic.c1 : ZMod 969919) ≠ 0 := by decide
theorem hpExp969919 : ¬ 969919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 969919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp969923 : Nat.Prime 969923 := by norm_num
theorem hc1969923 : (K28Cubic.c1 : ZMod 969923) ≠ 0 := by decide
theorem hpExp969923 : ¬ 969923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 969923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp969929 : Nat.Prime 969929 := by norm_num
theorem hc1969929 : (K28Cubic.c1 : ZMod 969929) ≠ 0 := by decide
theorem hpExp969929 : ¬ 969929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 969929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp969977 : Nat.Prime 969977 := by norm_num
theorem hc1969977 : (K28Cubic.c1 : ZMod 969977) ≠ 0 := by decide
theorem hpExp969977 : ¬ 969977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 969977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp970027 : Nat.Prime 970027 := by norm_num
theorem hc1970027 : (K28Cubic.c1 : ZMod 970027) ≠ 0 := by decide
theorem hpExp970027 : ¬ 970027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 970027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp970031 : Nat.Prime 970031 := by norm_num
theorem hc1970031 : (K28Cubic.c1 : ZMod 970031) ≠ 0 := by decide
theorem hpExp970031 : ¬ 970031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 970031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp970043 : Nat.Prime 970043 := by norm_num
theorem hc1970043 : (K28Cubic.c1 : ZMod 970043) ≠ 0 := by decide
theorem hpExp970043 : ¬ 970043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 970043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp970061 : Nat.Prime 970061 := by norm_num
theorem hc1970061 : (K28Cubic.c1 : ZMod 970061) ≠ 0 := by decide
theorem hpExp970061 : ¬ 970061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 970061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp970063 : Nat.Prime 970063 := by norm_num
theorem hc1970063 : (K28Cubic.c1 : ZMod 970063) ≠ 0 := by decide
theorem hpExp970063 : ¬ 970063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 970063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp970069 : Nat.Prime 970069 := by norm_num
theorem hc1970069 : (K28Cubic.c1 : ZMod 970069) ≠ 0 := by decide
theorem hpExp970069 : ¬ 970069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 970069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp970087 : Nat.Prime 970087 := by norm_num
theorem hc1970087 : (K28Cubic.c1 : ZMod 970087) ≠ 0 := by decide
theorem hpExp970087 : ¬ 970087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 970087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp970091 : Nat.Prime 970091 := by norm_num
theorem hc1970091 : (K28Cubic.c1 : ZMod 970091) ≠ 0 := by decide
theorem hpExp970091 : ¬ 970091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 970091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp970111 : Nat.Prime 970111 := by norm_num
theorem hc1970111 : (K28Cubic.c1 : ZMod 970111) ≠ 0 := by decide
theorem hpExp970111 : ¬ 970111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 970111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp970133 : Nat.Prime 970133 := by norm_num
theorem hc1970133 : (K28Cubic.c1 : ZMod 970133) ≠ 0 := by decide
theorem hpExp970133 : ¬ 970133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 970133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp970201 : Nat.Prime 970201 := by norm_num
theorem hc1970201 : (K28Cubic.c1 : ZMod 970201) ≠ 0 := by decide
theorem hpExp970201 : ¬ 970201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 970201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp970217 : Nat.Prime 970217 := by norm_num
theorem hc1970217 : (K28Cubic.c1 : ZMod 970217) ≠ 0 := by decide
theorem hpExp970217 : ¬ 970217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 970217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp970259 : Nat.Prime 970259 := by norm_num
theorem hc1970259 : (K28Cubic.c1 : ZMod 970259) ≠ 0 := by decide
theorem hpExp970259 : ¬ 970259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 970259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp970261 : Nat.Prime 970261 := by norm_num
theorem hc1970261 : (K28Cubic.c1 : ZMod 970261) ≠ 0 := by decide
theorem hpExp970261 : ¬ 970261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 970261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp970279 : Nat.Prime 970279 := by norm_num
theorem hc1970279 : (K28Cubic.c1 : ZMod 970279) ≠ 0 := by decide
theorem hpExp970279 : ¬ 970279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 970279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp970313 : Nat.Prime 970313 := by norm_num
theorem hc1970313 : (K28Cubic.c1 : ZMod 970313) ≠ 0 := by decide
theorem hpExp970313 : ¬ 970313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 970313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp970421 : Nat.Prime 970421 := by norm_num
theorem hc1970421 : (K28Cubic.c1 : ZMod 970421) ≠ 0 := by decide
theorem hpExp970421 : ¬ 970421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 970421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp970441 : Nat.Prime 970441 := by norm_num
theorem hc1970441 : (K28Cubic.c1 : ZMod 970441) ≠ 0 := by decide
theorem hpExp970441 : ¬ 970441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 970441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp970447 : Nat.Prime 970447 := by norm_num
theorem hc1970447 : (K28Cubic.c1 : ZMod 970447) ≠ 0 := by decide
theorem hpExp970447 : ¬ 970447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 970447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp970457 : Nat.Prime 970457 := by norm_num
theorem hc1970457 : (K28Cubic.c1 : ZMod 970457) ≠ 0 := by decide
theorem hpExp970457 : ¬ 970457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 970457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp970469 : Nat.Prime 970469 := by norm_num
theorem hc1970469 : (K28Cubic.c1 : ZMod 970469) ≠ 0 := by decide
theorem hpExp970469 : ¬ 970469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 970469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block76032

/-- Raw-root certificates 76032 through 76287; original columns are stored explicitly. -/
def cert76032 : Fin 256 → RootCert := ![
  { original := ⟨76049, by norm_num⟩, p := 967129, hp := Block76032.hp967129, r := 795631, t := 335756, hrt := by decide, hc1 := Block76032.hc1967129, hpExp := Block76032.hpExp967129, ht := by decide },
  { original := ⟨76050, by norm_num⟩, p := 967129, hp := Block76032.hp967129, r := 822670, t := 34968, hrt := by decide, hc1 := Block76032.hc1967129, hpExp := Block76032.hpExp967129, ht := by decide },
  { original := ⟨76051, by norm_num⟩, p := 967139, hp := Block76032.hp967139, r := 336210, t := 623407, hrt := by decide, hc1 := Block76032.hc1967139, hpExp := Block76032.hpExp967139, ht := by decide },
  { original := ⟨76052, by norm_num⟩, p := 967171, hp := Block76032.hp967171, r := 358413, t := 838325, hrt := by decide, hc1 := Block76032.hc1967171, hpExp := Block76032.hpExp967171, ht := by decide },
  { original := ⟨76053, by norm_num⟩, p := 967171, hp := Block76032.hp967171, r := 488395, t := 96905, hrt := by decide, hc1 := Block76032.hc1967171, hpExp := Block76032.hpExp967171, ht := by decide },
  { original := ⟨76054, by norm_num⟩, p := 967171, hp := Block76032.hp967171, r := 792187, t := 31941, hrt := by decide, hc1 := Block76032.hc1967171, hpExp := Block76032.hpExp967171, ht := by decide },
  { original := ⟨76055, by norm_num⟩, p := 967201, hp := Block76032.hp967201, r := 118886, t := 717218, hrt := by decide, hc1 := Block76032.hc1967201, hpExp := Block76032.hpExp967201, ht := by decide },
  { original := ⟨76056, by norm_num⟩, p := 967229, hp := Block76032.hp967229, r := 650953, t := 857973, hrt := by decide, hc1 := Block76032.hc1967229, hpExp := Block76032.hpExp967229, ht := by decide },
  { original := ⟨76057, by norm_num⟩, p := 967259, hp := Block76032.hp967259, r := 74203, t := 873724, hrt := by decide, hc1 := Block76032.hc1967259, hpExp := Block76032.hpExp967259, ht := by decide },
  { original := ⟨76058, by norm_num⟩, p := 967259, hp := Block76032.hp967259, r := 156567, t := 349163, hrt := by decide, hc1 := Block76032.hc1967259, hpExp := Block76032.hpExp967259, ht := by decide },
  { original := ⟨76059, by norm_num⟩, p := 967259, hp := Block76032.hp967259, r := 597516, t := 711631, hrt := by decide, hc1 := Block76032.hc1967259, hpExp := Block76032.hpExp967259, ht := by decide },
  { original := ⟨76060, by norm_num⟩, p := 967289, hp := Block76032.hp967289, r := 370449, t := 125402, hrt := by decide, hc1 := Block76032.hc1967289, hpExp := Block76032.hpExp967289, ht := by decide },
  { original := ⟨76061, by norm_num⟩, p := 967319, hp := Block76032.hp967319, r := 719805, t := 240224, hrt := by decide, hc1 := Block76032.hc1967319, hpExp := Block76032.hpExp967319, ht := by decide },
  { original := ⟨76062, by norm_num⟩, p := 967319, hp := Block76032.hp967319, r := 812241, t := 719124, hrt := by decide, hc1 := Block76032.hc1967319, hpExp := Block76032.hpExp967319, ht := by decide },
  { original := ⟨76063, by norm_num⟩, p := 967319, hp := Block76032.hp967319, r := 933787, t := 7971, hrt := by decide, hc1 := Block76032.hc1967319, hpExp := Block76032.hpExp967319, ht := by decide },
  { original := ⟨76064, by norm_num⟩, p := 967333, hp := Block76032.hp967333, r := 807357, t := 553551, hrt := by decide, hc1 := Block76032.hc1967333, hpExp := Block76032.hpExp967333, ht := by decide },
  { original := ⟨76065, by norm_num⟩, p := 967361, hp := Block76032.hp967361, r := 448849, t := 222510, hrt := by decide, hc1 := Block76032.hc1967361, hpExp := Block76032.hpExp967361, ht := by decide },
  { original := ⟨76066, by norm_num⟩, p := 967361, hp := Block76032.hp967361, r := 584035, t := 448159, hrt := by decide, hc1 := Block76032.hc1967361, hpExp := Block76032.hpExp967361, ht := by decide },
  { original := ⟨76067, by norm_num⟩, p := 967361, hp := Block76032.hp967361, r := 590015, t := 296692, hrt := by decide, hc1 := Block76032.hc1967361, hpExp := Block76032.hpExp967361, ht := by decide },
  { original := ⟨76068, by norm_num⟩, p := 967363, hp := Block76032.hp967363, r := 767834, t := 457558, hrt := by decide, hc1 := Block76032.hc1967363, hpExp := Block76032.hpExp967363, ht := by decide },
  { original := ⟨76069, by norm_num⟩, p := 967391, hp := Block76032.hp967391, r := 427833, t := 723789, hrt := by decide, hc1 := Block76032.hc1967391, hpExp := Block76032.hpExp967391, ht := by decide },
  { original := ⟨76070, by norm_num⟩, p := 967397, hp := Block76032.hp967397, r := 23294, t := 50044, hrt := by decide, hc1 := Block76032.hc1967397, hpExp := Block76032.hpExp967397, ht := by decide },
  { original := ⟨76071, by norm_num⟩, p := 967427, hp := Block76032.hp967427, r := 354494, t := 163677, hrt := by decide, hc1 := Block76032.hc1967427, hpExp := Block76032.hpExp967427, ht := by decide },
  { original := ⟨76072, by norm_num⟩, p := 967427, hp := Block76032.hp967427, r := 806748, t := 565755, hrt := by decide, hc1 := Block76032.hc1967427, hpExp := Block76032.hpExp967427, ht := by decide },
  { original := ⟨76073, by norm_num⟩, p := 967427, hp := Block76032.hp967427, r := 856386, t := 237995, hrt := by decide, hc1 := Block76032.hc1967427, hpExp := Block76032.hpExp967427, ht := by decide },
  { original := ⟨76074, by norm_num⟩, p := 967441, hp := Block76032.hp967441, r := 481728, t := 881400, hrt := by decide, hc1 := Block76032.hc1967441, hpExp := Block76032.hpExp967441, ht := by decide },
  { original := ⟨76075, by norm_num⟩, p := 967451, hp := Block76032.hp967451, r := 645074, t := 459408, hrt := by decide, hc1 := Block76032.hc1967451, hpExp := Block76032.hpExp967451, ht := by decide },
  { original := ⟨76076, by norm_num⟩, p := 967459, hp := Block76032.hp967459, r := 758093, t := 82321, hrt := by decide, hc1 := Block76032.hc1967459, hpExp := Block76032.hpExp967459, ht := by decide },
  { original := ⟨76077, by norm_num⟩, p := 967493, hp := Block76032.hp967493, r := 902116, t := 508962, hrt := by decide, hc1 := Block76032.hc1967493, hpExp := Block76032.hpExp967493, ht := by decide },
  { original := ⟨76078, by norm_num⟩, p := 967507, hp := Block76032.hp967507, r := 369234, t := 67551, hrt := by decide, hc1 := Block76032.hc1967507, hpExp := Block76032.hpExp967507, ht := by decide },
  { original := ⟨76079, by norm_num⟩, p := 967511, hp := Block76032.hp967511, r := 606288, t := 386038, hrt := by decide, hc1 := Block76032.hc1967511, hpExp := Block76032.hpExp967511, ht := by decide },
  { original := ⟨76080, by norm_num⟩, p := 967529, hp := Block76032.hp967529, r := 628985, t := 381195, hrt := by decide, hc1 := Block76032.hc1967529, hpExp := Block76032.hpExp967529, ht := by decide },
  { original := ⟨76081, by norm_num⟩, p := 967567, hp := Block76032.hp967567, r := 826603, t := 690494, hrt := by decide, hc1 := Block76032.hc1967567, hpExp := Block76032.hpExp967567, ht := by decide },
  { original := ⟨76082, by norm_num⟩, p := 967663, hp := Block76032.hp967663, r := 417398, t := 866744, hrt := by decide, hc1 := Block76032.hc1967663, hpExp := Block76032.hpExp967663, ht := by decide },
  { original := ⟨76083, by norm_num⟩, p := 967667, hp := Block76032.hp967667, r := 310252, t := 865154, hrt := by decide, hc1 := Block76032.hc1967667, hpExp := Block76032.hpExp967667, ht := by decide },
  { original := ⟨76084, by norm_num⟩, p := 967693, hp := Block76032.hp967693, r := 711168, t := 856046, hrt := by decide, hc1 := Block76032.hc1967693, hpExp := Block76032.hpExp967693, ht := by decide },
  { original := ⟨76085, by norm_num⟩, p := 967721, hp := Block76032.hp967721, r := 615127, t := 45257, hrt := by decide, hc1 := Block76032.hc1967721, hpExp := Block76032.hpExp967721, ht := by decide },
  { original := ⟨76086, by norm_num⟩, p := 967739, hp := Block76032.hp967739, r := 253358, t := 528111, hrt := by decide, hc1 := Block76032.hc1967739, hpExp := Block76032.hpExp967739, ht := by decide },
  { original := ⟨76087, by norm_num⟩, p := 967751, hp := Block76032.hp967751, r := 583734, t := 45425, hrt := by decide, hc1 := Block76032.hc1967751, hpExp := Block76032.hpExp967751, ht := by decide },
  { original := ⟨76088, by norm_num⟩, p := 967751, hp := Block76032.hp967751, r := 733690, t := 98509, hrt := by decide, hc1 := Block76032.hc1967751, hpExp := Block76032.hpExp967751, ht := by decide },
  { original := ⟨76089, by norm_num⟩, p := 967751, hp := Block76032.hp967751, r := 855556, t := 823817, hrt := by decide, hc1 := Block76032.hc1967751, hpExp := Block76032.hpExp967751, ht := by decide },
  { original := ⟨76090, by norm_num⟩, p := 967753, hp := Block76032.hp967753, r := 66213, t := 748077, hrt := by decide, hc1 := Block76032.hc1967753, hpExp := Block76032.hpExp967753, ht := by decide },
  { original := ⟨76091, by norm_num⟩, p := 967753, hp := Block76032.hp967753, r := 449655, t := 272019, hrt := by decide, hc1 := Block76032.hc1967753, hpExp := Block76032.hpExp967753, ht := by decide },
  { original := ⟨76092, by norm_num⟩, p := 967753, hp := Block76032.hp967753, r := 799964, t := 915410, hrt := by decide, hc1 := Block76032.hc1967753, hpExp := Block76032.hpExp967753, ht := by decide },
  { original := ⟨76093, by norm_num⟩, p := 967763, hp := Block76032.hp967763, r := 548404, t := 680419, hrt := by decide, hc1 := Block76032.hc1967763, hpExp := Block76032.hpExp967763, ht := by decide },
  { original := ⟨76094, by norm_num⟩, p := 967781, hp := Block76032.hp967781, r := 262114, t := 741412, hrt := by decide, hc1 := Block76032.hc1967781, hpExp := Block76032.hpExp967781, ht := by decide },
  { original := ⟨76095, by norm_num⟩, p := 967781, hp := Block76032.hp967781, r := 322588, t := 660420, hrt := by decide, hc1 := Block76032.hc1967781, hpExp := Block76032.hpExp967781, ht := by decide },
  { original := ⟨76096, by norm_num⟩, p := 967781, hp := Block76032.hp967781, r := 332249, t := 533730, hrt := by decide, hc1 := Block76032.hc1967781, hpExp := Block76032.hpExp967781, ht := by decide },
  { original := ⟨76097, by norm_num⟩, p := 967787, hp := Block76032.hp967787, r := 62476, t := 571157, hrt := by decide, hc1 := Block76032.hc1967787, hpExp := Block76032.hpExp967787, ht := by decide },
  { original := ⟨76098, by norm_num⟩, p := 967819, hp := Block76032.hp967819, r := 119358, t := 307748, hrt := by decide, hc1 := Block76032.hc1967819, hpExp := Block76032.hpExp967819, ht := by decide },
  { original := ⟨76099, by norm_num⟩, p := 967831, hp := Block76032.hp967831, r := 131756, t := 244997, hrt := by decide, hc1 := Block76032.hc1967831, hpExp := Block76032.hpExp967831, ht := by decide },
  { original := ⟨76100, by norm_num⟩, p := 967831, hp := Block76032.hp967831, r := 535550, t := 733340, hrt := by decide, hc1 := Block76032.hc1967831, hpExp := Block76032.hpExp967831, ht := by decide },
  { original := ⟨76101, by norm_num⟩, p := 967831, hp := Block76032.hp967831, r := 616975, t := 957325, hrt := by decide, hc1 := Block76032.hc1967831, hpExp := Block76032.hpExp967831, ht := by decide },
  { original := ⟨76102, by norm_num⟩, p := 967859, hp := Block76032.hp967859, r := 339600, t := 875873, hrt := by decide, hc1 := Block76032.hc1967859, hpExp := Block76032.hpExp967859, ht := by decide },
  { original := ⟨76103, by norm_num⟩, p := 967859, hp := Block76032.hp967859, r := 459585, t := 439621, hrt := by decide, hc1 := Block76032.hc1967859, hpExp := Block76032.hpExp967859, ht := by decide },
  { original := ⟨76104, by norm_num⟩, p := 967859, hp := Block76032.hp967859, r := 490680, t := 620224, hrt := by decide, hc1 := Block76032.hc1967859, hpExp := Block76032.hpExp967859, ht := by decide },
  { original := ⟨76105, by norm_num⟩, p := 967873, hp := Block76032.hp967873, r := 373157, t := 617886, hrt := by decide, hc1 := Block76032.hc1967873, hpExp := Block76032.hpExp967873, ht := by decide },
  { original := ⟨76106, by norm_num⟩, p := 967873, hp := Block76032.hp967873, r := 417507, t := 559102, hrt := by decide, hc1 := Block76032.hc1967873, hpExp := Block76032.hpExp967873, ht := by decide },
  { original := ⟨76107, by norm_num⟩, p := 967873, hp := Block76032.hp967873, r := 714984, t := 758758, hrt := by decide, hc1 := Block76032.hc1967873, hpExp := Block76032.hpExp967873, ht := by decide },
  { original := ⟨76108, by norm_num⟩, p := 967877, hp := Block76032.hp967877, r := 5460, t := 642931, hrt := by decide, hc1 := Block76032.hc1967877, hpExp := Block76032.hpExp967877, ht := by decide },
  { original := ⟨76109, by norm_num⟩, p := 967919, hp := Block76032.hp967919, r := 171891, t := 2354, hrt := by decide, hc1 := Block76032.hc1967919, hpExp := Block76032.hpExp967919, ht := by decide },
  { original := ⟨76110, by norm_num⟩, p := 967919, hp := Block76032.hp967919, r := 320768, t := 540547, hrt := by decide, hc1 := Block76032.hc1967919, hpExp := Block76032.hpExp967919, ht := by decide },
  { original := ⟨76111, by norm_num⟩, p := 967919, hp := Block76032.hp967919, r := 966175, t := 425018, hrt := by decide, hc1 := Block76032.hc1967919, hpExp := Block76032.hpExp967919, ht := by decide },
  { original := ⟨76112, by norm_num⟩, p := 967951, hp := Block76032.hp967951, r := 903424, t := 86107, hrt := by decide, hc1 := Block76032.hc1967951, hpExp := Block76032.hpExp967951, ht := by decide },
  { original := ⟨76113, by norm_num⟩, p := 967961, hp := Block76032.hp967961, r := 55558, t := 900771, hrt := by decide, hc1 := Block76032.hc1967961, hpExp := Block76032.hpExp967961, ht := by decide },
  { original := ⟨76114, by norm_num⟩, p := 967961, hp := Block76032.hp967961, r := 324234, t := 600113, hrt := by decide, hc1 := Block76032.hc1967961, hpExp := Block76032.hpExp967961, ht := by decide },
  { original := ⟨76115, by norm_num⟩, p := 967961, hp := Block76032.hp967961, r := 593349, t := 435038, hrt := by decide, hc1 := Block76032.hc1967961, hpExp := Block76032.hpExp967961, ht := by decide },
  { original := ⟨76116, by norm_num⟩, p := 967979, hp := Block76032.hp967979, r := 598701, t := 769231, hrt := by decide, hc1 := Block76032.hc1967979, hpExp := Block76032.hpExp967979, ht := by decide },
  { original := ⟨76117, by norm_num⟩, p := 967979, hp := Block76032.hp967979, r := 664015, t := 629378, hrt := by decide, hc1 := Block76032.hc1967979, hpExp := Block76032.hpExp967979, ht := by decide },
  { original := ⟨76118, by norm_num⟩, p := 967979, hp := Block76032.hp967979, r := 839553, t := 537349, hrt := by decide, hc1 := Block76032.hc1967979, hpExp := Block76032.hpExp967979, ht := by decide },
  { original := ⟨76119, by norm_num⟩, p := 967999, hp := Block76032.hp967999, r := 457209, t := 849910, hrt := by decide, hc1 := Block76032.hc1967999, hpExp := Block76032.hpExp967999, ht := by decide },
  { original := ⟨76120, by norm_num⟩, p := 968003, hp := Block76032.hp968003, r := 76895, t := 124032, hrt := by decide, hc1 := Block76032.hc1968003, hpExp := Block76032.hpExp968003, ht := by decide },
  { original := ⟨76121, by norm_num⟩, p := 968003, hp := Block76032.hp968003, r := 77916, t := 449166, hrt := by decide, hc1 := Block76032.hc1968003, hpExp := Block76032.hpExp968003, ht := by decide },
  { original := ⟨76122, by norm_num⟩, p := 968003, hp := Block76032.hp968003, r := 701445, t := 394805, hrt := by decide, hc1 := Block76032.hc1968003, hpExp := Block76032.hpExp968003, ht := by decide },
  { original := ⟨76123, by norm_num⟩, p := 968021, hp := Block76032.hp968021, r := 377815, t := 379424, hrt := by decide, hc1 := Block76032.hc1968021, hpExp := Block76032.hpExp968021, ht := by decide },
  { original := ⟨76124, by norm_num⟩, p := 968027, hp := Block76032.hp968027, r := 778744, t := 865282, hrt := by decide, hc1 := Block76032.hc1968027, hpExp := Block76032.hpExp968027, ht := by decide },
  { original := ⟨76125, by norm_num⟩, p := 968041, hp := Block76032.hp968041, r := 117109, t := 32151, hrt := by decide, hc1 := Block76032.hc1968041, hpExp := Block76032.hpExp968041, ht := by decide },
  { original := ⟨76126, by norm_num⟩, p := 968041, hp := Block76032.hp968041, r := 491458, t := 690361, hrt := by decide, hc1 := Block76032.hc1968041, hpExp := Block76032.hpExp968041, ht := by decide },
  { original := ⟨76127, by norm_num⟩, p := 968041, hp := Block76032.hp968041, r := 852075, t := 245529, hrt := by decide, hc1 := Block76032.hc1968041, hpExp := Block76032.hpExp968041, ht := by decide },
  { original := ⟨76128, by norm_num⟩, p := 968089, hp := Block76032.hp968089, r := 607863, t := 947869, hrt := by decide, hc1 := Block76032.hc1968089, hpExp := Block76032.hpExp968089, ht := by decide },
  { original := ⟨76129, by norm_num⟩, p := 968101, hp := Block76032.hp968101, r := 96614, t := 659538, hrt := by decide, hc1 := Block76032.hc1968101, hpExp := Block76032.hpExp968101, ht := by decide },
  { original := ⟨76130, by norm_num⟩, p := 968101, hp := Block76032.hp968101, r := 366577, t := 203083, hrt := by decide, hc1 := Block76032.hc1968101, hpExp := Block76032.hpExp968101, ht := by decide },
  { original := ⟨76131, by norm_num⟩, p := 968101, hp := Block76032.hp968101, r := 938923, t := 105480, hrt := by decide, hc1 := Block76032.hc1968101, hpExp := Block76032.hpExp968101, ht := by decide },
  { original := ⟨76132, by norm_num⟩, p := 968117, hp := Block76032.hp968117, r := 207517, t := 144991, hrt := by decide, hc1 := Block76032.hc1968117, hpExp := Block76032.hpExp968117, ht := by decide },
  { original := ⟨76133, by norm_num⟩, p := 968117, hp := Block76032.hp968117, r := 583526, t := 90758, hrt := by decide, hc1 := Block76032.hc1968117, hpExp := Block76032.hpExp968117, ht := by decide },
  { original := ⟨76134, by norm_num⟩, p := 968117, hp := Block76032.hp968117, r := 836953, t := 732368, hrt := by decide, hc1 := Block76032.hc1968117, hpExp := Block76032.hpExp968117, ht := by decide },
  { original := ⟨76135, by norm_num⟩, p := 968147, hp := Block76032.hp968147, r := 571483, t := 428540, hrt := by decide, hc1 := Block76032.hc1968147, hpExp := Block76032.hpExp968147, ht := by decide },
  { original := ⟨76136, by norm_num⟩, p := 968159, hp := Block76032.hp968159, r := 723642, t := 387735, hrt := by decide, hc1 := Block76032.hc1968159, hpExp := Block76032.hpExp968159, ht := by decide },
  { original := ⟨76137, by norm_num⟩, p := 968173, hp := Block76032.hp968173, r := 460797, t := 571314, hrt := by decide, hc1 := Block76032.hc1968173, hpExp := Block76032.hpExp968173, ht := by decide },
  { original := ⟨76138, by norm_num⟩, p := 968197, hp := Block76032.hp968197, r := 263078, t := 291777, hrt := by decide, hc1 := Block76032.hc1968197, hpExp := Block76032.hpExp968197, ht := by decide },
  { original := ⟨76139, by norm_num⟩, p := 968197, hp := Block76032.hp968197, r := 668490, t := 153719, hrt := by decide, hc1 := Block76032.hc1968197, hpExp := Block76032.hpExp968197, ht := by decide },
  { original := ⟨76140, by norm_num⟩, p := 968197, hp := Block76032.hp968197, r := 961931, t := 522701, hrt := by decide, hc1 := Block76032.hc1968197, hpExp := Block76032.hpExp968197, ht := by decide },
  { original := ⟨76141, by norm_num⟩, p := 968213, hp := Block76032.hp968213, r := 835741, t := 850022, hrt := by decide, hc1 := Block76032.hc1968213, hpExp := Block76032.hpExp968213, ht := by decide },
  { original := ⟨76142, by norm_num⟩, p := 968237, hp := Block76032.hp968237, r := 475821, t := 346586, hrt := by decide, hc1 := Block76032.hc1968237, hpExp := Block76032.hpExp968237, ht := by decide },
  { original := ⟨76143, by norm_num⟩, p := 968239, hp := Block76032.hp968239, r := 460599, t := 279722, hrt := by decide, hc1 := Block76032.hc1968239, hpExp := Block76032.hpExp968239, ht := by decide },
  { original := ⟨76144, by norm_num⟩, p := 968239, hp := Block76032.hp968239, r := 755479, t := 632829, hrt := by decide, hc1 := Block76032.hc1968239, hpExp := Block76032.hpExp968239, ht := by decide },
  { original := ⟨76145, by norm_num⟩, p := 968239, hp := Block76032.hp968239, r := 763793, t := 55688, hrt := by decide, hc1 := Block76032.hc1968239, hpExp := Block76032.hpExp968239, ht := by decide },
  { original := ⟨76146, by norm_num⟩, p := 968273, hp := Block76032.hp968273, r := 401012, t := 789488, hrt := by decide, hc1 := Block76032.hc1968273, hpExp := Block76032.hpExp968273, ht := by decide },
  { original := ⟨76147, by norm_num⟩, p := 968291, hp := Block76032.hp968291, r := 199141, t := 939685, hrt := by decide, hc1 := Block76032.hc1968291, hpExp := Block76032.hpExp968291, ht := by decide },
  { original := ⟨76148, by norm_num⟩, p := 968329, hp := Block76032.hp968329, r := 665516, t := 444240, hrt := by decide, hc1 := Block76032.hc1968329, hpExp := Block76032.hpExp968329, ht := by decide },
  { original := ⟨76149, by norm_num⟩, p := 968333, hp := Block76032.hp968333, r := 540302, t := 38993, hrt := by decide, hc1 := Block76032.hc1968333, hpExp := Block76032.hpExp968333, ht := by decide },
  { original := ⟨76150, by norm_num⟩, p := 968353, hp := Block76032.hp968353, r := 222371, t := 538933, hrt := by decide, hc1 := Block76032.hc1968353, hpExp := Block76032.hpExp968353, ht := by decide },
  { original := ⟨76151, by norm_num⟩, p := 968377, hp := Block76032.hp968377, r := 371435, t := 29225, hrt := by decide, hc1 := Block76032.hc1968377, hpExp := Block76032.hpExp968377, ht := by decide },
  { original := ⟨76152, by norm_num⟩, p := 968381, hp := Block76032.hp968381, r := 215720, t := 19595, hrt := by decide, hc1 := Block76032.hc1968381, hpExp := Block76032.hpExp968381, ht := by decide },
  { original := ⟨76153, by norm_num⟩, p := 968381, hp := Block76032.hp968381, r := 444050, t := 137984, hrt := by decide, hc1 := Block76032.hc1968381, hpExp := Block76032.hpExp968381, ht := by decide },
  { original := ⟨76154, by norm_num⟩, p := 968381, hp := Block76032.hp968381, r := 826789, t := 810802, hrt := by decide, hc1 := Block76032.hc1968381, hpExp := Block76032.hpExp968381, ht := by decide },
  { original := ⟨76155, by norm_num⟩, p := 968389, hp := Block76032.hp968389, r := 618917, t := 850314, hrt := by decide, hc1 := Block76032.hc1968389, hpExp := Block76032.hpExp968389, ht := by decide },
  { original := ⟨76156, by norm_num⟩, p := 968419, hp := Block76032.hp968419, r := 100657, t := 70527, hrt := by decide, hc1 := Block76032.hc1968419, hpExp := Block76032.hpExp968419, ht := by decide },
  { original := ⟨76157, by norm_num⟩, p := 968419, hp := Block76032.hp968419, r := 193017, t := 650419, hrt := by decide, hc1 := Block76032.hc1968419, hpExp := Block76032.hpExp968419, ht := by decide },
  { original := ⟨76158, by norm_num⟩, p := 968419, hp := Block76032.hp968419, r := 814080, t := 247473, hrt := by decide, hc1 := Block76032.hc1968419, hpExp := Block76032.hpExp968419, ht := by decide },
  { original := ⟨76159, by norm_num⟩, p := 968423, hp := Block76032.hp968423, r := 460782, t := 350675, hrt := by decide, hc1 := Block76032.hc1968423, hpExp := Block76032.hpExp968423, ht := by decide },
  { original := ⟨76160, by norm_num⟩, p := 968423, hp := Block76032.hp968423, r := 812040, t := 463518, hrt := by decide, hc1 := Block76032.hc1968423, hpExp := Block76032.hpExp968423, ht := by decide },
  { original := ⟨76161, by norm_num⟩, p := 968423, hp := Block76032.hp968423, r := 929071, t := 154230, hrt := by decide, hc1 := Block76032.hc1968423, hpExp := Block76032.hpExp968423, ht := by decide },
  { original := ⟨76162, by norm_num⟩, p := 968431, hp := Block76032.hp968431, r := 645391, t := 240768, hrt := by decide, hc1 := Block76032.hc1968431, hpExp := Block76032.hpExp968431, ht := by decide },
  { original := ⟨76163, by norm_num⟩, p := 968437, hp := Block76032.hp968437, r := 672139, t := 691076, hrt := by decide, hc1 := Block76032.hc1968437, hpExp := Block76032.hpExp968437, ht := by decide },
  { original := ⟨76164, by norm_num⟩, p := 968467, hp := Block76032.hp968467, r := 113570, t := 297833, hrt := by decide, hc1 := Block76032.hc1968467, hpExp := Block76032.hpExp968467, ht := by decide },
  { original := ⟨76165, by norm_num⟩, p := 968467, hp := Block76032.hp968467, r := 159729, t := 556610, hrt := by decide, hc1 := Block76032.hc1968467, hpExp := Block76032.hpExp968467, ht := by decide },
  { original := ⟨76166, by norm_num⟩, p := 968467, hp := Block76032.hp968467, r := 886359, t := 114024, hrt := by decide, hc1 := Block76032.hc1968467, hpExp := Block76032.hpExp968467, ht := by decide },
  { original := ⟨76167, by norm_num⟩, p := 968479, hp := Block76032.hp968479, r := 585826, t := 412197, hrt := by decide, hc1 := Block76032.hc1968479, hpExp := Block76032.hpExp968479, ht := by decide },
  { original := ⟨76168, by norm_num⟩, p := 968501, hp := Block76032.hp968501, r := 858782, t := 439740, hrt := by decide, hc1 := Block76032.hc1968501, hpExp := Block76032.hpExp968501, ht := by decide },
  { original := ⟨76169, by norm_num⟩, p := 968503, hp := Block76032.hp968503, r := 928610, t := 330391, hrt := by decide, hc1 := Block76032.hc1968503, hpExp := Block76032.hpExp968503, ht := by decide },
  { original := ⟨76170, by norm_num⟩, p := 968521, hp := Block76032.hp968521, r := 615818, t := 292204, hrt := by decide, hc1 := Block76032.hc1968521, hpExp := Block76032.hpExp968521, ht := by decide },
  { original := ⟨76171, by norm_num⟩, p := 968557, hp := Block76032.hp968557, r := 229047, t := 87513, hrt := by decide, hc1 := Block76032.hc1968557, hpExp := Block76032.hpExp968557, ht := by decide },
  { original := ⟨76172, by norm_num⟩, p := 968567, hp := Block76032.hp968567, r := 291386, t := 437867, hrt := by decide, hc1 := Block76032.hc1968567, hpExp := Block76032.hpExp968567, ht := by decide },
  { original := ⟨76173, by norm_num⟩, p := 968573, hp := Block76032.hp968573, r := 103732, t := 613292, hrt := by decide, hc1 := Block76032.hc1968573, hpExp := Block76032.hpExp968573, ht := by decide },
  { original := ⟨76174, by norm_num⟩, p := 968593, hp := Block76032.hp968593, r := 261622, t := 373125, hrt := by decide, hc1 := Block76032.hc1968593, hpExp := Block76032.hpExp968593, ht := by decide },
  { original := ⟨76175, by norm_num⟩, p := 968641, hp := Block76032.hp968641, r := 715184, t := 779968, hrt := by decide, hc1 := Block76032.hc1968641, hpExp := Block76032.hpExp968641, ht := by decide },
  { original := ⟨76176, by norm_num⟩, p := 968647, hp := Block76032.hp968647, r := 210910, t := 184179, hrt := by decide, hc1 := Block76032.hc1968647, hpExp := Block76032.hpExp968647, ht := by decide },
  { original := ⟨76177, by norm_num⟩, p := 968663, hp := Block76032.hp968663, r := 427620, t := 945213, hrt := by decide, hc1 := Block76032.hc1968663, hpExp := Block76032.hpExp968663, ht := by decide },
  { original := ⟨76178, by norm_num⟩, p := 968689, hp := Block76032.hp968689, r := 224041, t := 647811, hrt := by decide, hc1 := Block76032.hc1968689, hpExp := Block76032.hpExp968689, ht := by decide },
  { original := ⟨76179, by norm_num⟩, p := 968689, hp := Block76032.hp968689, r := 707816, t := 187965, hrt := by decide, hc1 := Block76032.hc1968689, hpExp := Block76032.hpExp968689, ht := by decide },
  { original := ⟨76180, by norm_num⟩, p := 968689, hp := Block76032.hp968689, r := 835725, t := 132913, hrt := by decide, hc1 := Block76032.hc1968689, hpExp := Block76032.hpExp968689, ht := by decide },
  { original := ⟨76181, by norm_num⟩, p := 968699, hp := Block76032.hp968699, r := 393453, t := 419591, hrt := by decide, hc1 := Block76032.hc1968699, hpExp := Block76032.hpExp968699, ht := by decide },
  { original := ⟨76182, by norm_num⟩, p := 968761, hp := Block76032.hp968761, r := 32312, t := 607014, hrt := by decide, hc1 := Block76032.hc1968761, hpExp := Block76032.hpExp968761, ht := by decide },
  { original := ⟨76183, by norm_num⟩, p := 968761, hp := Block76032.hp968761, r := 110594, t := 249247, hrt := by decide, hc1 := Block76032.hc1968761, hpExp := Block76032.hpExp968761, ht := by decide },
  { original := ⟨76184, by norm_num⟩, p := 968761, hp := Block76032.hp968761, r := 150331, t := 112500, hrt := by decide, hc1 := Block76032.hc1968761, hpExp := Block76032.hpExp968761, ht := by decide },
  { original := ⟨76185, by norm_num⟩, p := 968801, hp := Block76032.hp968801, r := 129815, t := 451097, hrt := by decide, hc1 := Block76032.hc1968801, hpExp := Block76032.hpExp968801, ht := by decide },
  { original := ⟨76186, by norm_num⟩, p := 968801, hp := Block76032.hp968801, r := 681695, t := 711403, hrt := by decide, hc1 := Block76032.hc1968801, hpExp := Block76032.hpExp968801, ht := by decide },
  { original := ⟨76187, by norm_num⟩, p := 968801, hp := Block76032.hp968801, r := 749626, t := 775102, hrt := by decide, hc1 := Block76032.hc1968801, hpExp := Block76032.hpExp968801, ht := by decide },
  { original := ⟨76188, by norm_num⟩, p := 968809, hp := Block76032.hp968809, r := 805386, t := 620435, hrt := by decide, hc1 := Block76032.hc1968809, hpExp := Block76032.hpExp968809, ht := by decide },
  { original := ⟨76189, by norm_num⟩, p := 968819, hp := Block76032.hp968819, r := 889024, t := 704678, hrt := by decide, hc1 := Block76032.hc1968819, hpExp := Block76032.hpExp968819, ht := by decide },
  { original := ⟨76190, by norm_num⟩, p := 968827, hp := Block76032.hp968827, r := 22772, t := 331381, hrt := by decide, hc1 := Block76032.hc1968827, hpExp := Block76032.hpExp968827, ht := by decide },
  { original := ⟨76191, by norm_num⟩, p := 968827, hp := Block76032.hp968827, r := 285775, t := 502919, hrt := by decide, hc1 := Block76032.hc1968827, hpExp := Block76032.hpExp968827, ht := by decide },
  { original := ⟨76192, by norm_num⟩, p := 968827, hp := Block76032.hp968827, r := 657114, t := 134527, hrt := by decide, hc1 := Block76032.hc1968827, hpExp := Block76032.hpExp968827, ht := by decide },
  { original := ⟨76193, by norm_num⟩, p := 968857, hp := Block76032.hp968857, r := 281227, t := 256112, hrt := by decide, hc1 := Block76032.hc1968857, hpExp := Block76032.hpExp968857, ht := by decide },
  { original := ⟨76194, by norm_num⟩, p := 968879, hp := Block76032.hp968879, r := 301113, t := 335418, hrt := by decide, hc1 := Block76032.hc1968879, hpExp := Block76032.hpExp968879, ht := by decide },
  { original := ⟨76195, by norm_num⟩, p := 968879, hp := Block76032.hp968879, r := 387811, t := 932088, hrt := by decide, hc1 := Block76032.hc1968879, hpExp := Block76032.hpExp968879, ht := by decide },
  { original := ⟨76196, by norm_num⟩, p := 968879, hp := Block76032.hp968879, r := 836311, t := 670252, hrt := by decide, hc1 := Block76032.hc1968879, hpExp := Block76032.hpExp968879, ht := by decide },
  { original := ⟨76197, by norm_num⟩, p := 968909, hp := Block76032.hp968909, r := 893724, t := 731960, hrt := by decide, hc1 := Block76032.hc1968909, hpExp := Block76032.hpExp968909, ht := by decide },
  { original := ⟨76198, by norm_num⟩, p := 968911, hp := Block76032.hp968911, r := 671382, t := 146050, hrt := by decide, hc1 := Block76032.hc1968911, hpExp := Block76032.hpExp968911, ht := by decide },
  { original := ⟨76199, by norm_num⟩, p := 968959, hp := Block76032.hp968959, r := 102485, t := 345661, hrt := by decide, hc1 := Block76032.hc1968959, hpExp := Block76032.hpExp968959, ht := by decide },
  { original := ⟨76200, by norm_num⟩, p := 968963, hp := Block76032.hp968963, r := 684878, t := 514985, hrt := by decide, hc1 := Block76032.hc1968963, hpExp := Block76032.hpExp968963, ht := by decide },
  { original := ⟨76201, by norm_num⟩, p := 969037, hp := Block76032.hp969037, r := 388126, t := 782172, hrt := by decide, hc1 := Block76032.hc1969037, hpExp := Block76032.hpExp969037, ht := by decide },
  { original := ⟨76202, by norm_num⟩, p := 969041, hp := Block76032.hp969041, r := 233202, t := 36893, hrt := by decide, hc1 := Block76032.hc1969041, hpExp := Block76032.hpExp969041, ht := by decide },
  { original := ⟨76203, by norm_num⟩, p := 969071, hp := Block76032.hp969071, r := 898299, t := 208480, hrt := by decide, hc1 := Block76032.hc1969071, hpExp := Block76032.hpExp969071, ht := by decide },
  { original := ⟨76204, by norm_num⟩, p := 969083, hp := Block76032.hp969083, r := 874223, t := 435037, hrt := by decide, hc1 := Block76032.hc1969083, hpExp := Block76032.hpExp969083, ht := by decide },
  { original := ⟨76205, by norm_num⟩, p := 969109, hp := Block76032.hp969109, r := 443591, t := 680391, hrt := by decide, hc1 := Block76032.hc1969109, hpExp := Block76032.hpExp969109, ht := by decide },
  { original := ⟨76206, by norm_num⟩, p := 969109, hp := Block76032.hp969109, r := 525597, t := 320114, hrt := by decide, hc1 := Block76032.hc1969109, hpExp := Block76032.hpExp969109, ht := by decide },
  { original := ⟨76207, by norm_num⟩, p := 969109, hp := Block76032.hp969109, r := 575876, t := 937713, hrt := by decide, hc1 := Block76032.hc1969109, hpExp := Block76032.hpExp969109, ht := by decide },
  { original := ⟨76208, by norm_num⟩, p := 969139, hp := Block76032.hp969139, r := 879583, t := 543103, hrt := by decide, hc1 := Block76032.hc1969139, hpExp := Block76032.hpExp969139, ht := by decide },
  { original := ⟨76209, by norm_num⟩, p := 969167, hp := Block76032.hp969167, r := 902529, t := 866462, hrt := by decide, hc1 := Block76032.hc1969167, hpExp := Block76032.hpExp969167, ht := by decide },
  { original := ⟨76210, by norm_num⟩, p := 969181, hp := Block76032.hp969181, r := 259015, t := 428501, hrt := by decide, hc1 := Block76032.hc1969181, hpExp := Block76032.hpExp969181, ht := by decide },
  { original := ⟨76211, by norm_num⟩, p := 969233, hp := Block76032.hp969233, r := 201976, t := 34801, hrt := by decide, hc1 := Block76032.hc1969233, hpExp := Block76032.hpExp969233, ht := by decide },
  { original := ⟨76212, by norm_num⟩, p := 969233, hp := Block76032.hp969233, r := 807694, t := 506047, hrt := by decide, hc1 := Block76032.hc1969233, hpExp := Block76032.hpExp969233, ht := by decide },
  { original := ⟨76213, by norm_num⟩, p := 969233, hp := Block76032.hp969233, r := 850502, t := 428385, hrt := by decide, hc1 := Block76032.hc1969233, hpExp := Block76032.hpExp969233, ht := by decide },
  { original := ⟨76214, by norm_num⟩, p := 969239, hp := Block76032.hp969239, r := 645518, t := 432858, hrt := by decide, hc1 := Block76032.hc1969239, hpExp := Block76032.hpExp969239, ht := by decide },
  { original := ⟨76215, by norm_num⟩, p := 969253, hp := Block76032.hp969253, r := 154956, t := 507500, hrt := by decide, hc1 := Block76032.hc1969253, hpExp := Block76032.hpExp969253, ht := by decide },
  { original := ⟨76216, by norm_num⟩, p := 969259, hp := Block76032.hp969259, r := 949276, t := 801400, hrt := by decide, hc1 := Block76032.hc1969259, hpExp := Block76032.hpExp969259, ht := by decide },
  { original := ⟨76217, by norm_num⟩, p := 969271, hp := Block76032.hp969271, r := 242983, t := 495119, hrt := by decide, hc1 := Block76032.hc1969271, hpExp := Block76032.hpExp969271, ht := by decide },
  { original := ⟨76218, by norm_num⟩, p := 969301, hp := Block76032.hp969301, r := 708787, t := 260915, hrt := by decide, hc1 := Block76032.hc1969301, hpExp := Block76032.hpExp969301, ht := by decide },
  { original := ⟨76219, by norm_num⟩, p := 969359, hp := Block76032.hp969359, r := 480130, t := 544846, hrt := by decide, hc1 := Block76032.hc1969359, hpExp := Block76032.hpExp969359, ht := by decide },
  { original := ⟨76220, by norm_num⟩, p := 969403, hp := Block76032.hp969403, r := 633541, t := 565133, hrt := by decide, hc1 := Block76032.hc1969403, hpExp := Block76032.hpExp969403, ht := by decide },
  { original := ⟨76221, by norm_num⟩, p := 969407, hp := Block76032.hp969407, r := 217807, t := 836901, hrt := by decide, hc1 := Block76032.hc1969407, hpExp := Block76032.hpExp969407, ht := by decide },
  { original := ⟨76222, by norm_num⟩, p := 969407, hp := Block76032.hp969407, r := 264432, t := 657901, hrt := by decide, hc1 := Block76032.hc1969407, hpExp := Block76032.hpExp969407, ht := by decide },
  { original := ⟨76223, by norm_num⟩, p := 969407, hp := Block76032.hp969407, r := 502247, t := 444012, hrt := by decide, hc1 := Block76032.hc1969407, hpExp := Block76032.hpExp969407, ht := by decide },
  { original := ⟨76224, by norm_num⟩, p := 969421, hp := Block76032.hp969421, r := 485155, t := 813258, hrt := by decide, hc1 := Block76032.hc1969421, hpExp := Block76032.hpExp969421, ht := by decide },
  { original := ⟨76225, by norm_num⟩, p := 969433, hp := Block76032.hp969433, r := 950103, t := 889936, hrt := by decide, hc1 := Block76032.hc1969433, hpExp := Block76032.hpExp969433, ht := by decide },
  { original := ⟨76226, by norm_num⟩, p := 969443, hp := Block76032.hp969443, r := 80005, t := 818077, hrt := by decide, hc1 := Block76032.hc1969443, hpExp := Block76032.hpExp969443, ht := by decide },
  { original := ⟨76227, by norm_num⟩, p := 969443, hp := Block76032.hp969443, r := 232890, t := 17327, hrt := by decide, hc1 := Block76032.hc1969443, hpExp := Block76032.hpExp969443, ht := by decide },
  { original := ⟨76228, by norm_num⟩, p := 969443, hp := Block76032.hp969443, r := 525792, t := 134039, hrt := by decide, hc1 := Block76032.hc1969443, hpExp := Block76032.hpExp969443, ht := by decide },
  { original := ⟨76229, by norm_num⟩, p := 969461, hp := Block76032.hp969461, r := 89053, t := 287086, hrt := by decide, hc1 := Block76032.hc1969461, hpExp := Block76032.hpExp969461, ht := by decide },
  { original := ⟨76230, by norm_num⟩, p := 969461, hp := Block76032.hp969461, r := 572162, t := 756570, hrt := by decide, hc1 := Block76032.hc1969461, hpExp := Block76032.hpExp969461, ht := by decide },
  { original := ⟨76231, by norm_num⟩, p := 969461, hp := Block76032.hp969461, r := 906940, t := 895266, hrt := by decide, hc1 := Block76032.hc1969461, hpExp := Block76032.hpExp969461, ht := by decide },
  { original := ⟨76232, by norm_num⟩, p := 969467, hp := Block76032.hp969467, r := 56308, t := 490789, hrt := by decide, hc1 := Block76032.hc1969467, hpExp := Block76032.hpExp969467, ht := by decide },
  { original := ⟨76233, by norm_num⟩, p := 969467, hp := Block76032.hp969467, r := 357289, t := 417899, hrt := by decide, hc1 := Block76032.hc1969467, hpExp := Block76032.hpExp969467, ht := by decide },
  { original := ⟨76234, by norm_num⟩, p := 969467, hp := Block76032.hp969467, r := 875361, t := 60779, hrt := by decide, hc1 := Block76032.hc1969467, hpExp := Block76032.hpExp969467, ht := by decide },
  { original := ⟨76235, by norm_num⟩, p := 969497, hp := Block76032.hp969497, r := 247173, t := 236718, hrt := by decide, hc1 := Block76032.hc1969497, hpExp := Block76032.hpExp969497, ht := by decide },
  { original := ⟨76236, by norm_num⟩, p := 969503, hp := Block76032.hp969503, r := 184627, t := 563819, hrt := by decide, hc1 := Block76032.hc1969503, hpExp := Block76032.hpExp969503, ht := by decide },
  { original := ⟨76237, by norm_num⟩, p := 969503, hp := Block76032.hp969503, r := 662384, t := 757581, hrt := by decide, hc1 := Block76032.hc1969503, hpExp := Block76032.hpExp969503, ht := by decide },
  { original := ⟨76238, by norm_num⟩, p := 969503, hp := Block76032.hp969503, r := 777433, t := 617606, hrt := by decide, hc1 := Block76032.hc1969503, hpExp := Block76032.hpExp969503, ht := by decide },
  { original := ⟨76239, by norm_num⟩, p := 969509, hp := Block76032.hp969509, r := 244296, t := 39072, hrt := by decide, hc1 := Block76032.hc1969509, hpExp := Block76032.hpExp969509, ht := by decide },
  { original := ⟨76240, by norm_num⟩, p := 969533, hp := Block76032.hp969533, r := 307170, t := 538699, hrt := by decide, hc1 := Block76032.hc1969533, hpExp := Block76032.hpExp969533, ht := by decide },
  { original := ⟨76241, by norm_num⟩, p := 969593, hp := Block76032.hp969593, r := 356634, t := 259857, hrt := by decide, hc1 := Block76032.hc1969593, hpExp := Block76032.hpExp969593, ht := by decide },
  { original := ⟨76242, by norm_num⟩, p := 969593, hp := Block76032.hp969593, r := 385177, t := 940104, hrt := by decide, hc1 := Block76032.hc1969593, hpExp := Block76032.hpExp969593, ht := by decide },
  { original := ⟨76243, by norm_num⟩, p := 969593, hp := Block76032.hp969593, r := 515371, t := 739225, hrt := by decide, hc1 := Block76032.hc1969593, hpExp := Block76032.hpExp969593, ht := by decide },
  { original := ⟨76244, by norm_num⟩, p := 969599, hp := Block76032.hp969599, r := 100927, t := 772970, hrt := by decide, hc1 := Block76032.hc1969599, hpExp := Block76032.hpExp969599, ht := by decide },
  { original := ⟨76245, by norm_num⟩, p := 969641, hp := Block76032.hp969641, r := 534426, t := 234867, hrt := by decide, hc1 := Block76032.hc1969641, hpExp := Block76032.hpExp969641, ht := by decide },
  { original := ⟨76246, by norm_num⟩, p := 969667, hp := Block76032.hp969667, r := 21292, t := 543511, hrt := by decide, hc1 := Block76032.hc1969667, hpExp := Block76032.hpExp969667, ht := by decide },
  { original := ⟨76247, by norm_num⟩, p := 969667, hp := Block76032.hp969667, r := 382846, t := 60687, hrt := by decide, hc1 := Block76032.hc1969667, hpExp := Block76032.hpExp969667, ht := by decide },
  { original := ⟨76248, by norm_num⟩, p := 969667, hp := Block76032.hp969667, r := 573335, t := 365469, hrt := by decide, hc1 := Block76032.hc1969667, hpExp := Block76032.hpExp969667, ht := by decide },
  { original := ⟨76249, by norm_num⟩, p := 969671, hp := Block76032.hp969671, r := 487231, t := 437768, hrt := by decide, hc1 := Block76032.hc1969671, hpExp := Block76032.hpExp969671, ht := by decide },
  { original := ⟨76250, by norm_num⟩, p := 969679, hp := Block76032.hp969679, r := 69883, t := 495805, hrt := by decide, hc1 := Block76032.hc1969679, hpExp := Block76032.hpExp969679, ht := by decide },
  { original := ⟨76251, by norm_num⟩, p := 969679, hp := Block76032.hp969679, r := 382088, t := 335622, hrt := by decide, hc1 := Block76032.hc1969679, hpExp := Block76032.hpExp969679, ht := by decide },
  { original := ⟨76252, by norm_num⟩, p := 969679, hp := Block76032.hp969679, r := 562531, t := 138252, hrt := by decide, hc1 := Block76032.hc1969679, hpExp := Block76032.hpExp969679, ht := by decide },
  { original := ⟨76253, by norm_num⟩, p := 969719, hp := Block76032.hp969719, r := 93470, t := 154769, hrt := by decide, hc1 := Block76032.hc1969719, hpExp := Block76032.hpExp969719, ht := by decide },
  { original := ⟨76254, by norm_num⟩, p := 969719, hp := Block76032.hp969719, r := 217788, t := 669970, hrt := by decide, hc1 := Block76032.hc1969719, hpExp := Block76032.hpExp969719, ht := by decide },
  { original := ⟨76255, by norm_num⟩, p := 969719, hp := Block76032.hp969719, r := 947367, t := 144980, hrt := by decide, hc1 := Block76032.hc1969719, hpExp := Block76032.hpExp969719, ht := by decide },
  { original := ⟨76256, by norm_num⟩, p := 969757, hp := Block76032.hp969757, r := 499464, t := 231645, hrt := by decide, hc1 := Block76032.hc1969757, hpExp := Block76032.hpExp969757, ht := by decide },
  { original := ⟨76257, by norm_num⟩, p := 969791, hp := Block76032.hp969791, r := 137685, t := 206035, hrt := by decide, hc1 := Block76032.hc1969791, hpExp := Block76032.hpExp969791, ht := by decide },
  { original := ⟨76258, by norm_num⟩, p := 969797, hp := Block76032.hp969797, r := 75575, t := 211816, hrt := by decide, hc1 := Block76032.hc1969797, hpExp := Block76032.hpExp969797, ht := by decide },
  { original := ⟨76259, by norm_num⟩, p := 969797, hp := Block76032.hp969797, r := 168629, t := 394700, hrt := by decide, hc1 := Block76032.hc1969797, hpExp := Block76032.hpExp969797, ht := by decide },
  { original := ⟨76260, by norm_num⟩, p := 969797, hp := Block76032.hp969797, r := 903084, t := 363281, hrt := by decide, hc1 := Block76032.hc1969797, hpExp := Block76032.hpExp969797, ht := by decide },
  { original := ⟨76261, by norm_num⟩, p := 969863, hp := Block76032.hp969863, r := 793584, t := 86901, hrt := by decide, hc1 := Block76032.hc1969863, hpExp := Block76032.hpExp969863, ht := by decide },
  { original := ⟨76262, by norm_num⟩, p := 969869, hp := Block76032.hp969869, r := 81236, t := 168857, hrt := by decide, hc1 := Block76032.hc1969869, hpExp := Block76032.hpExp969869, ht := by decide },
  { original := ⟨76263, by norm_num⟩, p := 969877, hp := Block76032.hp969877, r := 687821, t := 951286, hrt := by decide, hc1 := Block76032.hc1969877, hpExp := Block76032.hpExp969877, ht := by decide },
  { original := ⟨76264, by norm_num⟩, p := 969889, hp := Block76032.hp969889, r := 165564, t := 307455, hrt := by decide, hc1 := Block76032.hc1969889, hpExp := Block76032.hpExp969889, ht := by decide },
  { original := ⟨76265, by norm_num⟩, p := 969889, hp := Block76032.hp969889, r := 287964, t := 329665, hrt := by decide, hc1 := Block76032.hc1969889, hpExp := Block76032.hpExp969889, ht := by decide },
  { original := ⟨76266, by norm_num⟩, p := 969889, hp := Block76032.hp969889, r := 646562, t := 332769, hrt := by decide, hc1 := Block76032.hc1969889, hpExp := Block76032.hpExp969889, ht := by decide },
  { original := ⟨76267, by norm_num⟩, p := 969911, hp := Block76032.hp969911, r := 634294, t := 208640, hrt := by decide, hc1 := Block76032.hc1969911, hpExp := Block76032.hpExp969911, ht := by decide },
  { original := ⟨76268, by norm_num⟩, p := 969919, hp := Block76032.hp969919, r := 52996, t := 612373, hrt := by decide, hc1 := Block76032.hc1969919, hpExp := Block76032.hpExp969919, ht := by decide },
  { original := ⟨76269, by norm_num⟩, p := 969923, hp := Block76032.hp969923, r := 147537, t := 301287, hrt := by decide, hc1 := Block76032.hc1969923, hpExp := Block76032.hpExp969923, ht := by decide },
  { original := ⟨76270, by norm_num⟩, p := 969923, hp := Block76032.hp969923, r := 164431, t := 675496, hrt := by decide, hc1 := Block76032.hc1969923, hpExp := Block76032.hpExp969923, ht := by decide },
  { original := ⟨76271, by norm_num⟩, p := 969923, hp := Block76032.hp969923, r := 871449, t := 963063, hrt := by decide, hc1 := Block76032.hc1969923, hpExp := Block76032.hpExp969923, ht := by decide },
  { original := ⟨76272, by norm_num⟩, p := 969929, hp := Block76032.hp969929, r := 422823, t := 892402, hrt := by decide, hc1 := Block76032.hc1969929, hpExp := Block76032.hpExp969929, ht := by decide },
  { original := ⟨76273, by norm_num⟩, p := 969977, hp := Block76032.hp969977, r := 245718, t := 436929, hrt := by decide, hc1 := Block76032.hc1969977, hpExp := Block76032.hpExp969977, ht := by decide },
  { original := ⟨76274, by norm_num⟩, p := 970027, hp := Block76032.hp970027, r := 239772, t := 200441, hrt := by decide, hc1 := Block76032.hc1970027, hpExp := Block76032.hpExp970027, ht := by decide },
  { original := ⟨76275, by norm_num⟩, p := 970027, hp := Block76032.hp970027, r := 405747, t := 809632, hrt := by decide, hc1 := Block76032.hc1970027, hpExp := Block76032.hpExp970027, ht := by decide },
  { original := ⟨76276, by norm_num⟩, p := 970027, hp := Block76032.hp970027, r := 505850, t := 929981, hrt := by decide, hc1 := Block76032.hc1970027, hpExp := Block76032.hpExp970027, ht := by decide },
  { original := ⟨76277, by norm_num⟩, p := 970031, hp := Block76032.hp970031, r := 153083, t := 646347, hrt := by decide, hc1 := Block76032.hc1970031, hpExp := Block76032.hpExp970031, ht := by decide },
  { original := ⟨76278, by norm_num⟩, p := 970043, hp := Block76032.hp970043, r := 352963, t := 435620, hrt := by decide, hc1 := Block76032.hc1970043, hpExp := Block76032.hpExp970043, ht := by decide },
  { original := ⟨76279, by norm_num⟩, p := 970061, hp := Block76032.hp970061, r := 428893, t := 19603, hrt := by decide, hc1 := Block76032.hc1970061, hpExp := Block76032.hpExp970061, ht := by decide },
  { original := ⟨76280, by norm_num⟩, p := 970063, hp := Block76032.hp970063, r := 367796, t := 117472, hrt := by decide, hc1 := Block76032.hc1970063, hpExp := Block76032.hpExp970063, ht := by decide },
  { original := ⟨76281, by norm_num⟩, p := 970069, hp := Block76032.hp970069, r := 23799, t := 578556, hrt := by decide, hc1 := Block76032.hc1970069, hpExp := Block76032.hpExp970069, ht := by decide },
  { original := ⟨76282, by norm_num⟩, p := 970069, hp := Block76032.hp970069, r := 287284, t := 598951, hrt := by decide, hc1 := Block76032.hc1970069, hpExp := Block76032.hpExp970069, ht := by decide },
  { original := ⟨76283, by norm_num⟩, p := 970069, hp := Block76032.hp970069, r := 898382, t := 762631, hrt := by decide, hc1 := Block76032.hc1970069, hpExp := Block76032.hpExp970069, ht := by decide },
  { original := ⟨76284, by norm_num⟩, p := 970087, hp := Block76032.hp970087, r := 69061, t := 591179, hrt := by decide, hc1 := Block76032.hc1970087, hpExp := Block76032.hpExp970087, ht := by decide },
  { original := ⟨76285, by norm_num⟩, p := 970087, hp := Block76032.hp970087, r := 439895, t := 271496, hrt := by decide, hc1 := Block76032.hc1970087, hpExp := Block76032.hpExp970087, ht := by decide },
  { original := ⟨76286, by norm_num⟩, p := 970087, hp := Block76032.hp970087, r := 826191, t := 107412, hrt := by decide, hc1 := Block76032.hc1970087, hpExp := Block76032.hpExp970087, ht := by decide },
  { original := ⟨76287, by norm_num⟩, p := 970091, hp := Block76032.hp970091, r := 199278, t := 760903, hrt := by decide, hc1 := Block76032.hc1970091, hpExp := Block76032.hpExp970091, ht := by decide },
  { original := ⟨76288, by norm_num⟩, p := 970091, hp := Block76032.hp970091, r := 276446, t := 7725, hrt := by decide, hc1 := Block76032.hc1970091, hpExp := Block76032.hpExp970091, ht := by decide },
  { original := ⟨76289, by norm_num⟩, p := 970091, hp := Block76032.hp970091, r := 341398, t := 201463, hrt := by decide, hc1 := Block76032.hc1970091, hpExp := Block76032.hpExp970091, ht := by decide },
  { original := ⟨76290, by norm_num⟩, p := 970111, hp := Block76032.hp970111, r := 408412, t := 416312, hrt := by decide, hc1 := Block76032.hc1970111, hpExp := Block76032.hpExp970111, ht := by decide },
  { original := ⟨76291, by norm_num⟩, p := 970133, hp := Block76032.hp970133, r := 344318, t := 722505, hrt := by decide, hc1 := Block76032.hc1970133, hpExp := Block76032.hpExp970133, ht := by decide },
  { original := ⟨76292, by norm_num⟩, p := 970201, hp := Block76032.hp970201, r := 398690, t := 112489, hrt := by decide, hc1 := Block76032.hc1970201, hpExp := Block76032.hpExp970201, ht := by decide },
  { original := ⟨76293, by norm_num⟩, p := 970217, hp := Block76032.hp970217, r := 175355, t := 923400, hrt := by decide, hc1 := Block76032.hc1970217, hpExp := Block76032.hpExp970217, ht := by decide },
  { original := ⟨76294, by norm_num⟩, p := 970259, hp := Block76032.hp970259, r := 939623, t := 427885, hrt := by decide, hc1 := Block76032.hc1970259, hpExp := Block76032.hpExp970259, ht := by decide },
  { original := ⟨76295, by norm_num⟩, p := 970261, hp := Block76032.hp970261, r := 209939, t := 303680, hrt := by decide, hc1 := Block76032.hc1970261, hpExp := Block76032.hpExp970261, ht := by decide },
  { original := ⟨76296, by norm_num⟩, p := 970261, hp := Block76032.hp970261, r := 538064, t := 952111, hrt := by decide, hc1 := Block76032.hc1970261, hpExp := Block76032.hpExp970261, ht := by decide },
  { original := ⟨76297, by norm_num⟩, p := 970261, hp := Block76032.hp970261, r := 652667, t := 684731, hrt := by decide, hc1 := Block76032.hc1970261, hpExp := Block76032.hpExp970261, ht := by decide },
  { original := ⟨76298, by norm_num⟩, p := 970279, hp := Block76032.hp970279, r := 902118, t := 467785, hrt := by decide, hc1 := Block76032.hc1970279, hpExp := Block76032.hpExp970279, ht := by decide },
  { original := ⟨76299, by norm_num⟩, p := 970313, hp := Block76032.hp970313, r := 359767, t := 574035, hrt := by decide, hc1 := Block76032.hc1970313, hpExp := Block76032.hpExp970313, ht := by decide },
  { original := ⟨76300, by norm_num⟩, p := 970421, hp := Block76032.hp970421, r := 748761, t := 387727, hrt := by decide, hc1 := Block76032.hc1970421, hpExp := Block76032.hpExp970421, ht := by decide },
  { original := ⟨76301, by norm_num⟩, p := 970441, hp := Block76032.hp970441, r := 904894, t := 737567, hrt := by decide, hc1 := Block76032.hc1970441, hpExp := Block76032.hpExp970441, ht := by decide },
  { original := ⟨76302, by norm_num⟩, p := 970447, hp := Block76032.hp970447, r := 790425, t := 284139, hrt := by decide, hc1 := Block76032.hc1970447, hpExp := Block76032.hpExp970447, ht := by decide },
  { original := ⟨76303, by norm_num⟩, p := 970457, hp := Block76032.hp970457, r := 170764, t := 410586, hrt := by decide, hc1 := Block76032.hc1970457, hpExp := Block76032.hpExp970457, ht := by decide },
  { original := ⟨76304, by norm_num⟩, p := 970469, hp := Block76032.hp970469, r := 879598, t := 200988, hrt := by decide, hc1 := Block76032.hc1970469, hpExp := Block76032.hpExp970469, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime76032 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert76032 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert76032_original : CertSeq 76032 cert76032 := by intro i; fin_cases i <;> rfl

theorem cert76032_rawRoot (i : Fin 256) : rawEval (cert76032 i).p (cert76032 i).r = 0 := by
  exact cert_rawRoot (cert76032 i)

@[simp] theorem prime76032_absNorm (i : Fin 256) :
    (prime76032 i).asIdeal.absNorm = (cert76032 i).p := by
  simp [prime76032]

@[simp] theorem prime76032_inertiaDeg (i : Fin 256) :
    (prime76032 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime76032]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert76032_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert76032_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime76032_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime76032_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
