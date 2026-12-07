import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block45056
theorem hp547753 : Nat.Prime 547753 := by norm_num
theorem hc1547753 : (K28Cubic.c1 : ZMod 547753) ≠ 0 := by decide
theorem hpExp547753 : ¬ 547753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 547753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp547763 : Nat.Prime 547763 := by norm_num
theorem hc1547763 : (K28Cubic.c1 : ZMod 547763) ≠ 0 := by decide
theorem hpExp547763 : ¬ 547763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 547763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp547769 : Nat.Prime 547769 := by norm_num
theorem hc1547769 : (K28Cubic.c1 : ZMod 547769) ≠ 0 := by decide
theorem hpExp547769 : ¬ 547769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 547769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp547787 : Nat.Prime 547787 := by norm_num
theorem hc1547787 : (K28Cubic.c1 : ZMod 547787) ≠ 0 := by decide
theorem hpExp547787 : ¬ 547787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 547787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp547817 : Nat.Prime 547817 := by norm_num
theorem hc1547817 : (K28Cubic.c1 : ZMod 547817) ≠ 0 := by decide
theorem hpExp547817 : ¬ 547817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 547817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp547819 : Nat.Prime 547819 := by norm_num
theorem hc1547819 : (K28Cubic.c1 : ZMod 547819) ≠ 0 := by decide
theorem hpExp547819 : ¬ 547819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 547819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp547853 : Nat.Prime 547853 := by norm_num
theorem hc1547853 : (K28Cubic.c1 : ZMod 547853) ≠ 0 := by decide
theorem hpExp547853 : ¬ 547853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 547853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp547889 : Nat.Prime 547889 := by norm_num
theorem hc1547889 : (K28Cubic.c1 : ZMod 547889) ≠ 0 := by decide
theorem hpExp547889 : ¬ 547889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 547889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp547901 : Nat.Prime 547901 := by norm_num
theorem hc1547901 : (K28Cubic.c1 : ZMod 547901) ≠ 0 := by decide
theorem hpExp547901 : ¬ 547901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 547901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp547951 : Nat.Prime 547951 := by norm_num
theorem hc1547951 : (K28Cubic.c1 : ZMod 547951) ≠ 0 := by decide
theorem hpExp547951 : ¬ 547951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 547951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp547999 : Nat.Prime 547999 := by norm_num
theorem hc1547999 : (K28Cubic.c1 : ZMod 547999) ≠ 0 := by decide
theorem hpExp547999 : ¬ 547999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 547999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp548003 : Nat.Prime 548003 := by norm_num
theorem hc1548003 : (K28Cubic.c1 : ZMod 548003) ≠ 0 := by decide
theorem hpExp548003 : ¬ 548003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 548003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp548059 : Nat.Prime 548059 := by norm_num
theorem hc1548059 : (K28Cubic.c1 : ZMod 548059) ≠ 0 := by decide
theorem hpExp548059 : ¬ 548059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 548059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp548069 : Nat.Prime 548069 := by norm_num
theorem hc1548069 : (K28Cubic.c1 : ZMod 548069) ≠ 0 := by decide
theorem hpExp548069 : ¬ 548069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 548069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp548083 : Nat.Prime 548083 := by norm_num
theorem hc1548083 : (K28Cubic.c1 : ZMod 548083) ≠ 0 := by decide
theorem hpExp548083 : ¬ 548083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 548083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp548089 : Nat.Prime 548089 := by norm_num
theorem hc1548089 : (K28Cubic.c1 : ZMod 548089) ≠ 0 := by decide
theorem hpExp548089 : ¬ 548089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 548089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp548117 : Nat.Prime 548117 := by norm_num
theorem hc1548117 : (K28Cubic.c1 : ZMod 548117) ≠ 0 := by decide
theorem hpExp548117 : ¬ 548117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 548117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp548189 : Nat.Prime 548189 := by norm_num
theorem hc1548189 : (K28Cubic.c1 : ZMod 548189) ≠ 0 := by decide
theorem hpExp548189 : ¬ 548189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 548189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp548213 : Nat.Prime 548213 := by norm_num
theorem hc1548213 : (K28Cubic.c1 : ZMod 548213) ≠ 0 := by decide
theorem hpExp548213 : ¬ 548213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 548213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp548239 : Nat.Prime 548239 := by norm_num
theorem hc1548239 : (K28Cubic.c1 : ZMod 548239) ≠ 0 := by decide
theorem hpExp548239 : ¬ 548239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 548239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp548243 : Nat.Prime 548243 := by norm_num
theorem hc1548243 : (K28Cubic.c1 : ZMod 548243) ≠ 0 := by decide
theorem hpExp548243 : ¬ 548243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 548243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp548263 : Nat.Prime 548263 := by norm_num
theorem hc1548263 : (K28Cubic.c1 : ZMod 548263) ≠ 0 := by decide
theorem hpExp548263 : ¬ 548263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 548263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp548309 : Nat.Prime 548309 := by norm_num
theorem hc1548309 : (K28Cubic.c1 : ZMod 548309) ≠ 0 := by decide
theorem hpExp548309 : ¬ 548309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 548309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp548351 : Nat.Prime 548351 := by norm_num
theorem hc1548351 : (K28Cubic.c1 : ZMod 548351) ≠ 0 := by decide
theorem hpExp548351 : ¬ 548351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 548351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp548363 : Nat.Prime 548363 := by norm_num
theorem hc1548363 : (K28Cubic.c1 : ZMod 548363) ≠ 0 := by decide
theorem hpExp548363 : ¬ 548363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 548363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp548371 : Nat.Prime 548371 := by norm_num
theorem hc1548371 : (K28Cubic.c1 : ZMod 548371) ≠ 0 := by decide
theorem hpExp548371 : ¬ 548371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 548371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp548399 : Nat.Prime 548399 := by norm_num
theorem hc1548399 : (K28Cubic.c1 : ZMod 548399) ≠ 0 := by decide
theorem hpExp548399 : ¬ 548399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 548399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp548407 : Nat.Prime 548407 := by norm_num
theorem hc1548407 : (K28Cubic.c1 : ZMod 548407) ≠ 0 := by decide
theorem hpExp548407 : ¬ 548407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 548407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp548417 : Nat.Prime 548417 := by norm_num
theorem hc1548417 : (K28Cubic.c1 : ZMod 548417) ≠ 0 := by decide
theorem hpExp548417 : ¬ 548417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 548417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp548453 : Nat.Prime 548453 := by norm_num
theorem hc1548453 : (K28Cubic.c1 : ZMod 548453) ≠ 0 := by decide
theorem hpExp548453 : ¬ 548453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 548453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp548461 : Nat.Prime 548461 := by norm_num
theorem hc1548461 : (K28Cubic.c1 : ZMod 548461) ≠ 0 := by decide
theorem hpExp548461 : ¬ 548461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 548461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp548501 : Nat.Prime 548501 := by norm_num
theorem hc1548501 : (K28Cubic.c1 : ZMod 548501) ≠ 0 := by decide
theorem hpExp548501 : ¬ 548501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 548501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp548503 : Nat.Prime 548503 := by norm_num
theorem hc1548503 : (K28Cubic.c1 : ZMod 548503) ≠ 0 := by decide
theorem hpExp548503 : ¬ 548503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 548503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp548521 : Nat.Prime 548521 := by norm_num
theorem hc1548521 : (K28Cubic.c1 : ZMod 548521) ≠ 0 := by decide
theorem hpExp548521 : ¬ 548521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 548521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp548543 : Nat.Prime 548543 := by norm_num
theorem hc1548543 : (K28Cubic.c1 : ZMod 548543) ≠ 0 := by decide
theorem hpExp548543 : ¬ 548543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 548543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp548567 : Nat.Prime 548567 := by norm_num
theorem hc1548567 : (K28Cubic.c1 : ZMod 548567) ≠ 0 := by decide
theorem hpExp548567 : ¬ 548567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 548567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp548579 : Nat.Prime 548579 := by norm_num
theorem hc1548579 : (K28Cubic.c1 : ZMod 548579) ≠ 0 := by decide
theorem hpExp548579 : ¬ 548579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 548579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp548623 : Nat.Prime 548623 := by norm_num
theorem hc1548623 : (K28Cubic.c1 : ZMod 548623) ≠ 0 := by decide
theorem hpExp548623 : ¬ 548623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 548623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp548629 : Nat.Prime 548629 := by norm_num
theorem hc1548629 : (K28Cubic.c1 : ZMod 548629) ≠ 0 := by decide
theorem hpExp548629 : ¬ 548629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 548629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp548657 : Nat.Prime 548657 := by norm_num
theorem hc1548657 : (K28Cubic.c1 : ZMod 548657) ≠ 0 := by decide
theorem hpExp548657 : ¬ 548657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 548657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp548671 : Nat.Prime 548671 := by norm_num
theorem hc1548671 : (K28Cubic.c1 : ZMod 548671) ≠ 0 := by decide
theorem hpExp548671 : ¬ 548671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 548671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp548687 : Nat.Prime 548687 := by norm_num
theorem hc1548687 : (K28Cubic.c1 : ZMod 548687) ≠ 0 := by decide
theorem hpExp548687 : ¬ 548687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 548687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp548761 : Nat.Prime 548761 := by norm_num
theorem hc1548761 : (K28Cubic.c1 : ZMod 548761) ≠ 0 := by decide
theorem hpExp548761 : ¬ 548761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 548761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp548783 : Nat.Prime 548783 := by norm_num
theorem hc1548783 : (K28Cubic.c1 : ZMod 548783) ≠ 0 := by decide
theorem hpExp548783 : ¬ 548783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 548783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp548791 : Nat.Prime 548791 := by norm_num
theorem hc1548791 : (K28Cubic.c1 : ZMod 548791) ≠ 0 := by decide
theorem hpExp548791 : ¬ 548791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 548791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp548827 : Nat.Prime 548827 := by norm_num
theorem hc1548827 : (K28Cubic.c1 : ZMod 548827) ≠ 0 := by decide
theorem hpExp548827 : ¬ 548827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 548827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp548833 : Nat.Prime 548833 := by norm_num
theorem hc1548833 : (K28Cubic.c1 : ZMod 548833) ≠ 0 := by decide
theorem hpExp548833 : ¬ 548833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 548833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp548837 : Nat.Prime 548837 := by norm_num
theorem hc1548837 : (K28Cubic.c1 : ZMod 548837) ≠ 0 := by decide
theorem hpExp548837 : ¬ 548837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 548837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp548869 : Nat.Prime 548869 := by norm_num
theorem hc1548869 : (K28Cubic.c1 : ZMod 548869) ≠ 0 := by decide
theorem hpExp548869 : ¬ 548869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 548869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp548897 : Nat.Prime 548897 := by norm_num
theorem hc1548897 : (K28Cubic.c1 : ZMod 548897) ≠ 0 := by decide
theorem hpExp548897 : ¬ 548897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 548897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp548927 : Nat.Prime 548927 := by norm_num
theorem hc1548927 : (K28Cubic.c1 : ZMod 548927) ≠ 0 := by decide
theorem hpExp548927 : ¬ 548927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 548927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp548953 : Nat.Prime 548953 := by norm_num
theorem hc1548953 : (K28Cubic.c1 : ZMod 548953) ≠ 0 := by decide
theorem hpExp548953 : ¬ 548953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 548953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp548957 : Nat.Prime 548957 := by norm_num
theorem hc1548957 : (K28Cubic.c1 : ZMod 548957) ≠ 0 := by decide
theorem hpExp548957 : ¬ 548957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 548957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp548963 : Nat.Prime 548963 := by norm_num
theorem hc1548963 : (K28Cubic.c1 : ZMod 548963) ≠ 0 := by decide
theorem hpExp548963 : ¬ 548963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 548963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp549001 : Nat.Prime 549001 := by norm_num
theorem hc1549001 : (K28Cubic.c1 : ZMod 549001) ≠ 0 := by decide
theorem hpExp549001 : ¬ 549001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 549001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp549011 : Nat.Prime 549011 := by norm_num
theorem hc1549011 : (K28Cubic.c1 : ZMod 549011) ≠ 0 := by decide
theorem hpExp549011 : ¬ 549011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 549011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp549019 : Nat.Prime 549019 := by norm_num
theorem hc1549019 : (K28Cubic.c1 : ZMod 549019) ≠ 0 := by decide
theorem hpExp549019 : ¬ 549019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 549019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp549023 : Nat.Prime 549023 := by norm_num
theorem hc1549023 : (K28Cubic.c1 : ZMod 549023) ≠ 0 := by decide
theorem hpExp549023 : ¬ 549023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 549023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp549037 : Nat.Prime 549037 := by norm_num
theorem hc1549037 : (K28Cubic.c1 : ZMod 549037) ≠ 0 := by decide
theorem hpExp549037 : ¬ 549037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 549037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp549071 : Nat.Prime 549071 := by norm_num
theorem hc1549071 : (K28Cubic.c1 : ZMod 549071) ≠ 0 := by decide
theorem hpExp549071 : ¬ 549071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 549071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp549091 : Nat.Prime 549091 := by norm_num
theorem hc1549091 : (K28Cubic.c1 : ZMod 549091) ≠ 0 := by decide
theorem hpExp549091 : ¬ 549091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 549091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp549097 : Nat.Prime 549097 := by norm_num
theorem hc1549097 : (K28Cubic.c1 : ZMod 549097) ≠ 0 := by decide
theorem hpExp549097 : ¬ 549097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 549097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp549139 : Nat.Prime 549139 := by norm_num
theorem hc1549139 : (K28Cubic.c1 : ZMod 549139) ≠ 0 := by decide
theorem hpExp549139 : ¬ 549139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 549139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp549149 : Nat.Prime 549149 := by norm_num
theorem hc1549149 : (K28Cubic.c1 : ZMod 549149) ≠ 0 := by decide
theorem hpExp549149 : ¬ 549149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 549149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp549161 : Nat.Prime 549161 := by norm_num
theorem hc1549161 : (K28Cubic.c1 : ZMod 549161) ≠ 0 := by decide
theorem hpExp549161 : ¬ 549161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 549161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp549167 : Nat.Prime 549167 := by norm_num
theorem hc1549167 : (K28Cubic.c1 : ZMod 549167) ≠ 0 := by decide
theorem hpExp549167 : ¬ 549167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 549167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp549169 : Nat.Prime 549169 := by norm_num
theorem hc1549169 : (K28Cubic.c1 : ZMod 549169) ≠ 0 := by decide
theorem hpExp549169 : ¬ 549169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 549169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp549203 : Nat.Prime 549203 := by norm_num
theorem hc1549203 : (K28Cubic.c1 : ZMod 549203) ≠ 0 := by decide
theorem hpExp549203 : ¬ 549203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 549203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp549221 : Nat.Prime 549221 := by norm_num
theorem hc1549221 : (K28Cubic.c1 : ZMod 549221) ≠ 0 := by decide
theorem hpExp549221 : ¬ 549221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 549221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp549229 : Nat.Prime 549229 := by norm_num
theorem hc1549229 : (K28Cubic.c1 : ZMod 549229) ≠ 0 := by decide
theorem hpExp549229 : ¬ 549229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 549229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp549247 : Nat.Prime 549247 := by norm_num
theorem hc1549247 : (K28Cubic.c1 : ZMod 549247) ≠ 0 := by decide
theorem hpExp549247 : ¬ 549247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 549247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp549257 : Nat.Prime 549257 := by norm_num
theorem hc1549257 : (K28Cubic.c1 : ZMod 549257) ≠ 0 := by decide
theorem hpExp549257 : ¬ 549257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 549257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp549281 : Nat.Prime 549281 := by norm_num
theorem hc1549281 : (K28Cubic.c1 : ZMod 549281) ≠ 0 := by decide
theorem hpExp549281 : ¬ 549281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 549281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp549313 : Nat.Prime 549313 := by norm_num
theorem hc1549313 : (K28Cubic.c1 : ZMod 549313) ≠ 0 := by decide
theorem hpExp549313 : ¬ 549313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 549313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp549319 : Nat.Prime 549319 := by norm_num
theorem hc1549319 : (K28Cubic.c1 : ZMod 549319) ≠ 0 := by decide
theorem hpExp549319 : ¬ 549319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 549319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp549323 : Nat.Prime 549323 := by norm_num
theorem hc1549323 : (K28Cubic.c1 : ZMod 549323) ≠ 0 := by decide
theorem hpExp549323 : ¬ 549323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 549323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp549331 : Nat.Prime 549331 := by norm_num
theorem hc1549331 : (K28Cubic.c1 : ZMod 549331) ≠ 0 := by decide
theorem hpExp549331 : ¬ 549331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 549331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp549391 : Nat.Prime 549391 := by norm_num
theorem hc1549391 : (K28Cubic.c1 : ZMod 549391) ≠ 0 := by decide
theorem hpExp549391 : ¬ 549391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 549391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp549403 : Nat.Prime 549403 := by norm_num
theorem hc1549403 : (K28Cubic.c1 : ZMod 549403) ≠ 0 := by decide
theorem hpExp549403 : ¬ 549403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 549403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp549421 : Nat.Prime 549421 := by norm_num
theorem hc1549421 : (K28Cubic.c1 : ZMod 549421) ≠ 0 := by decide
theorem hpExp549421 : ¬ 549421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 549421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp549443 : Nat.Prime 549443 := by norm_num
theorem hc1549443 : (K28Cubic.c1 : ZMod 549443) ≠ 0 := by decide
theorem hpExp549443 : ¬ 549443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 549443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp549449 : Nat.Prime 549449 := by norm_num
theorem hc1549449 : (K28Cubic.c1 : ZMod 549449) ≠ 0 := by decide
theorem hpExp549449 : ¬ 549449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 549449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp549481 : Nat.Prime 549481 := by norm_num
theorem hc1549481 : (K28Cubic.c1 : ZMod 549481) ≠ 0 := by decide
theorem hpExp549481 : ¬ 549481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 549481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp549503 : Nat.Prime 549503 := by norm_num
theorem hc1549503 : (K28Cubic.c1 : ZMod 549503) ≠ 0 := by decide
theorem hpExp549503 : ¬ 549503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 549503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp549511 : Nat.Prime 549511 := by norm_num
theorem hc1549511 : (K28Cubic.c1 : ZMod 549511) ≠ 0 := by decide
theorem hpExp549511 : ¬ 549511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 549511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp549551 : Nat.Prime 549551 := by norm_num
theorem hc1549551 : (K28Cubic.c1 : ZMod 549551) ≠ 0 := by decide
theorem hpExp549551 : ¬ 549551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 549551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp549553 : Nat.Prime 549553 := by norm_num
theorem hc1549553 : (K28Cubic.c1 : ZMod 549553) ≠ 0 := by decide
theorem hpExp549553 : ¬ 549553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 549553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp549587 : Nat.Prime 549587 := by norm_num
theorem hc1549587 : (K28Cubic.c1 : ZMod 549587) ≠ 0 := by decide
theorem hpExp549587 : ¬ 549587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 549587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp549589 : Nat.Prime 549589 := by norm_num
theorem hc1549589 : (K28Cubic.c1 : ZMod 549589) ≠ 0 := by decide
theorem hpExp549589 : ¬ 549589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 549589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp549607 : Nat.Prime 549607 := by norm_num
theorem hc1549607 : (K28Cubic.c1 : ZMod 549607) ≠ 0 := by decide
theorem hpExp549607 : ¬ 549607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 549607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp549623 : Nat.Prime 549623 := by norm_num
theorem hc1549623 : (K28Cubic.c1 : ZMod 549623) ≠ 0 := by decide
theorem hpExp549623 : ¬ 549623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 549623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp549641 : Nat.Prime 549641 := by norm_num
theorem hc1549641 : (K28Cubic.c1 : ZMod 549641) ≠ 0 := by decide
theorem hpExp549641 : ¬ 549641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 549641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp549643 : Nat.Prime 549643 := by norm_num
theorem hc1549643 : (K28Cubic.c1 : ZMod 549643) ≠ 0 := by decide
theorem hpExp549643 : ¬ 549643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 549643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp549649 : Nat.Prime 549649 := by norm_num
theorem hc1549649 : (K28Cubic.c1 : ZMod 549649) ≠ 0 := by decide
theorem hpExp549649 : ¬ 549649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 549649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp549667 : Nat.Prime 549667 := by norm_num
theorem hc1549667 : (K28Cubic.c1 : ZMod 549667) ≠ 0 := by decide
theorem hpExp549667 : ¬ 549667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 549667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp549683 : Nat.Prime 549683 := by norm_num
theorem hc1549683 : (K28Cubic.c1 : ZMod 549683) ≠ 0 := by decide
theorem hpExp549683 : ¬ 549683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 549683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp549691 : Nat.Prime 549691 := by norm_num
theorem hc1549691 : (K28Cubic.c1 : ZMod 549691) ≠ 0 := by decide
theorem hpExp549691 : ¬ 549691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 549691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp549707 : Nat.Prime 549707 := by norm_num
theorem hc1549707 : (K28Cubic.c1 : ZMod 549707) ≠ 0 := by decide
theorem hpExp549707 : ¬ 549707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 549707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp549713 : Nat.Prime 549713 := by norm_num
theorem hc1549713 : (K28Cubic.c1 : ZMod 549713) ≠ 0 := by decide
theorem hpExp549713 : ¬ 549713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 549713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp549719 : Nat.Prime 549719 := by norm_num
theorem hc1549719 : (K28Cubic.c1 : ZMod 549719) ≠ 0 := by decide
theorem hpExp549719 : ¬ 549719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 549719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp549733 : Nat.Prime 549733 := by norm_num
theorem hc1549733 : (K28Cubic.c1 : ZMod 549733) ≠ 0 := by decide
theorem hpExp549733 : ¬ 549733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 549733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp549739 : Nat.Prime 549739 := by norm_num
theorem hc1549739 : (K28Cubic.c1 : ZMod 549739) ≠ 0 := by decide
theorem hpExp549739 : ¬ 549739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 549739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp549749 : Nat.Prime 549749 := by norm_num
theorem hc1549749 : (K28Cubic.c1 : ZMod 549749) ≠ 0 := by decide
theorem hpExp549749 : ¬ 549749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 549749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp549751 : Nat.Prime 549751 := by norm_num
theorem hc1549751 : (K28Cubic.c1 : ZMod 549751) ≠ 0 := by decide
theorem hpExp549751 : ¬ 549751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 549751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp549767 : Nat.Prime 549767 := by norm_num
theorem hc1549767 : (K28Cubic.c1 : ZMod 549767) ≠ 0 := by decide
theorem hpExp549767 : ¬ 549767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 549767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp549817 : Nat.Prime 549817 := by norm_num
theorem hc1549817 : (K28Cubic.c1 : ZMod 549817) ≠ 0 := by decide
theorem hpExp549817 : ¬ 549817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 549817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp549833 : Nat.Prime 549833 := by norm_num
theorem hc1549833 : (K28Cubic.c1 : ZMod 549833) ≠ 0 := by decide
theorem hpExp549833 : ¬ 549833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 549833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp549863 : Nat.Prime 549863 := by norm_num
theorem hc1549863 : (K28Cubic.c1 : ZMod 549863) ≠ 0 := by decide
theorem hpExp549863 : ¬ 549863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 549863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp549877 : Nat.Prime 549877 := by norm_num
theorem hc1549877 : (K28Cubic.c1 : ZMod 549877) ≠ 0 := by decide
theorem hpExp549877 : ¬ 549877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 549877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp549937 : Nat.Prime 549937 := by norm_num
theorem hc1549937 : (K28Cubic.c1 : ZMod 549937) ≠ 0 := by decide
theorem hpExp549937 : ¬ 549937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 549937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp549943 : Nat.Prime 549943 := by norm_num
theorem hc1549943 : (K28Cubic.c1 : ZMod 549943) ≠ 0 := by decide
theorem hpExp549943 : ¬ 549943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 549943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp549949 : Nat.Prime 549949 := by norm_num
theorem hc1549949 : (K28Cubic.c1 : ZMod 549949) ≠ 0 := by decide
theorem hpExp549949 : ¬ 549949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 549949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp549977 : Nat.Prime 549977 := by norm_num
theorem hc1549977 : (K28Cubic.c1 : ZMod 549977) ≠ 0 := by decide
theorem hpExp549977 : ¬ 549977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 549977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp549979 : Nat.Prime 549979 := by norm_num
theorem hc1549979 : (K28Cubic.c1 : ZMod 549979) ≠ 0 := by decide
theorem hpExp549979 : ¬ 549979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 549979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp550007 : Nat.Prime 550007 := by norm_num
theorem hc1550007 : (K28Cubic.c1 : ZMod 550007) ≠ 0 := by decide
theorem hpExp550007 : ¬ 550007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 550007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp550027 : Nat.Prime 550027 := by norm_num
theorem hc1550027 : (K28Cubic.c1 : ZMod 550027) ≠ 0 := by decide
theorem hpExp550027 : ¬ 550027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 550027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp550061 : Nat.Prime 550061 := by norm_num
theorem hc1550061 : (K28Cubic.c1 : ZMod 550061) ≠ 0 := by decide
theorem hpExp550061 : ¬ 550061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 550061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp550073 : Nat.Prime 550073 := by norm_num
theorem hc1550073 : (K28Cubic.c1 : ZMod 550073) ≠ 0 := by decide
theorem hpExp550073 : ¬ 550073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 550073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp550111 : Nat.Prime 550111 := by norm_num
theorem hc1550111 : (K28Cubic.c1 : ZMod 550111) ≠ 0 := by decide
theorem hpExp550111 : ¬ 550111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 550111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp550127 : Nat.Prime 550127 := by norm_num
theorem hc1550127 : (K28Cubic.c1 : ZMod 550127) ≠ 0 := by decide
theorem hpExp550127 : ¬ 550127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 550127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp550129 : Nat.Prime 550129 := by norm_num
theorem hc1550129 : (K28Cubic.c1 : ZMod 550129) ≠ 0 := by decide
theorem hpExp550129 : ¬ 550129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 550129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp550139 : Nat.Prime 550139 := by norm_num
theorem hc1550139 : (K28Cubic.c1 : ZMod 550139) ≠ 0 := by decide
theorem hpExp550139 : ¬ 550139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 550139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp550169 : Nat.Prime 550169 := by norm_num
theorem hc1550169 : (K28Cubic.c1 : ZMod 550169) ≠ 0 := by decide
theorem hpExp550169 : ¬ 550169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 550169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp550177 : Nat.Prime 550177 := by norm_num
theorem hc1550177 : (K28Cubic.c1 : ZMod 550177) ≠ 0 := by decide
theorem hpExp550177 : ¬ 550177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 550177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp550189 : Nat.Prime 550189 := by norm_num
theorem hc1550189 : (K28Cubic.c1 : ZMod 550189) ≠ 0 := by decide
theorem hpExp550189 : ¬ 550189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 550189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp550241 : Nat.Prime 550241 := by norm_num
theorem hc1550241 : (K28Cubic.c1 : ZMod 550241) ≠ 0 := by decide
theorem hpExp550241 : ¬ 550241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 550241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp550267 : Nat.Prime 550267 := by norm_num
theorem hc1550267 : (K28Cubic.c1 : ZMod 550267) ≠ 0 := by decide
theorem hpExp550267 : ¬ 550267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 550267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp550279 : Nat.Prime 550279 := by norm_num
theorem hc1550279 : (K28Cubic.c1 : ZMod 550279) ≠ 0 := by decide
theorem hpExp550279 : ¬ 550279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 550279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp550289 : Nat.Prime 550289 := by norm_num
theorem hc1550289 : (K28Cubic.c1 : ZMod 550289) ≠ 0 := by decide
theorem hpExp550289 : ¬ 550289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 550289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp550309 : Nat.Prime 550309 := by norm_num
theorem hc1550309 : (K28Cubic.c1 : ZMod 550309) ≠ 0 := by decide
theorem hpExp550309 : ¬ 550309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 550309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp550351 : Nat.Prime 550351 := by norm_num
theorem hc1550351 : (K28Cubic.c1 : ZMod 550351) ≠ 0 := by decide
theorem hpExp550351 : ¬ 550351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 550351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp550369 : Nat.Prime 550369 := by norm_num
theorem hc1550369 : (K28Cubic.c1 : ZMod 550369) ≠ 0 := by decide
theorem hpExp550369 : ¬ 550369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 550369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp550379 : Nat.Prime 550379 := by norm_num
theorem hc1550379 : (K28Cubic.c1 : ZMod 550379) ≠ 0 := by decide
theorem hpExp550379 : ¬ 550379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 550379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp550427 : Nat.Prime 550427 := by norm_num
theorem hc1550427 : (K28Cubic.c1 : ZMod 550427) ≠ 0 := by decide
theorem hpExp550427 : ¬ 550427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 550427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp550441 : Nat.Prime 550441 := by norm_num
theorem hc1550441 : (K28Cubic.c1 : ZMod 550441) ≠ 0 := by decide
theorem hpExp550441 : ¬ 550441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 550441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp550457 : Nat.Prime 550457 := by norm_num
theorem hc1550457 : (K28Cubic.c1 : ZMod 550457) ≠ 0 := by decide
theorem hpExp550457 : ¬ 550457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 550457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp550471 : Nat.Prime 550471 := by norm_num
theorem hc1550471 : (K28Cubic.c1 : ZMod 550471) ≠ 0 := by decide
theorem hpExp550471 : ¬ 550471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 550471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp550541 : Nat.Prime 550541 := by norm_num
theorem hc1550541 : (K28Cubic.c1 : ZMod 550541) ≠ 0 := by decide
theorem hpExp550541 : ¬ 550541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 550541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp550553 : Nat.Prime 550553 := by norm_num
theorem hc1550553 : (K28Cubic.c1 : ZMod 550553) ≠ 0 := by decide
theorem hpExp550553 : ¬ 550553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 550553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp550609 : Nat.Prime 550609 := by norm_num
theorem hc1550609 : (K28Cubic.c1 : ZMod 550609) ≠ 0 := by decide
theorem hpExp550609 : ¬ 550609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 550609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp550631 : Nat.Prime 550631 := by norm_num
theorem hc1550631 : (K28Cubic.c1 : ZMod 550631) ≠ 0 := by decide
theorem hpExp550631 : ¬ 550631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 550631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp550637 : Nat.Prime 550637 := by norm_num
theorem hc1550637 : (K28Cubic.c1 : ZMod 550637) ≠ 0 := by decide
theorem hpExp550637 : ¬ 550637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 550637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp550657 : Nat.Prime 550657 := by norm_num
theorem hc1550657 : (K28Cubic.c1 : ZMod 550657) ≠ 0 := by decide
theorem hpExp550657 : ¬ 550657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 550657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp550661 : Nat.Prime 550661 := by norm_num
theorem hc1550661 : (K28Cubic.c1 : ZMod 550661) ≠ 0 := by decide
theorem hpExp550661 : ¬ 550661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 550661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp550663 : Nat.Prime 550663 := by norm_num
theorem hc1550663 : (K28Cubic.c1 : ZMod 550663) ≠ 0 := by decide
theorem hpExp550663 : ¬ 550663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 550663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp550679 : Nat.Prime 550679 := by norm_num
theorem hc1550679 : (K28Cubic.c1 : ZMod 550679) ≠ 0 := by decide
theorem hpExp550679 : ¬ 550679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 550679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp550691 : Nat.Prime 550691 := by norm_num
theorem hc1550691 : (K28Cubic.c1 : ZMod 550691) ≠ 0 := by decide
theorem hpExp550691 : ¬ 550691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 550691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp550703 : Nat.Prime 550703 := by norm_num
theorem hc1550703 : (K28Cubic.c1 : ZMod 550703) ≠ 0 := by decide
theorem hpExp550703 : ¬ 550703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 550703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp550717 : Nat.Prime 550717 := by norm_num
theorem hc1550717 : (K28Cubic.c1 : ZMod 550717) ≠ 0 := by decide
theorem hpExp550717 : ¬ 550717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 550717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp550721 : Nat.Prime 550721 := by norm_num
theorem hc1550721 : (K28Cubic.c1 : ZMod 550721) ≠ 0 := by decide
theorem hpExp550721 : ¬ 550721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 550721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp550733 : Nat.Prime 550733 := by norm_num
theorem hc1550733 : (K28Cubic.c1 : ZMod 550733) ≠ 0 := by decide
theorem hpExp550733 : ¬ 550733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 550733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp550757 : Nat.Prime 550757 := by norm_num
theorem hc1550757 : (K28Cubic.c1 : ZMod 550757) ≠ 0 := by decide
theorem hpExp550757 : ¬ 550757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 550757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp550763 : Nat.Prime 550763 := by norm_num
theorem hc1550763 : (K28Cubic.c1 : ZMod 550763) ≠ 0 := by decide
theorem hpExp550763 : ¬ 550763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 550763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp550801 : Nat.Prime 550801 := by norm_num
theorem hc1550801 : (K28Cubic.c1 : ZMod 550801) ≠ 0 := by decide
theorem hpExp550801 : ¬ 550801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 550801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp550811 : Nat.Prime 550811 := by norm_num
theorem hc1550811 : (K28Cubic.c1 : ZMod 550811) ≠ 0 := by decide
theorem hpExp550811 : ¬ 550811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 550811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp550813 : Nat.Prime 550813 := by norm_num
theorem hc1550813 : (K28Cubic.c1 : ZMod 550813) ≠ 0 := by decide
theorem hpExp550813 : ¬ 550813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 550813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp550843 : Nat.Prime 550843 := by norm_num
theorem hc1550843 : (K28Cubic.c1 : ZMod 550843) ≠ 0 := by decide
theorem hpExp550843 : ¬ 550843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 550843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp550903 : Nat.Prime 550903 := by norm_num
theorem hc1550903 : (K28Cubic.c1 : ZMod 550903) ≠ 0 := by decide
theorem hpExp550903 : ¬ 550903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 550903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp550909 : Nat.Prime 550909 := by norm_num
theorem hc1550909 : (K28Cubic.c1 : ZMod 550909) ≠ 0 := by decide
theorem hpExp550909 : ¬ 550909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 550909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp550937 : Nat.Prime 550937 := by norm_num
theorem hc1550937 : (K28Cubic.c1 : ZMod 550937) ≠ 0 := by decide
theorem hpExp550937 : ¬ 550937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 550937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp550951 : Nat.Prime 550951 := by norm_num
theorem hc1550951 : (K28Cubic.c1 : ZMod 550951) ≠ 0 := by decide
theorem hpExp550951 : ¬ 550951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 550951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp550961 : Nat.Prime 550961 := by norm_num
theorem hc1550961 : (K28Cubic.c1 : ZMod 550961) ≠ 0 := by decide
theorem hpExp550961 : ¬ 550961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 550961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp550969 : Nat.Prime 550969 := by norm_num
theorem hc1550969 : (K28Cubic.c1 : ZMod 550969) ≠ 0 := by decide
theorem hpExp550969 : ¬ 550969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 550969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp550973 : Nat.Prime 550973 := by norm_num
theorem hc1550973 : (K28Cubic.c1 : ZMod 550973) ≠ 0 := by decide
theorem hpExp550973 : ¬ 550973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 550973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp550993 : Nat.Prime 550993 := by norm_num
theorem hc1550993 : (K28Cubic.c1 : ZMod 550993) ≠ 0 := by decide
theorem hpExp550993 : ¬ 550993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 550993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp551003 : Nat.Prime 551003 := by norm_num
theorem hc1551003 : (K28Cubic.c1 : ZMod 551003) ≠ 0 := by decide
theorem hpExp551003 : ¬ 551003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 551003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp551027 : Nat.Prime 551027 := by norm_num
theorem hc1551027 : (K28Cubic.c1 : ZMod 551027) ≠ 0 := by decide
theorem hpExp551027 : ¬ 551027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 551027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp551039 : Nat.Prime 551039 := by norm_num
theorem hc1551039 : (K28Cubic.c1 : ZMod 551039) ≠ 0 := by decide
theorem hpExp551039 : ¬ 551039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 551039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp551063 : Nat.Prime 551063 := by norm_num
theorem hc1551063 : (K28Cubic.c1 : ZMod 551063) ≠ 0 := by decide
theorem hpExp551063 : ¬ 551063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 551063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp551093 : Nat.Prime 551093 := by norm_num
theorem hc1551093 : (K28Cubic.c1 : ZMod 551093) ≠ 0 := by decide
theorem hpExp551093 : ¬ 551093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 551093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp551099 : Nat.Prime 551099 := by norm_num
theorem hc1551099 : (K28Cubic.c1 : ZMod 551099) ≠ 0 := by decide
theorem hpExp551099 : ¬ 551099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 551099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp551107 : Nat.Prime 551107 := by norm_num
theorem hc1551107 : (K28Cubic.c1 : ZMod 551107) ≠ 0 := by decide
theorem hpExp551107 : ¬ 551107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 551107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp551113 : Nat.Prime 551113 := by norm_num
theorem hc1551113 : (K28Cubic.c1 : ZMod 551113) ≠ 0 := by decide
theorem hpExp551113 : ¬ 551113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 551113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp551129 : Nat.Prime 551129 := by norm_num
theorem hc1551129 : (K28Cubic.c1 : ZMod 551129) ≠ 0 := by decide
theorem hpExp551129 : ¬ 551129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 551129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp551143 : Nat.Prime 551143 := by norm_num
theorem hc1551143 : (K28Cubic.c1 : ZMod 551143) ≠ 0 := by decide
theorem hpExp551143 : ¬ 551143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 551143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp551179 : Nat.Prime 551179 := by norm_num
theorem hc1551179 : (K28Cubic.c1 : ZMod 551179) ≠ 0 := by decide
theorem hpExp551179 : ¬ 551179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 551179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp551197 : Nat.Prime 551197 := by norm_num
theorem hc1551197 : (K28Cubic.c1 : ZMod 551197) ≠ 0 := by decide
theorem hpExp551197 : ¬ 551197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 551197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp551207 : Nat.Prime 551207 := by norm_num
theorem hc1551207 : (K28Cubic.c1 : ZMod 551207) ≠ 0 := by decide
theorem hpExp551207 : ¬ 551207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 551207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp551219 : Nat.Prime 551219 := by norm_num
theorem hc1551219 : (K28Cubic.c1 : ZMod 551219) ≠ 0 := by decide
theorem hpExp551219 : ¬ 551219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 551219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp551231 : Nat.Prime 551231 := by norm_num
theorem hc1551231 : (K28Cubic.c1 : ZMod 551231) ≠ 0 := by decide
theorem hpExp551231 : ¬ 551231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 551231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block45056

/-- Raw-root certificates 45056 through 45311; original columns are stored explicitly. -/
def cert45056 : Fin 256 → RootCert := ![
  { original := ⟨45073, by norm_num⟩, p := 547753, hp := Block45056.hp547753, r := 164829, t := 22036, hrt := by decide, hc1 := Block45056.hc1547753, hpExp := Block45056.hpExp547753, ht := by decide },
  { original := ⟨45074, by norm_num⟩, p := 547753, hp := Block45056.hp547753, r := 213766, t := 62107, hrt := by decide, hc1 := Block45056.hc1547753, hpExp := Block45056.hpExp547753, ht := by decide },
  { original := ⟨45075, by norm_num⟩, p := 547753, hp := Block45056.hp547753, r := 464272, t := 463610, hrt := by decide, hc1 := Block45056.hc1547753, hpExp := Block45056.hpExp547753, ht := by decide },
  { original := ⟨45076, by norm_num⟩, p := 547763, hp := Block45056.hp547763, r := 15619, t := 2111, hrt := by decide, hc1 := Block45056.hc1547763, hpExp := Block45056.hpExp547763, ht := by decide },
  { original := ⟨45077, by norm_num⟩, p := 547769, hp := Block45056.hp547769, r := 213094, t := 367690, hrt := by decide, hc1 := Block45056.hc1547769, hpExp := Block45056.hpExp547769, ht := by decide },
  { original := ⟨45078, by norm_num⟩, p := 547769, hp := Block45056.hp547769, r := 293707, t := 532459, hrt := by decide, hc1 := Block45056.hc1547769, hpExp := Block45056.hpExp547769, ht := by decide },
  { original := ⟨45079, by norm_num⟩, p := 547769, hp := Block45056.hp547769, r := 461349, t := 195389, hrt := by decide, hc1 := Block45056.hc1547769, hpExp := Block45056.hpExp547769, ht := by decide },
  { original := ⟨45080, by norm_num⟩, p := 547787, hp := Block45056.hp547787, r := 6673, t := 62556, hrt := by decide, hc1 := Block45056.hc1547787, hpExp := Block45056.hpExp547787, ht := by decide },
  { original := ⟨45081, by norm_num⟩, p := 547817, hp := Block45056.hp547817, r := 189590, t := 115104, hrt := by decide, hc1 := Block45056.hc1547817, hpExp := Block45056.hpExp547817, ht := by decide },
  { original := ⟨45082, by norm_num⟩, p := 547819, hp := Block45056.hp547819, r := 446051, t := 115355, hrt := by decide, hc1 := Block45056.hc1547819, hpExp := Block45056.hpExp547819, ht := by decide },
  { original := ⟨45083, by norm_num⟩, p := 547853, hp := Block45056.hp547853, r := 60547, t := 119402, hrt := by decide, hc1 := Block45056.hc1547853, hpExp := Block45056.hpExp547853, ht := by decide },
  { original := ⟨45084, by norm_num⟩, p := 547889, hp := Block45056.hp547889, r := 330275, t := 489869, hrt := by decide, hc1 := Block45056.hc1547889, hpExp := Block45056.hpExp547889, ht := by decide },
  { original := ⟨45085, by norm_num⟩, p := 547901, hp := Block45056.hp547901, r := 45811, t := 377011, hrt := by decide, hc1 := Block45056.hc1547901, hpExp := Block45056.hpExp547901, ht := by decide },
  { original := ⟨45086, by norm_num⟩, p := 547951, hp := Block45056.hp547951, r := 40698, t := 335736, hrt := by decide, hc1 := Block45056.hc1547951, hpExp := Block45056.hpExp547951, ht := by decide },
  { original := ⟨45087, by norm_num⟩, p := 547951, hp := Block45056.hp547951, r := 70836, t := 234701, hrt := by decide, hc1 := Block45056.hc1547951, hpExp := Block45056.hpExp547951, ht := by decide },
  { original := ⟨45088, by norm_num⟩, p := 547951, hp := Block45056.hp547951, r := 138599, t := 525465, hrt := by decide, hc1 := Block45056.hc1547951, hpExp := Block45056.hpExp547951, ht := by decide },
  { original := ⟨45089, by norm_num⟩, p := 547999, hp := Block45056.hp547999, r := 27223, t := 167018, hrt := by decide, hc1 := Block45056.hc1547999, hpExp := Block45056.hpExp547999, ht := by decide },
  { original := ⟨45090, by norm_num⟩, p := 548003, hp := Block45056.hp548003, r := 68018, t := 60565, hrt := by decide, hc1 := Block45056.hc1548003, hpExp := Block45056.hpExp548003, ht := by decide },
  { original := ⟨45091, by norm_num⟩, p := 548059, hp := Block45056.hp548059, r := 89394, t := 369771, hrt := by decide, hc1 := Block45056.hc1548059, hpExp := Block45056.hpExp548059, ht := by decide },
  { original := ⟨45092, by norm_num⟩, p := 548059, hp := Block45056.hp548059, r := 338280, t := 419375, hrt := by decide, hc1 := Block45056.hc1548059, hpExp := Block45056.hpExp548059, ht := by decide },
  { original := ⟨45093, by norm_num⟩, p := 548059, hp := Block45056.hp548059, r := 501726, t := 306972, hrt := by decide, hc1 := Block45056.hc1548059, hpExp := Block45056.hpExp548059, ht := by decide },
  { original := ⟨45094, by norm_num⟩, p := 548069, hp := Block45056.hp548069, r := 103897, t := 21491, hrt := by decide, hc1 := Block45056.hc1548069, hpExp := Block45056.hpExp548069, ht := by decide },
  { original := ⟨45095, by norm_num⟩, p := 548083, hp := Block45056.hp548083, r := 396080, t := 289785, hrt := by decide, hc1 := Block45056.hc1548083, hpExp := Block45056.hpExp548083, ht := by decide },
  { original := ⟨45096, by norm_num⟩, p := 548089, hp := Block45056.hp548089, r := 439187, t := 237691, hrt := by decide, hc1 := Block45056.hc1548089, hpExp := Block45056.hpExp548089, ht := by decide },
  { original := ⟨45097, by norm_num⟩, p := 548117, hp := Block45056.hp548117, r := 456183, t := 167802, hrt := by decide, hc1 := Block45056.hc1548117, hpExp := Block45056.hpExp548117, ht := by decide },
  { original := ⟨45098, by norm_num⟩, p := 548189, hp := Block45056.hp548189, r := 89337, t := 296370, hrt := by decide, hc1 := Block45056.hc1548189, hpExp := Block45056.hpExp548189, ht := by decide },
  { original := ⟨45099, by norm_num⟩, p := 548213, hp := Block45056.hp548213, r := 285471, t := 341268, hrt := by decide, hc1 := Block45056.hc1548213, hpExp := Block45056.hpExp548213, ht := by decide },
  { original := ⟨45100, by norm_num⟩, p := 548239, hp := Block45056.hp548239, r := 346452, t := 542425, hrt := by decide, hc1 := Block45056.hc1548239, hpExp := Block45056.hpExp548239, ht := by decide },
  { original := ⟨45101, by norm_num⟩, p := 548243, hp := Block45056.hp548243, r := 134025, t := 394339, hrt := by decide, hc1 := Block45056.hc1548243, hpExp := Block45056.hpExp548243, ht := by decide },
  { original := ⟨45102, by norm_num⟩, p := 548243, hp := Block45056.hp548243, r := 157691, t := 447056, hrt := by decide, hc1 := Block45056.hc1548243, hpExp := Block45056.hpExp548243, ht := by decide },
  { original := ⟨45103, by norm_num⟩, p := 548243, hp := Block45056.hp548243, r := 462304, t := 255091, hrt := by decide, hc1 := Block45056.hc1548243, hpExp := Block45056.hpExp548243, ht := by decide },
  { original := ⟨45104, by norm_num⟩, p := 548263, hp := Block45056.hp548263, r := 387563, t := 115108, hrt := by decide, hc1 := Block45056.hc1548263, hpExp := Block45056.hpExp548263, ht := by decide },
  { original := ⟨45105, by norm_num⟩, p := 548309, hp := Block45056.hp548309, r := 443133, t := 534963, hrt := by decide, hc1 := Block45056.hc1548309, hpExp := Block45056.hpExp548309, ht := by decide },
  { original := ⟨45106, by norm_num⟩, p := 548351, hp := Block45056.hp548351, r := 137411, t := 36291, hrt := by decide, hc1 := Block45056.hc1548351, hpExp := Block45056.hpExp548351, ht := by decide },
  { original := ⟨45107, by norm_num⟩, p := 548363, hp := Block45056.hp548363, r := 50376, t := 20000, hrt := by decide, hc1 := Block45056.hc1548363, hpExp := Block45056.hpExp548363, ht := by decide },
  { original := ⟨45108, by norm_num⟩, p := 548371, hp := Block45056.hp548371, r := 437616, t := 157611, hrt := by decide, hc1 := Block45056.hc1548371, hpExp := Block45056.hpExp548371, ht := by decide },
  { original := ⟨45109, by norm_num⟩, p := 548399, hp := Block45056.hp548399, r := 183178, t := 364667, hrt := by decide, hc1 := Block45056.hc1548399, hpExp := Block45056.hpExp548399, ht := by decide },
  { original := ⟨45110, by norm_num⟩, p := 548407, hp := Block45056.hp548407, r := 370897, t := 485723, hrt := by decide, hc1 := Block45056.hc1548407, hpExp := Block45056.hpExp548407, ht := by decide },
  { original := ⟨45111, by norm_num⟩, p := 548417, hp := Block45056.hp548417, r := 198533, t := 79039, hrt := by decide, hc1 := Block45056.hc1548417, hpExp := Block45056.hpExp548417, ht := by decide },
  { original := ⟨45112, by norm_num⟩, p := 548453, hp := Block45056.hp548453, r := 230757, t := 329051, hrt := by decide, hc1 := Block45056.hc1548453, hpExp := Block45056.hpExp548453, ht := by decide },
  { original := ⟨45113, by norm_num⟩, p := 548453, hp := Block45056.hp548453, r := 335641, t := 163655, hrt := by decide, hc1 := Block45056.hc1548453, hpExp := Block45056.hpExp548453, ht := by decide },
  { original := ⟨45114, by norm_num⟩, p := 548453, hp := Block45056.hp548453, r := 452271, t := 55747, hrt := by decide, hc1 := Block45056.hc1548453, hpExp := Block45056.hpExp548453, ht := by decide },
  { original := ⟨45115, by norm_num⟩, p := 548461, hp := Block45056.hp548461, r := 474692, t := 184729, hrt := by decide, hc1 := Block45056.hc1548461, hpExp := Block45056.hpExp548461, ht := by decide },
  { original := ⟨45116, by norm_num⟩, p := 548501, hp := Block45056.hp548501, r := 382426, t := 266359, hrt := by decide, hc1 := Block45056.hc1548501, hpExp := Block45056.hpExp548501, ht := by decide },
  { original := ⟨45117, by norm_num⟩, p := 548503, hp := Block45056.hp548503, r := 305762, t := 402010, hrt := by decide, hc1 := Block45056.hc1548503, hpExp := Block45056.hpExp548503, ht := by decide },
  { original := ⟨45118, by norm_num⟩, p := 548521, hp := Block45056.hp548521, r := 99895, t := 189687, hrt := by decide, hc1 := Block45056.hc1548521, hpExp := Block45056.hpExp548521, ht := by decide },
  { original := ⟨45119, by norm_num⟩, p := 548543, hp := Block45056.hp548543, r := 176753, t := 344677, hrt := by decide, hc1 := Block45056.hc1548543, hpExp := Block45056.hpExp548543, ht := by decide },
  { original := ⟨45120, by norm_num⟩, p := 548567, hp := Block45056.hp548567, r := 484567, t := 166059, hrt := by decide, hc1 := Block45056.hc1548567, hpExp := Block45056.hpExp548567, ht := by decide },
  { original := ⟨45121, by norm_num⟩, p := 548579, hp := Block45056.hp548579, r := 276903, t := 189338, hrt := by decide, hc1 := Block45056.hc1548579, hpExp := Block45056.hpExp548579, ht := by decide },
  { original := ⟨45122, by norm_num⟩, p := 548623, hp := Block45056.hp548623, r := 378460, t := 246114, hrt := by decide, hc1 := Block45056.hc1548623, hpExp := Block45056.hpExp548623, ht := by decide },
  { original := ⟨45123, by norm_num⟩, p := 548629, hp := Block45056.hp548629, r := 280446, t := 443028, hrt := by decide, hc1 := Block45056.hc1548629, hpExp := Block45056.hpExp548629, ht := by decide },
  { original := ⟨45124, by norm_num⟩, p := 548657, hp := Block45056.hp548657, r := 245789, t := 290124, hrt := by decide, hc1 := Block45056.hc1548657, hpExp := Block45056.hpExp548657, ht := by decide },
  { original := ⟨45125, by norm_num⟩, p := 548671, hp := Block45056.hp548671, r := 232409, t := 212477, hrt := by decide, hc1 := Block45056.hc1548671, hpExp := Block45056.hpExp548671, ht := by decide },
  { original := ⟨45126, by norm_num⟩, p := 548671, hp := Block45056.hp548671, r := 304646, t := 150023, hrt := by decide, hc1 := Block45056.hc1548671, hpExp := Block45056.hpExp548671, ht := by decide },
  { original := ⟨45127, by norm_num⟩, p := 548671, hp := Block45056.hp548671, r := 325562, t := 186171, hrt := by decide, hc1 := Block45056.hc1548671, hpExp := Block45056.hpExp548671, ht := by decide },
  { original := ⟨45128, by norm_num⟩, p := 548687, hp := Block45056.hp548687, r := 254000, t := 157854, hrt := by decide, hc1 := Block45056.hc1548687, hpExp := Block45056.hpExp548687, ht := by decide },
  { original := ⟨45129, by norm_num⟩, p := 548761, hp := Block45056.hp548761, r := 33409, t := 299673, hrt := by decide, hc1 := Block45056.hc1548761, hpExp := Block45056.hpExp548761, ht := by decide },
  { original := ⟨45130, by norm_num⟩, p := 548761, hp := Block45056.hp548761, r := 293733, t := 128025, hrt := by decide, hc1 := Block45056.hc1548761, hpExp := Block45056.hpExp548761, ht := by decide },
  { original := ⟨45131, by norm_num⟩, p := 548761, hp := Block45056.hp548761, r := 338845, t := 121063, hrt := by decide, hc1 := Block45056.hc1548761, hpExp := Block45056.hpExp548761, ht := by decide },
  { original := ⟨45132, by norm_num⟩, p := 548783, hp := Block45056.hp548783, r := 146457, t := 540408, hrt := by decide, hc1 := Block45056.hc1548783, hpExp := Block45056.hpExp548783, ht := by decide },
  { original := ⟨45133, by norm_num⟩, p := 548791, hp := Block45056.hp548791, r := 166936, t := 284176, hrt := by decide, hc1 := Block45056.hc1548791, hpExp := Block45056.hpExp548791, ht := by decide },
  { original := ⟨45134, by norm_num⟩, p := 548791, hp := Block45056.hp548791, r := 259441, t := 65451, hrt := by decide, hc1 := Block45056.hc1548791, hpExp := Block45056.hpExp548791, ht := by decide },
  { original := ⟨45135, by norm_num⟩, p := 548791, hp := Block45056.hp548791, r := 544346, t := 199164, hrt := by decide, hc1 := Block45056.hc1548791, hpExp := Block45056.hpExp548791, ht := by decide },
  { original := ⟨45136, by norm_num⟩, p := 548827, hp := Block45056.hp548827, r := 282720, t := 100999, hrt := by decide, hc1 := Block45056.hc1548827, hpExp := Block45056.hpExp548827, ht := by decide },
  { original := ⟨45137, by norm_num⟩, p := 548827, hp := Block45056.hp548827, r := 333671, t := 461565, hrt := by decide, hc1 := Block45056.hc1548827, hpExp := Block45056.hpExp548827, ht := by decide },
  { original := ⟨45138, by norm_num⟩, p := 548827, hp := Block45056.hp548827, r := 499243, t := 535090, hrt := by decide, hc1 := Block45056.hc1548827, hpExp := Block45056.hpExp548827, ht := by decide },
  { original := ⟨45139, by norm_num⟩, p := 548833, hp := Block45056.hp548833, r := 509596, t := 314010, hrt := by decide, hc1 := Block45056.hc1548833, hpExp := Block45056.hpExp548833, ht := by decide },
  { original := ⟨45140, by norm_num⟩, p := 548837, hp := Block45056.hp548837, r := 543673, t := 354489, hrt := by decide, hc1 := Block45056.hc1548837, hpExp := Block45056.hpExp548837, ht := by decide },
  { original := ⟨45141, by norm_num⟩, p := 548869, hp := Block45056.hp548869, r := 526503, t := 207156, hrt := by decide, hc1 := Block45056.hc1548869, hpExp := Block45056.hpExp548869, ht := by decide },
  { original := ⟨45142, by norm_num⟩, p := 548897, hp := Block45056.hp548897, r := 139163, t := 423947, hrt := by decide, hc1 := Block45056.hc1548897, hpExp := Block45056.hpExp548897, ht := by decide },
  { original := ⟨45143, by norm_num⟩, p := 548927, hp := Block45056.hp548927, r := 498774, t := 158131, hrt := by decide, hc1 := Block45056.hc1548927, hpExp := Block45056.hpExp548927, ht := by decide },
  { original := ⟨45144, by norm_num⟩, p := 548953, hp := Block45056.hp548953, r := 435813, t := 231251, hrt := by decide, hc1 := Block45056.hc1548953, hpExp := Block45056.hpExp548953, ht := by decide },
  { original := ⟨45145, by norm_num⟩, p := 548957, hp := Block45056.hp548957, r := 47034, t := 259738, hrt := by decide, hc1 := Block45056.hc1548957, hpExp := Block45056.hpExp548957, ht := by decide },
  { original := ⟨45146, by norm_num⟩, p := 548963, hp := Block45056.hp548963, r := 382636, t := 111082, hrt := by decide, hc1 := Block45056.hc1548963, hpExp := Block45056.hpExp548963, ht := by decide },
  { original := ⟨45147, by norm_num⟩, p := 549001, hp := Block45056.hp549001, r := 325924, t := 484272, hrt := by decide, hc1 := Block45056.hc1549001, hpExp := Block45056.hpExp549001, ht := by decide },
  { original := ⟨45148, by norm_num⟩, p := 549011, hp := Block45056.hp549011, r := 109890, t := 15156, hrt := by decide, hc1 := Block45056.hc1549011, hpExp := Block45056.hpExp549011, ht := by decide },
  { original := ⟨45149, by norm_num⟩, p := 549011, hp := Block45056.hp549011, r := 206046, t := 193702, hrt := by decide, hc1 := Block45056.hc1549011, hpExp := Block45056.hpExp549011, ht := by decide },
  { original := ⟨45150, by norm_num⟩, p := 549011, hp := Block45056.hp549011, r := 441774, t := 340153, hrt := by decide, hc1 := Block45056.hc1549011, hpExp := Block45056.hpExp549011, ht := by decide },
  { original := ⟨45151, by norm_num⟩, p := 549019, hp := Block45056.hp549019, r := 153292, t := 357390, hrt := by decide, hc1 := Block45056.hc1549019, hpExp := Block45056.hpExp549019, ht := by decide },
  { original := ⟨45152, by norm_num⟩, p := 549023, hp := Block45056.hp549023, r := 298947, t := 214224, hrt := by decide, hc1 := Block45056.hc1549023, hpExp := Block45056.hpExp549023, ht := by decide },
  { original := ⟨45153, by norm_num⟩, p := 549037, hp := Block45056.hp549037, r := 127278, t := 333833, hrt := by decide, hc1 := Block45056.hc1549037, hpExp := Block45056.hpExp549037, ht := by decide },
  { original := ⟨45154, by norm_num⟩, p := 549071, hp := Block45056.hp549071, r := 204676, t := 516921, hrt := by decide, hc1 := Block45056.hc1549071, hpExp := Block45056.hpExp549071, ht := by decide },
  { original := ⟨45155, by norm_num⟩, p := 549091, hp := Block45056.hp549091, r := 104546, t := 406974, hrt := by decide, hc1 := Block45056.hc1549091, hpExp := Block45056.hpExp549091, ht := by decide },
  { original := ⟨45156, by norm_num⟩, p := 549097, hp := Block45056.hp549097, r := 469039, t := 65150, hrt := by decide, hc1 := Block45056.hc1549097, hpExp := Block45056.hpExp549097, ht := by decide },
  { original := ⟨45157, by norm_num⟩, p := 549139, hp := Block45056.hp549139, r := 419091, t := 303091, hrt := by decide, hc1 := Block45056.hc1549139, hpExp := Block45056.hpExp549139, ht := by decide },
  { original := ⟨45158, by norm_num⟩, p := 549149, hp := Block45056.hp549149, r := 153299, t := 422343, hrt := by decide, hc1 := Block45056.hc1549149, hpExp := Block45056.hpExp549149, ht := by decide },
  { original := ⟨45159, by norm_num⟩, p := 549149, hp := Block45056.hp549149, r := 321525, t := 345462, hrt := by decide, hc1 := Block45056.hc1549149, hpExp := Block45056.hpExp549149, ht := by decide },
  { original := ⟨45160, by norm_num⟩, p := 549149, hp := Block45056.hp549149, r := 380972, t := 330493, hrt := by decide, hc1 := Block45056.hc1549149, hpExp := Block45056.hpExp549149, ht := by decide },
  { original := ⟨45161, by norm_num⟩, p := 549161, hp := Block45056.hp549161, r := 478646, t := 398849, hrt := by decide, hc1 := Block45056.hc1549161, hpExp := Block45056.hpExp549161, ht := by decide },
  { original := ⟨45162, by norm_num⟩, p := 549167, hp := Block45056.hp549167, r := 347492, t := 136747, hrt := by decide, hc1 := Block45056.hc1549167, hpExp := Block45056.hpExp549167, ht := by decide },
  { original := ⟨45163, by norm_num⟩, p := 549169, hp := Block45056.hp549169, r := 389377, t := 142219, hrt := by decide, hc1 := Block45056.hc1549169, hpExp := Block45056.hpExp549169, ht := by decide },
  { original := ⟨45164, by norm_num⟩, p := 549203, hp := Block45056.hp549203, r := 537601, t := 165887, hrt := by decide, hc1 := Block45056.hc1549203, hpExp := Block45056.hpExp549203, ht := by decide },
  { original := ⟨45165, by norm_num⟩, p := 549221, hp := Block45056.hp549221, r := 381280, t := 1014, hrt := by decide, hc1 := Block45056.hc1549221, hpExp := Block45056.hpExp549221, ht := by decide },
  { original := ⟨45166, by norm_num⟩, p := 549229, hp := Block45056.hp549229, r := 154655, t := 37236, hrt := by decide, hc1 := Block45056.hc1549229, hpExp := Block45056.hpExp549229, ht := by decide },
  { original := ⟨45167, by norm_num⟩, p := 549247, hp := Block45056.hp549247, r := 209561, t := 189247, hrt := by decide, hc1 := Block45056.hc1549247, hpExp := Block45056.hpExp549247, ht := by decide },
  { original := ⟨45168, by norm_num⟩, p := 549257, hp := Block45056.hp549257, r := 140034, t := 205780, hrt := by decide, hc1 := Block45056.hc1549257, hpExp := Block45056.hpExp549257, ht := by decide },
  { original := ⟨45169, by norm_num⟩, p := 549281, hp := Block45056.hp549281, r := 37047, t := 430711, hrt := by decide, hc1 := Block45056.hc1549281, hpExp := Block45056.hpExp549281, ht := by decide },
  { original := ⟨45170, by norm_num⟩, p := 549281, hp := Block45056.hp549281, r := 167319, t := 180646, hrt := by decide, hc1 := Block45056.hc1549281, hpExp := Block45056.hpExp549281, ht := by decide },
  { original := ⟨45171, by norm_num⟩, p := 549281, hp := Block45056.hp549281, r := 363761, t := 487205, hrt := by decide, hc1 := Block45056.hc1549281, hpExp := Block45056.hpExp549281, ht := by decide },
  { original := ⟨45172, by norm_num⟩, p := 549313, hp := Block45056.hp549313, r := 45213, t := 69701, hrt := by decide, hc1 := Block45056.hc1549313, hpExp := Block45056.hpExp549313, ht := by decide },
  { original := ⟨45173, by norm_num⟩, p := 549319, hp := Block45056.hp549319, r := 284811, t := 128637, hrt := by decide, hc1 := Block45056.hc1549319, hpExp := Block45056.hpExp549319, ht := by decide },
  { original := ⟨45174, by norm_num⟩, p := 549323, hp := Block45056.hp549323, r := 200184, t := 458897, hrt := by decide, hc1 := Block45056.hc1549323, hpExp := Block45056.hpExp549323, ht := by decide },
  { original := ⟨45175, by norm_num⟩, p := 549331, hp := Block45056.hp549331, r := 51770, t := 458311, hrt := by decide, hc1 := Block45056.hc1549331, hpExp := Block45056.hpExp549331, ht := by decide },
  { original := ⟨45176, by norm_num⟩, p := 549331, hp := Block45056.hp549331, r := 439454, t := 290941, hrt := by decide, hc1 := Block45056.hc1549331, hpExp := Block45056.hpExp549331, ht := by decide },
  { original := ⟨45177, by norm_num⟩, p := 549331, hp := Block45056.hp549331, r := 522532, t := 349410, hrt := by decide, hc1 := Block45056.hc1549331, hpExp := Block45056.hpExp549331, ht := by decide },
  { original := ⟨45178, by norm_num⟩, p := 549391, hp := Block45056.hp549391, r := 332119, t := 42882, hrt := by decide, hc1 := Block45056.hc1549391, hpExp := Block45056.hpExp549391, ht := by decide },
  { original := ⟨45179, by norm_num⟩, p := 549403, hp := Block45056.hp549403, r := 333117, t := 147636, hrt := by decide, hc1 := Block45056.hc1549403, hpExp := Block45056.hpExp549403, ht := by decide },
  { original := ⟨45180, by norm_num⟩, p := 549421, hp := Block45056.hp549421, r := 470290, t := 274962, hrt := by decide, hc1 := Block45056.hc1549421, hpExp := Block45056.hpExp549421, ht := by decide },
  { original := ⟨45181, by norm_num⟩, p := 549443, hp := Block45056.hp549443, r := 525991, t := 250024, hrt := by decide, hc1 := Block45056.hc1549443, hpExp := Block45056.hpExp549443, ht := by decide },
  { original := ⟨45182, by norm_num⟩, p := 549449, hp := Block45056.hp549449, r := 283990, t := 294460, hrt := by decide, hc1 := Block45056.hc1549449, hpExp := Block45056.hpExp549449, ht := by decide },
  { original := ⟨45183, by norm_num⟩, p := 549481, hp := Block45056.hp549481, r := 96807, t := 462798, hrt := by decide, hc1 := Block45056.hc1549481, hpExp := Block45056.hpExp549481, ht := by decide },
  { original := ⟨45184, by norm_num⟩, p := 549503, hp := Block45056.hp549503, r := 257591, t := 293732, hrt := by decide, hc1 := Block45056.hc1549503, hpExp := Block45056.hpExp549503, ht := by decide },
  { original := ⟨45185, by norm_num⟩, p := 549511, hp := Block45056.hp549511, r := 253300, t := 396129, hrt := by decide, hc1 := Block45056.hc1549511, hpExp := Block45056.hpExp549511, ht := by decide },
  { original := ⟨45186, by norm_num⟩, p := 549551, hp := Block45056.hp549551, r := 370664, t := 38498, hrt := by decide, hc1 := Block45056.hc1549551, hpExp := Block45056.hpExp549551, ht := by decide },
  { original := ⟨45187, by norm_num⟩, p := 549553, hp := Block45056.hp549553, r := 118120, t := 531788, hrt := by decide, hc1 := Block45056.hc1549553, hpExp := Block45056.hpExp549553, ht := by decide },
  { original := ⟨45188, by norm_num⟩, p := 549587, hp := Block45056.hp549587, r := 242238, t := 219552, hrt := by decide, hc1 := Block45056.hc1549587, hpExp := Block45056.hpExp549587, ht := by decide },
  { original := ⟨45189, by norm_num⟩, p := 549589, hp := Block45056.hp549589, r := 39873, t := 411998, hrt := by decide, hc1 := Block45056.hc1549589, hpExp := Block45056.hpExp549589, ht := by decide },
  { original := ⟨45190, by norm_num⟩, p := 549607, hp := Block45056.hp549607, r := 296566, t := 493204, hrt := by decide, hc1 := Block45056.hc1549607, hpExp := Block45056.hpExp549607, ht := by decide },
  { original := ⟨45191, by norm_num⟩, p := 549623, hp := Block45056.hp549623, r := 157569, t := 136867, hrt := by decide, hc1 := Block45056.hc1549623, hpExp := Block45056.hpExp549623, ht := by decide },
  { original := ⟨45192, by norm_num⟩, p := 549641, hp := Block45056.hp549641, r := 388899, t := 311282, hrt := by decide, hc1 := Block45056.hc1549641, hpExp := Block45056.hpExp549641, ht := by decide },
  { original := ⟨45193, by norm_num⟩, p := 549643, hp := Block45056.hp549643, r := 26266, t := 437874, hrt := by decide, hc1 := Block45056.hc1549643, hpExp := Block45056.hpExp549643, ht := by decide },
  { original := ⟨45194, by norm_num⟩, p := 549649, hp := Block45056.hp549649, r := 195336, t := 399739, hrt := by decide, hc1 := Block45056.hc1549649, hpExp := Block45056.hpExp549649, ht := by decide },
  { original := ⟨45195, by norm_num⟩, p := 549649, hp := Block45056.hp549649, r := 461503, t := 506656, hrt := by decide, hc1 := Block45056.hc1549649, hpExp := Block45056.hpExp549649, ht := by decide },
  { original := ⟨45196, by norm_num⟩, p := 549649, hp := Block45056.hp549649, r := 476023, t := 192903, hrt := by decide, hc1 := Block45056.hc1549649, hpExp := Block45056.hpExp549649, ht := by decide },
  { original := ⟨45197, by norm_num⟩, p := 549667, hp := Block45056.hp549667, r := 130248, t := 226662, hrt := by decide, hc1 := Block45056.hc1549667, hpExp := Block45056.hpExp549667, ht := by decide },
  { original := ⟨45198, by norm_num⟩, p := 549683, hp := Block45056.hp549683, r := 488215, t := 257128, hrt := by decide, hc1 := Block45056.hc1549683, hpExp := Block45056.hpExp549683, ht := by decide },
  { original := ⟨45199, by norm_num⟩, p := 549691, hp := Block45056.hp549691, r := 172325, t := 110205, hrt := by decide, hc1 := Block45056.hc1549691, hpExp := Block45056.hpExp549691, ht := by decide },
  { original := ⟨45200, by norm_num⟩, p := 549691, hp := Block45056.hp549691, r := 425607, t := 148686, hrt := by decide, hc1 := Block45056.hc1549691, hpExp := Block45056.hpExp549691, ht := by decide },
  { original := ⟨45201, by norm_num⟩, p := 549691, hp := Block45056.hp549691, r := 483033, t := 290800, hrt := by decide, hc1 := Block45056.hc1549691, hpExp := Block45056.hpExp549691, ht := by decide },
  { original := ⟨45202, by norm_num⟩, p := 549707, hp := Block45056.hp549707, r := 8465, t := 155402, hrt := by decide, hc1 := Block45056.hc1549707, hpExp := Block45056.hpExp549707, ht := by decide },
  { original := ⟨45203, by norm_num⟩, p := 549713, hp := Block45056.hp549713, r := 234428, t := 152257, hrt := by decide, hc1 := Block45056.hc1549713, hpExp := Block45056.hpExp549713, ht := by decide },
  { original := ⟨45204, by norm_num⟩, p := 549719, hp := Block45056.hp549719, r := 344856, t := 336439, hrt := by decide, hc1 := Block45056.hc1549719, hpExp := Block45056.hpExp549719, ht := by decide },
  { original := ⟨45205, by norm_num⟩, p := 549733, hp := Block45056.hp549733, r := 34730, t := 176116, hrt := by decide, hc1 := Block45056.hc1549733, hpExp := Block45056.hpExp549733, ht := by decide },
  { original := ⟨45206, by norm_num⟩, p := 549733, hp := Block45056.hp549733, r := 235767, t := 402444, hrt := by decide, hc1 := Block45056.hc1549733, hpExp := Block45056.hpExp549733, ht := by decide },
  { original := ⟨45207, by norm_num⟩, p := 549733, hp := Block45056.hp549733, r := 340666, t := 520906, hrt := by decide, hc1 := Block45056.hc1549733, hpExp := Block45056.hpExp549733, ht := by decide },
  { original := ⟨45208, by norm_num⟩, p := 549739, hp := Block45056.hp549739, r := 549316, t := 163889, hrt := by decide, hc1 := Block45056.hc1549739, hpExp := Block45056.hpExp549739, ht := by decide },
  { original := ⟨45209, by norm_num⟩, p := 549749, hp := Block45056.hp549749, r := 194913, t := 67164, hrt := by decide, hc1 := Block45056.hc1549749, hpExp := Block45056.hpExp549749, ht := by decide },
  { original := ⟨45210, by norm_num⟩, p := 549751, hp := Block45056.hp549751, r := 405983, t := 140927, hrt := by decide, hc1 := Block45056.hc1549751, hpExp := Block45056.hpExp549751, ht := by decide },
  { original := ⟨45211, by norm_num⟩, p := 549751, hp := Block45056.hp549751, r := 481297, t := 154674, hrt := by decide, hc1 := Block45056.hc1549751, hpExp := Block45056.hpExp549751, ht := by decide },
  { original := ⟨45212, by norm_num⟩, p := 549751, hp := Block45056.hp549751, r := 501847, t := 254150, hrt := by decide, hc1 := Block45056.hc1549751, hpExp := Block45056.hpExp549751, ht := by decide },
  { original := ⟨45213, by norm_num⟩, p := 549767, hp := Block45056.hp549767, r := 138435, t := 405438, hrt := by decide, hc1 := Block45056.hc1549767, hpExp := Block45056.hpExp549767, ht := by decide },
  { original := ⟨45214, by norm_num⟩, p := 549817, hp := Block45056.hp549817, r := 313495, t := 422867, hrt := by decide, hc1 := Block45056.hc1549817, hpExp := Block45056.hpExp549817, ht := by decide },
  { original := ⟨45215, by norm_num⟩, p := 549833, hp := Block45056.hp549833, r := 517310, t := 382363, hrt := by decide, hc1 := Block45056.hc1549833, hpExp := Block45056.hpExp549833, ht := by decide },
  { original := ⟨45216, by norm_num⟩, p := 549863, hp := Block45056.hp549863, r := 320785, t := 162194, hrt := by decide, hc1 := Block45056.hc1549863, hpExp := Block45056.hpExp549863, ht := by decide },
  { original := ⟨45217, by norm_num⟩, p := 549877, hp := Block45056.hp549877, r := 175430, t := 48772, hrt := by decide, hc1 := Block45056.hc1549877, hpExp := Block45056.hpExp549877, ht := by decide },
  { original := ⟨45218, by norm_num⟩, p := 549877, hp := Block45056.hp549877, r := 241832, t := 415288, hrt := by decide, hc1 := Block45056.hc1549877, hpExp := Block45056.hpExp549877, ht := by decide },
  { original := ⟨45219, by norm_num⟩, p := 549877, hp := Block45056.hp549877, r := 515951, t := 85817, hrt := by decide, hc1 := Block45056.hc1549877, hpExp := Block45056.hpExp549877, ht := by decide },
  { original := ⟨45220, by norm_num⟩, p := 549937, hp := Block45056.hp549937, r := 6977, t := 58231, hrt := by decide, hc1 := Block45056.hc1549937, hpExp := Block45056.hpExp549937, ht := by decide },
  { original := ⟨45221, by norm_num⟩, p := 549943, hp := Block45056.hp549943, r := 477900, t := 157991, hrt := by decide, hc1 := Block45056.hc1549943, hpExp := Block45056.hpExp549943, ht := by decide },
  { original := ⟨45222, by norm_num⟩, p := 549949, hp := Block45056.hp549949, r := 454838, t := 417196, hrt := by decide, hc1 := Block45056.hc1549949, hpExp := Block45056.hpExp549949, ht := by decide },
  { original := ⟨45223, by norm_num⟩, p := 549977, hp := Block45056.hp549977, r := 47538, t := 263516, hrt := by decide, hc1 := Block45056.hc1549977, hpExp := Block45056.hpExp549977, ht := by decide },
  { original := ⟨45224, by norm_num⟩, p := 549979, hp := Block45056.hp549979, r := 438008, t := 103016, hrt := by decide, hc1 := Block45056.hc1549979, hpExp := Block45056.hpExp549979, ht := by decide },
  { original := ⟨45225, by norm_num⟩, p := 549979, hp := Block45056.hp549979, r := 460771, t := 52027, hrt := by decide, hc1 := Block45056.hc1549979, hpExp := Block45056.hpExp549979, ht := by decide },
  { original := ⟨45226, by norm_num⟩, p := 549979, hp := Block45056.hp549979, r := 510435, t := 394936, hrt := by decide, hc1 := Block45056.hc1549979, hpExp := Block45056.hpExp549979, ht := by decide },
  { original := ⟨45227, by norm_num⟩, p := 550007, hp := Block45056.hp550007, r := 462612, t := 59366, hrt := by decide, hc1 := Block45056.hc1550007, hpExp := Block45056.hpExp550007, ht := by decide },
  { original := ⟨45228, by norm_num⟩, p := 550027, hp := Block45056.hp550027, r := 390656, t := 37969, hrt := by decide, hc1 := Block45056.hc1550027, hpExp := Block45056.hpExp550027, ht := by decide },
  { original := ⟨45229, by norm_num⟩, p := 550061, hp := Block45056.hp550061, r := 63450, t := 451559, hrt := by decide, hc1 := Block45056.hc1550061, hpExp := Block45056.hpExp550061, ht := by decide },
  { original := ⟨45230, by norm_num⟩, p := 550073, hp := Block45056.hp550073, r := 495179, t := 140078, hrt := by decide, hc1 := Block45056.hc1550073, hpExp := Block45056.hpExp550073, ht := by decide },
  { original := ⟨45231, by norm_num⟩, p := 550111, hp := Block45056.hp550111, r := 45316, t := 304403, hrt := by decide, hc1 := Block45056.hc1550111, hpExp := Block45056.hpExp550111, ht := by decide },
  { original := ⟨45232, by norm_num⟩, p := 550127, hp := Block45056.hp550127, r := 27320, t := 296077, hrt := by decide, hc1 := Block45056.hc1550127, hpExp := Block45056.hpExp550127, ht := by decide },
  { original := ⟨45233, by norm_num⟩, p := 550127, hp := Block45056.hp550127, r := 287633, t := 183907, hrt := by decide, hc1 := Block45056.hc1550127, hpExp := Block45056.hpExp550127, ht := by decide },
  { original := ⟨45234, by norm_num⟩, p := 550127, hp := Block45056.hp550127, r := 378147, t := 70143, hrt := by decide, hc1 := Block45056.hc1550127, hpExp := Block45056.hpExp550127, ht := by decide },
  { original := ⟨45235, by norm_num⟩, p := 550129, hp := Block45056.hp550129, r := 130038, t := 326298, hrt := by decide, hc1 := Block45056.hc1550129, hpExp := Block45056.hpExp550129, ht := by decide },
  { original := ⟨45236, by norm_num⟩, p := 550139, hp := Block45056.hp550139, r := 193932, t := 151924, hrt := by decide, hc1 := Block45056.hc1550139, hpExp := Block45056.hpExp550139, ht := by decide },
  { original := ⟨45237, by norm_num⟩, p := 550139, hp := Block45056.hp550139, r := 296751, t := 300609, hrt := by decide, hc1 := Block45056.hc1550139, hpExp := Block45056.hpExp550139, ht := by decide },
  { original := ⟨45238, by norm_num⟩, p := 550139, hp := Block45056.hp550139, r := 341068, t := 97606, hrt := by decide, hc1 := Block45056.hc1550139, hpExp := Block45056.hpExp550139, ht := by decide },
  { original := ⟨45239, by norm_num⟩, p := 550169, hp := Block45056.hp550169, r := 140160, t := 441141, hrt := by decide, hc1 := Block45056.hc1550169, hpExp := Block45056.hpExp550169, ht := by decide },
  { original := ⟨45240, by norm_num⟩, p := 550169, hp := Block45056.hp550169, r := 465862, t := 252105, hrt := by decide, hc1 := Block45056.hc1550169, hpExp := Block45056.hpExp550169, ht := by decide },
  { original := ⟨45241, by norm_num⟩, p := 550169, hp := Block45056.hp550169, r := 470196, t := 407092, hrt := by decide, hc1 := Block45056.hc1550169, hpExp := Block45056.hpExp550169, ht := by decide },
  { original := ⟨45242, by norm_num⟩, p := 550177, hp := Block45056.hp550177, r := 366471, t := 531692, hrt := by decide, hc1 := Block45056.hc1550177, hpExp := Block45056.hpExp550177, ht := by decide },
  { original := ⟨45243, by norm_num⟩, p := 550189, hp := Block45056.hp550189, r := 522971, t := 42213, hrt := by decide, hc1 := Block45056.hc1550189, hpExp := Block45056.hpExp550189, ht := by decide },
  { original := ⟨45244, by norm_num⟩, p := 550241, hp := Block45056.hp550241, r := 111035, t := 135302, hrt := by decide, hc1 := Block45056.hc1550241, hpExp := Block45056.hpExp550241, ht := by decide },
  { original := ⟨45245, by norm_num⟩, p := 550241, hp := Block45056.hp550241, r := 156200, t := 167293, hrt := by decide, hc1 := Block45056.hc1550241, hpExp := Block45056.hpExp550241, ht := by decide },
  { original := ⟨45246, by norm_num⟩, p := 550241, hp := Block45056.hp550241, r := 352460, t := 247646, hrt := by decide, hc1 := Block45056.hc1550241, hpExp := Block45056.hpExp550241, ht := by decide },
  { original := ⟨45247, by norm_num⟩, p := 550267, hp := Block45056.hp550267, r := 47935, t := 216568, hrt := by decide, hc1 := Block45056.hc1550267, hpExp := Block45056.hpExp550267, ht := by decide },
  { original := ⟨45248, by norm_num⟩, p := 550267, hp := Block45056.hp550267, r := 132473, t := 549086, hrt := by decide, hc1 := Block45056.hc1550267, hpExp := Block45056.hpExp550267, ht := by decide },
  { original := ⟨45249, by norm_num⟩, p := 550267, hp := Block45056.hp550267, r := 242943, t := 334880, hrt := by decide, hc1 := Block45056.hc1550267, hpExp := Block45056.hpExp550267, ht := by decide },
  { original := ⟨45250, by norm_num⟩, p := 550279, hp := Block45056.hp550279, r := 369869, t := 41456, hrt := by decide, hc1 := Block45056.hc1550279, hpExp := Block45056.hpExp550279, ht := by decide },
  { original := ⟨45251, by norm_num⟩, p := 550289, hp := Block45056.hp550289, r := 428263, t := 355781, hrt := by decide, hc1 := Block45056.hc1550289, hpExp := Block45056.hpExp550289, ht := by decide },
  { original := ⟨45252, by norm_num⟩, p := 550289, hp := Block45056.hp550289, r := 464759, t := 503458, hrt := by decide, hc1 := Block45056.hc1550289, hpExp := Block45056.hpExp550289, ht := by decide },
  { original := ⟨45253, by norm_num⟩, p := 550289, hp := Block45056.hp550289, r := 484534, t := 241339, hrt := by decide, hc1 := Block45056.hc1550289, hpExp := Block45056.hpExp550289, ht := by decide },
  { original := ⟨45254, by norm_num⟩, p := 550309, hp := Block45056.hp550309, r := 35178, t := 477500, hrt := by decide, hc1 := Block45056.hc1550309, hpExp := Block45056.hpExp550309, ht := by decide },
  { original := ⟨45255, by norm_num⟩, p := 550351, hp := Block45056.hp550351, r := 482839, t := 324095, hrt := by decide, hc1 := Block45056.hc1550351, hpExp := Block45056.hpExp550351, ht := by decide },
  { original := ⟨45256, by norm_num⟩, p := 550369, hp := Block45056.hp550369, r := 34262, t := 85361, hrt := by decide, hc1 := Block45056.hc1550369, hpExp := Block45056.hpExp550369, ht := by decide },
  { original := ⟨45257, by norm_num⟩, p := 550369, hp := Block45056.hp550369, r := 44050, t := 543999, hrt := by decide, hc1 := Block45056.hc1550369, hpExp := Block45056.hpExp550369, ht := by decide },
  { original := ⟨45258, by norm_num⟩, p := 550369, hp := Block45056.hp550369, r := 339934, t := 471378, hrt := by decide, hc1 := Block45056.hc1550369, hpExp := Block45056.hpExp550369, ht := by decide },
  { original := ⟨45259, by norm_num⟩, p := 550379, hp := Block45056.hp550379, r := 214655, t := 418870, hrt := by decide, hc1 := Block45056.hc1550379, hpExp := Block45056.hpExp550379, ht := by decide },
  { original := ⟨45260, by norm_num⟩, p := 550427, hp := Block45056.hp550427, r := 450816, t := 200012, hrt := by decide, hc1 := Block45056.hc1550427, hpExp := Block45056.hpExp550427, ht := by decide },
  { original := ⟨45261, by norm_num⟩, p := 550441, hp := Block45056.hp550441, r := 183628, t := 457615, hrt := by decide, hc1 := Block45056.hc1550441, hpExp := Block45056.hpExp550441, ht := by decide },
  { original := ⟨45262, by norm_num⟩, p := 550457, hp := Block45056.hp550457, r := 474330, t := 463970, hrt := by decide, hc1 := Block45056.hc1550457, hpExp := Block45056.hpExp550457, ht := by decide },
  { original := ⟨45263, by norm_num⟩, p := 550471, hp := Block45056.hp550471, r := 210515, t := 166913, hrt := by decide, hc1 := Block45056.hc1550471, hpExp := Block45056.hpExp550471, ht := by decide },
  { original := ⟨45264, by norm_num⟩, p := 550471, hp := Block45056.hp550471, r := 256818, t := 113892, hrt := by decide, hc1 := Block45056.hc1550471, hpExp := Block45056.hpExp550471, ht := by decide },
  { original := ⟨45265, by norm_num⟩, p := 550471, hp := Block45056.hp550471, r := 405179, t := 269666, hrt := by decide, hc1 := Block45056.hc1550471, hpExp := Block45056.hpExp550471, ht := by decide },
  { original := ⟨45266, by norm_num⟩, p := 550541, hp := Block45056.hp550541, r := 196010, t := 42074, hrt := by decide, hc1 := Block45056.hc1550541, hpExp := Block45056.hpExp550541, ht := by decide },
  { original := ⟨45267, by norm_num⟩, p := 550553, hp := Block45056.hp550553, r := 217498, t := 503286, hrt := by decide, hc1 := Block45056.hc1550553, hpExp := Block45056.hpExp550553, ht := by decide },
  { original := ⟨45268, by norm_num⟩, p := 550553, hp := Block45056.hp550553, r := 417700, t := 505807, hrt := by decide, hc1 := Block45056.hc1550553, hpExp := Block45056.hpExp550553, ht := by decide },
  { original := ⟨45269, by norm_num⟩, p := 550553, hp := Block45056.hp550553, r := 530556, t := 92013, hrt := by decide, hc1 := Block45056.hc1550553, hpExp := Block45056.hpExp550553, ht := by decide },
  { original := ⟨45270, by norm_num⟩, p := 550609, hp := Block45056.hp550609, r := 502402, t := 509291, hrt := by decide, hc1 := Block45056.hc1550609, hpExp := Block45056.hpExp550609, ht := by decide },
  { original := ⟨45271, by norm_num⟩, p := 550631, hp := Block45056.hp550631, r := 295037, t := 528021, hrt := by decide, hc1 := Block45056.hc1550631, hpExp := Block45056.hpExp550631, ht := by decide },
  { original := ⟨45272, by norm_num⟩, p := 550637, hp := Block45056.hp550637, r := 206876, t := 360451, hrt := by decide, hc1 := Block45056.hc1550637, hpExp := Block45056.hpExp550637, ht := by decide },
  { original := ⟨45273, by norm_num⟩, p := 550637, hp := Block45056.hp550637, r := 314336, t := 475464, hrt := by decide, hc1 := Block45056.hc1550637, hpExp := Block45056.hpExp550637, ht := by decide },
  { original := ⟨45274, by norm_num⟩, p := 550637, hp := Block45056.hp550637, r := 320827, t := 265359, hrt := by decide, hc1 := Block45056.hc1550637, hpExp := Block45056.hpExp550637, ht := by decide },
  { original := ⟨45275, by norm_num⟩, p := 550657, hp := Block45056.hp550657, r := 354755, t := 223261, hrt := by decide, hc1 := Block45056.hc1550657, hpExp := Block45056.hpExp550657, ht := by decide },
  { original := ⟨45276, by norm_num⟩, p := 550657, hp := Block45056.hp550657, r := 360338, t := 3120, hrt := by decide, hc1 := Block45056.hc1550657, hpExp := Block45056.hpExp550657, ht := by decide },
  { original := ⟨45277, by norm_num⟩, p := 550657, hp := Block45056.hp550657, r := 471264, t := 324276, hrt := by decide, hc1 := Block45056.hc1550657, hpExp := Block45056.hpExp550657, ht := by decide },
  { original := ⟨45278, by norm_num⟩, p := 550661, hp := Block45056.hp550661, r := 356670, t := 43997, hrt := by decide, hc1 := Block45056.hc1550661, hpExp := Block45056.hpExp550661, ht := by decide },
  { original := ⟨45279, by norm_num⟩, p := 550663, hp := Block45056.hp550663, r := 105012, t := 410021, hrt := by decide, hc1 := Block45056.hc1550663, hpExp := Block45056.hpExp550663, ht := by decide },
  { original := ⟨45280, by norm_num⟩, p := 550679, hp := Block45056.hp550679, r := 464688, t := 263015, hrt := by decide, hc1 := Block45056.hc1550679, hpExp := Block45056.hpExp550679, ht := by decide },
  { original := ⟨45281, by norm_num⟩, p := 550691, hp := Block45056.hp550691, r := 39263, t := 42888, hrt := by decide, hc1 := Block45056.hc1550691, hpExp := Block45056.hpExp550691, ht := by decide },
  { original := ⟨45282, by norm_num⟩, p := 550691, hp := Block45056.hp550691, r := 313400, t := 70337, hrt := by decide, hc1 := Block45056.hc1550691, hpExp := Block45056.hpExp550691, ht := by decide },
  { original := ⟨45283, by norm_num⟩, p := 550691, hp := Block45056.hp550691, r := 466733, t := 437466, hrt := by decide, hc1 := Block45056.hc1550691, hpExp := Block45056.hpExp550691, ht := by decide },
  { original := ⟨45284, by norm_num⟩, p := 550703, hp := Block45056.hp550703, r := 39914, t := 161197, hrt := by decide, hc1 := Block45056.hc1550703, hpExp := Block45056.hpExp550703, ht := by decide },
  { original := ⟨45285, by norm_num⟩, p := 550717, hp := Block45056.hp550717, r := 71732, t := 346708, hrt := by decide, hc1 := Block45056.hc1550717, hpExp := Block45056.hpExp550717, ht := by decide },
  { original := ⟨45286, by norm_num⟩, p := 550721, hp := Block45056.hp550721, r := 428705, t := 368803, hrt := by decide, hc1 := Block45056.hc1550721, hpExp := Block45056.hpExp550721, ht := by decide },
  { original := ⟨45287, by norm_num⟩, p := 550733, hp := Block45056.hp550733, r := 422304, t := 495658, hrt := by decide, hc1 := Block45056.hc1550733, hpExp := Block45056.hpExp550733, ht := by decide },
  { original := ⟨45288, by norm_num⟩, p := 550757, hp := Block45056.hp550757, r := 334476, t := 500448, hrt := by decide, hc1 := Block45056.hc1550757, hpExp := Block45056.hpExp550757, ht := by decide },
  { original := ⟨45289, by norm_num⟩, p := 550757, hp := Block45056.hp550757, r := 420835, t := 15414, hrt := by decide, hc1 := Block45056.hc1550757, hpExp := Block45056.hpExp550757, ht := by decide },
  { original := ⟨45290, by norm_num⟩, p := 550757, hp := Block45056.hp550757, r := 506911, t := 34895, hrt := by decide, hc1 := Block45056.hc1550757, hpExp := Block45056.hpExp550757, ht := by decide },
  { original := ⟨45291, by norm_num⟩, p := 550763, hp := Block45056.hp550763, r := 41433, t := 218546, hrt := by decide, hc1 := Block45056.hc1550763, hpExp := Block45056.hpExp550763, ht := by decide },
  { original := ⟨45292, by norm_num⟩, p := 550763, hp := Block45056.hp550763, r := 98996, t := 175323, hrt := by decide, hc1 := Block45056.hc1550763, hpExp := Block45056.hpExp550763, ht := by decide },
  { original := ⟨45293, by norm_num⟩, p := 550763, hp := Block45056.hp550763, r := 373111, t := 156894, hrt := by decide, hc1 := Block45056.hc1550763, hpExp := Block45056.hpExp550763, ht := by decide },
  { original := ⟨45294, by norm_num⟩, p := 550801, hp := Block45056.hp550801, r := 69362, t := 345950, hrt := by decide, hc1 := Block45056.hc1550801, hpExp := Block45056.hpExp550801, ht := by decide },
  { original := ⟨45295, by norm_num⟩, p := 550811, hp := Block45056.hp550811, r := 115909, t := 54447, hrt := by decide, hc1 := Block45056.hc1550811, hpExp := Block45056.hpExp550811, ht := by decide },
  { original := ⟨45296, by norm_num⟩, p := 550813, hp := Block45056.hp550813, r := 258019, t := 500685, hrt := by decide, hc1 := Block45056.hc1550813, hpExp := Block45056.hpExp550813, ht := by decide },
  { original := ⟨45297, by norm_num⟩, p := 550843, hp := Block45056.hp550843, r := 247476, t := 471720, hrt := by decide, hc1 := Block45056.hc1550843, hpExp := Block45056.hpExp550843, ht := by decide },
  { original := ⟨45298, by norm_num⟩, p := 550903, hp := Block45056.hp550903, r := 353068, t := 62872, hrt := by decide, hc1 := Block45056.hc1550903, hpExp := Block45056.hpExp550903, ht := by decide },
  { original := ⟨45299, by norm_num⟩, p := 550909, hp := Block45056.hp550909, r := 338438, t := 102483, hrt := by decide, hc1 := Block45056.hc1550909, hpExp := Block45056.hpExp550909, ht := by decide },
  { original := ⟨45300, by norm_num⟩, p := 550937, hp := Block45056.hp550937, r := 429596, t := 255520, hrt := by decide, hc1 := Block45056.hc1550937, hpExp := Block45056.hpExp550937, ht := by decide },
  { original := ⟨45301, by norm_num⟩, p := 550951, hp := Block45056.hp550951, r := 401623, t := 349119, hrt := by decide, hc1 := Block45056.hc1550951, hpExp := Block45056.hpExp550951, ht := by decide },
  { original := ⟨45302, by norm_num⟩, p := 550961, hp := Block45056.hp550961, r := 465281, t := 525700, hrt := by decide, hc1 := Block45056.hc1550961, hpExp := Block45056.hpExp550961, ht := by decide },
  { original := ⟨45303, by norm_num⟩, p := 550969, hp := Block45056.hp550969, r := 325130, t := 507843, hrt := by decide, hc1 := Block45056.hc1550969, hpExp := Block45056.hpExp550969, ht := by decide },
  { original := ⟨45304, by norm_num⟩, p := 550973, hp := Block45056.hp550973, r := 290, t := 549388, hrt := by decide, hc1 := Block45056.hc1550973, hpExp := Block45056.hpExp550973, ht := by decide },
  { original := ⟨45305, by norm_num⟩, p := 550993, hp := Block45056.hp550993, r := 95800, t := 256920, hrt := by decide, hc1 := Block45056.hc1550993, hpExp := Block45056.hpExp550993, ht := by decide },
  { original := ⟨45306, by norm_num⟩, p := 551003, hp := Block45056.hp551003, r := 17338, t := 352701, hrt := by decide, hc1 := Block45056.hc1551003, hpExp := Block45056.hpExp551003, ht := by decide },
  { original := ⟨45307, by norm_num⟩, p := 551003, hp := Block45056.hp551003, r := 423584, t := 508824, hrt := by decide, hc1 := Block45056.hc1551003, hpExp := Block45056.hpExp551003, ht := by decide },
  { original := ⟨45308, by norm_num⟩, p := 551003, hp := Block45056.hp551003, r := 517519, t := 240481, hrt := by decide, hc1 := Block45056.hc1551003, hpExp := Block45056.hpExp551003, ht := by decide },
  { original := ⟨45309, by norm_num⟩, p := 551027, hp := Block45056.hp551027, r := 216807, t := 98265, hrt := by decide, hc1 := Block45056.hc1551027, hpExp := Block45056.hpExp551027, ht := by decide },
  { original := ⟨45310, by norm_num⟩, p := 551039, hp := Block45056.hp551039, r := 364547, t := 135043, hrt := by decide, hc1 := Block45056.hc1551039, hpExp := Block45056.hpExp551039, ht := by decide },
  { original := ⟨45311, by norm_num⟩, p := 551063, hp := Block45056.hp551063, r := 129266, t := 31271, hrt := by decide, hc1 := Block45056.hc1551063, hpExp := Block45056.hpExp551063, ht := by decide },
  { original := ⟨45312, by norm_num⟩, p := 551063, hp := Block45056.hp551063, r := 141651, t := 172533, hrt := by decide, hc1 := Block45056.hc1551063, hpExp := Block45056.hpExp551063, ht := by decide },
  { original := ⟨45313, by norm_num⟩, p := 551063, hp := Block45056.hp551063, r := 438271, t := 347259, hrt := by decide, hc1 := Block45056.hc1551063, hpExp := Block45056.hpExp551063, ht := by decide },
  { original := ⟨45314, by norm_num⟩, p := 551093, hp := Block45056.hp551093, r := 487691, t := 263603, hrt := by decide, hc1 := Block45056.hc1551093, hpExp := Block45056.hpExp551093, ht := by decide },
  { original := ⟨45315, by norm_num⟩, p := 551099, hp := Block45056.hp551099, r := 130, t := 61964, hrt := by decide, hc1 := Block45056.hc1551099, hpExp := Block45056.hpExp551099, ht := by decide },
  { original := ⟨45316, by norm_num⟩, p := 551107, hp := Block45056.hp551107, r := 527299, t := 394435, hrt := by decide, hc1 := Block45056.hc1551107, hpExp := Block45056.hpExp551107, ht := by decide },
  { original := ⟨45317, by norm_num⟩, p := 551113, hp := Block45056.hp551113, r := 283398, t := 363345, hrt := by decide, hc1 := Block45056.hc1551113, hpExp := Block45056.hpExp551113, ht := by decide },
  { original := ⟨45318, by norm_num⟩, p := 551129, hp := Block45056.hp551129, r := 473271, t := 70952, hrt := by decide, hc1 := Block45056.hc1551129, hpExp := Block45056.hpExp551129, ht := by decide },
  { original := ⟨45319, by norm_num⟩, p := 551143, hp := Block45056.hp551143, r := 75188, t := 299694, hrt := by decide, hc1 := Block45056.hc1551143, hpExp := Block45056.hpExp551143, ht := by decide },
  { original := ⟨45320, by norm_num⟩, p := 551179, hp := Block45056.hp551179, r := 72192, t := 300146, hrt := by decide, hc1 := Block45056.hc1551179, hpExp := Block45056.hpExp551179, ht := by decide },
  { original := ⟨45321, by norm_num⟩, p := 551197, hp := Block45056.hp551197, r := 125262, t := 164879, hrt := by decide, hc1 := Block45056.hc1551197, hpExp := Block45056.hpExp551197, ht := by decide },
  { original := ⟨45322, by norm_num⟩, p := 551197, hp := Block45056.hp551197, r := 247996, t := 136296, hrt := by decide, hc1 := Block45056.hc1551197, hpExp := Block45056.hpExp551197, ht := by decide },
  { original := ⟨45323, by norm_num⟩, p := 551197, hp := Block45056.hp551197, r := 451093, t := 250022, hrt := by decide, hc1 := Block45056.hc1551197, hpExp := Block45056.hpExp551197, ht := by decide },
  { original := ⟨45324, by norm_num⟩, p := 551207, hp := Block45056.hp551207, r := 63643, t := 425504, hrt := by decide, hc1 := Block45056.hc1551207, hpExp := Block45056.hpExp551207, ht := by decide },
  { original := ⟨45325, by norm_num⟩, p := 551207, hp := Block45056.hp551207, r := 89305, t := 398725, hrt := by decide, hc1 := Block45056.hc1551207, hpExp := Block45056.hpExp551207, ht := by decide },
  { original := ⟨45326, by norm_num⟩, p := 551207, hp := Block45056.hp551207, r := 191376, t := 278185, hrt := by decide, hc1 := Block45056.hc1551207, hpExp := Block45056.hpExp551207, ht := by decide },
  { original := ⟨45327, by norm_num⟩, p := 551219, hp := Block45056.hp551219, r := 64809, t := 514487, hrt := by decide, hc1 := Block45056.hc1551219, hpExp := Block45056.hpExp551219, ht := by decide },
  { original := ⟨45328, by norm_num⟩, p := 551231, hp := Block45056.hp551231, r := 352620, t := 264636, hrt := by decide, hc1 := Block45056.hc1551231, hpExp := Block45056.hpExp551231, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime45056 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert45056 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert45056_original : CertSeq 45056 cert45056 := by intro i; fin_cases i <;> rfl

theorem cert45056_rawRoot (i : Fin 256) : rawEval (cert45056 i).p (cert45056 i).r = 0 := by
  exact cert_rawRoot (cert45056 i)

@[simp] theorem prime45056_absNorm (i : Fin 256) :
    (prime45056 i).asIdeal.absNorm = (cert45056 i).p := by
  simp [prime45056]

@[simp] theorem prime45056_inertiaDeg (i : Fin 256) :
    (prime45056 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime45056]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert45056_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert45056_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime45056_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime45056_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
