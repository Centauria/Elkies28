import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block77056
theorem hp980731 : Nat.Prime 980731 := by norm_num
theorem hc1980731 : (K28Cubic.c1 : ZMod 980731) ≠ 0 := by decide
theorem hpExp980731 : ¬ 980731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 980731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp980803 : Nat.Prime 980803 := by norm_num
theorem hc1980803 : (K28Cubic.c1 : ZMod 980803) ≠ 0 := by decide
theorem hpExp980803 : ¬ 980803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 980803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp980827 : Nat.Prime 980827 := by norm_num
theorem hc1980827 : (K28Cubic.c1 : ZMod 980827) ≠ 0 := by decide
theorem hpExp980827 : ¬ 980827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 980827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp980831 : Nat.Prime 980831 := by norm_num
theorem hc1980831 : (K28Cubic.c1 : ZMod 980831) ≠ 0 := by decide
theorem hpExp980831 : ¬ 980831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 980831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp980851 : Nat.Prime 980851 := by norm_num
theorem hc1980851 : (K28Cubic.c1 : ZMod 980851) ≠ 0 := by decide
theorem hpExp980851 : ¬ 980851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 980851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp980887 : Nat.Prime 980887 := by norm_num
theorem hc1980887 : (K28Cubic.c1 : ZMod 980887) ≠ 0 := by decide
theorem hpExp980887 : ¬ 980887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 980887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp980893 : Nat.Prime 980893 := by norm_num
theorem hc1980893 : (K28Cubic.c1 : ZMod 980893) ≠ 0 := by decide
theorem hpExp980893 : ¬ 980893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 980893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp980897 : Nat.Prime 980897 := by norm_num
theorem hc1980897 : (K28Cubic.c1 : ZMod 980897) ≠ 0 := by decide
theorem hpExp980897 : ¬ 980897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 980897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp980911 : Nat.Prime 980911 := by norm_num
theorem hc1980911 : (K28Cubic.c1 : ZMod 980911) ≠ 0 := by decide
theorem hpExp980911 : ¬ 980911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 980911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp980921 : Nat.Prime 980921 := by norm_num
theorem hc1980921 : (K28Cubic.c1 : ZMod 980921) ≠ 0 := by decide
theorem hpExp980921 : ¬ 980921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 980921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp980957 : Nat.Prime 980957 := by norm_num
theorem hc1980957 : (K28Cubic.c1 : ZMod 980957) ≠ 0 := by decide
theorem hpExp980957 : ¬ 980957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 980957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp980999 : Nat.Prime 980999 := by norm_num
theorem hc1980999 : (K28Cubic.c1 : ZMod 980999) ≠ 0 := by decide
theorem hpExp980999 : ¬ 980999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 980999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp981011 : Nat.Prime 981011 := by norm_num
theorem hc1981011 : (K28Cubic.c1 : ZMod 981011) ≠ 0 := by decide
theorem hpExp981011 : ¬ 981011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 981011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp981017 : Nat.Prime 981017 := by norm_num
theorem hc1981017 : (K28Cubic.c1 : ZMod 981017) ≠ 0 := by decide
theorem hpExp981017 : ¬ 981017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 981017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp981023 : Nat.Prime 981023 := by norm_num
theorem hc1981023 : (K28Cubic.c1 : ZMod 981023) ≠ 0 := by decide
theorem hpExp981023 : ¬ 981023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 981023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp981037 : Nat.Prime 981037 := by norm_num
theorem hc1981037 : (K28Cubic.c1 : ZMod 981037) ≠ 0 := by decide
theorem hpExp981037 : ¬ 981037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 981037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp981049 : Nat.Prime 981049 := by norm_num
theorem hc1981049 : (K28Cubic.c1 : ZMod 981049) ≠ 0 := by decide
theorem hpExp981049 : ¬ 981049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 981049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp981067 : Nat.Prime 981067 := by norm_num
theorem hc1981067 : (K28Cubic.c1 : ZMod 981067) ≠ 0 := by decide
theorem hpExp981067 : ¬ 981067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 981067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp981133 : Nat.Prime 981133 := by norm_num
theorem hc1981133 : (K28Cubic.c1 : ZMod 981133) ≠ 0 := by decide
theorem hpExp981133 : ¬ 981133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 981133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp981139 : Nat.Prime 981139 := by norm_num
theorem hc1981139 : (K28Cubic.c1 : ZMod 981139) ≠ 0 := by decide
theorem hpExp981139 : ¬ 981139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 981139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp981173 : Nat.Prime 981173 := by norm_num
theorem hc1981173 : (K28Cubic.c1 : ZMod 981173) ≠ 0 := by decide
theorem hpExp981173 : ¬ 981173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 981173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp981187 : Nat.Prime 981187 := by norm_num
theorem hc1981187 : (K28Cubic.c1 : ZMod 981187) ≠ 0 := by decide
theorem hpExp981187 : ¬ 981187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 981187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp981199 : Nat.Prime 981199 := by norm_num
theorem hc1981199 : (K28Cubic.c1 : ZMod 981199) ≠ 0 := by decide
theorem hpExp981199 : ¬ 981199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 981199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp981209 : Nat.Prime 981209 := by norm_num
theorem hc1981209 : (K28Cubic.c1 : ZMod 981209) ≠ 0 := by decide
theorem hpExp981209 : ¬ 981209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 981209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp981221 : Nat.Prime 981221 := by norm_num
theorem hc1981221 : (K28Cubic.c1 : ZMod 981221) ≠ 0 := by decide
theorem hpExp981221 : ¬ 981221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 981221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp981241 : Nat.Prime 981241 := by norm_num
theorem hc1981241 : (K28Cubic.c1 : ZMod 981241) ≠ 0 := by decide
theorem hpExp981241 : ¬ 981241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 981241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp981283 : Nat.Prime 981283 := by norm_num
theorem hc1981283 : (K28Cubic.c1 : ZMod 981283) ≠ 0 := by decide
theorem hpExp981283 : ¬ 981283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 981283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp981287 : Nat.Prime 981287 := by norm_num
theorem hc1981287 : (K28Cubic.c1 : ZMod 981287) ≠ 0 := by decide
theorem hpExp981287 : ¬ 981287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 981287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp981289 : Nat.Prime 981289 := by norm_num
theorem hc1981289 : (K28Cubic.c1 : ZMod 981289) ≠ 0 := by decide
theorem hpExp981289 : ¬ 981289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 981289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp981301 : Nat.Prime 981301 := by norm_num
theorem hc1981301 : (K28Cubic.c1 : ZMod 981301) ≠ 0 := by decide
theorem hpExp981301 : ¬ 981301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 981301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp981311 : Nat.Prime 981311 := by norm_num
theorem hc1981311 : (K28Cubic.c1 : ZMod 981311) ≠ 0 := by decide
theorem hpExp981311 : ¬ 981311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 981311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp981319 : Nat.Prime 981319 := by norm_num
theorem hc1981319 : (K28Cubic.c1 : ZMod 981319) ≠ 0 := by decide
theorem hpExp981319 : ¬ 981319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 981319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp981373 : Nat.Prime 981373 := by norm_num
theorem hc1981373 : (K28Cubic.c1 : ZMod 981373) ≠ 0 := by decide
theorem hpExp981373 : ¬ 981373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 981373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp981377 : Nat.Prime 981377 := by norm_num
theorem hc1981377 : (K28Cubic.c1 : ZMod 981377) ≠ 0 := by decide
theorem hpExp981377 : ¬ 981377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 981377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp981391 : Nat.Prime 981391 := by norm_num
theorem hc1981391 : (K28Cubic.c1 : ZMod 981391) ≠ 0 := by decide
theorem hpExp981391 : ¬ 981391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 981391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp981397 : Nat.Prime 981397 := by norm_num
theorem hc1981397 : (K28Cubic.c1 : ZMod 981397) ≠ 0 := by decide
theorem hpExp981397 : ¬ 981397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 981397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp981419 : Nat.Prime 981419 := by norm_num
theorem hc1981419 : (K28Cubic.c1 : ZMod 981419) ≠ 0 := by decide
theorem hpExp981419 : ¬ 981419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 981419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp981437 : Nat.Prime 981437 := by norm_num
theorem hc1981437 : (K28Cubic.c1 : ZMod 981437) ≠ 0 := by decide
theorem hpExp981437 : ¬ 981437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 981437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp981439 : Nat.Prime 981439 := by norm_num
theorem hc1981439 : (K28Cubic.c1 : ZMod 981439) ≠ 0 := by decide
theorem hpExp981439 : ¬ 981439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 981439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp981451 : Nat.Prime 981451 := by norm_num
theorem hc1981451 : (K28Cubic.c1 : ZMod 981451) ≠ 0 := by decide
theorem hpExp981451 : ¬ 981451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 981451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp981481 : Nat.Prime 981481 := by norm_num
theorem hc1981481 : (K28Cubic.c1 : ZMod 981481) ≠ 0 := by decide
theorem hpExp981481 : ¬ 981481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 981481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp981493 : Nat.Prime 981493 := by norm_num
theorem hc1981493 : (K28Cubic.c1 : ZMod 981493) ≠ 0 := by decide
theorem hpExp981493 : ¬ 981493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 981493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp981517 : Nat.Prime 981517 := by norm_num
theorem hc1981517 : (K28Cubic.c1 : ZMod 981517) ≠ 0 := by decide
theorem hpExp981517 : ¬ 981517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 981517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp981523 : Nat.Prime 981523 := by norm_num
theorem hc1981523 : (K28Cubic.c1 : ZMod 981523) ≠ 0 := by decide
theorem hpExp981523 : ¬ 981523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 981523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp981569 : Nat.Prime 981569 := by norm_num
theorem hc1981569 : (K28Cubic.c1 : ZMod 981569) ≠ 0 := by decide
theorem hpExp981569 : ¬ 981569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 981569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp981577 : Nat.Prime 981577 := by norm_num
theorem hc1981577 : (K28Cubic.c1 : ZMod 981577) ≠ 0 := by decide
theorem hpExp981577 : ¬ 981577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 981577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp981587 : Nat.Prime 981587 := by norm_num
theorem hc1981587 : (K28Cubic.c1 : ZMod 981587) ≠ 0 := by decide
theorem hpExp981587 : ¬ 981587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 981587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp981599 : Nat.Prime 981599 := by norm_num
theorem hc1981599 : (K28Cubic.c1 : ZMod 981599) ≠ 0 := by decide
theorem hpExp981599 : ¬ 981599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 981599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp981623 : Nat.Prime 981623 := by norm_num
theorem hc1981623 : (K28Cubic.c1 : ZMod 981623) ≠ 0 := by decide
theorem hpExp981623 : ¬ 981623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 981623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp981691 : Nat.Prime 981691 := by norm_num
theorem hc1981691 : (K28Cubic.c1 : ZMod 981691) ≠ 0 := by decide
theorem hpExp981691 : ¬ 981691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 981691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp981697 : Nat.Prime 981697 := by norm_num
theorem hc1981697 : (K28Cubic.c1 : ZMod 981697) ≠ 0 := by decide
theorem hpExp981697 : ¬ 981697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 981697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp981703 : Nat.Prime 981703 := by norm_num
theorem hc1981703 : (K28Cubic.c1 : ZMod 981703) ≠ 0 := by decide
theorem hpExp981703 : ¬ 981703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 981703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp981713 : Nat.Prime 981713 := by norm_num
theorem hc1981713 : (K28Cubic.c1 : ZMod 981713) ≠ 0 := by decide
theorem hpExp981713 : ¬ 981713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 981713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp981769 : Nat.Prime 981769 := by norm_num
theorem hc1981769 : (K28Cubic.c1 : ZMod 981769) ≠ 0 := by decide
theorem hpExp981769 : ¬ 981769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 981769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp981797 : Nat.Prime 981797 := by norm_num
theorem hc1981797 : (K28Cubic.c1 : ZMod 981797) ≠ 0 := by decide
theorem hpExp981797 : ¬ 981797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 981797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp981811 : Nat.Prime 981811 := by norm_num
theorem hc1981811 : (K28Cubic.c1 : ZMod 981811) ≠ 0 := by decide
theorem hpExp981811 : ¬ 981811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 981811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp981887 : Nat.Prime 981887 := by norm_num
theorem hc1981887 : (K28Cubic.c1 : ZMod 981887) ≠ 0 := by decide
theorem hpExp981887 : ¬ 981887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 981887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp981889 : Nat.Prime 981889 := by norm_num
theorem hc1981889 : (K28Cubic.c1 : ZMod 981889) ≠ 0 := by decide
theorem hpExp981889 : ¬ 981889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 981889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp981913 : Nat.Prime 981913 := by norm_num
theorem hc1981913 : (K28Cubic.c1 : ZMod 981913) ≠ 0 := by decide
theorem hpExp981913 : ¬ 981913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 981913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp981919 : Nat.Prime 981919 := by norm_num
theorem hc1981919 : (K28Cubic.c1 : ZMod 981919) ≠ 0 := by decide
theorem hpExp981919 : ¬ 981919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 981919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp981941 : Nat.Prime 981941 := by norm_num
theorem hc1981941 : (K28Cubic.c1 : ZMod 981941) ≠ 0 := by decide
theorem hpExp981941 : ¬ 981941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 981941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp981947 : Nat.Prime 981947 := by norm_num
theorem hc1981947 : (K28Cubic.c1 : ZMod 981947) ≠ 0 := by decide
theorem hpExp981947 : ¬ 981947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 981947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp981961 : Nat.Prime 981961 := by norm_num
theorem hc1981961 : (K28Cubic.c1 : ZMod 981961) ≠ 0 := by decide
theorem hpExp981961 : ¬ 981961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 981961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp981979 : Nat.Prime 981979 := by norm_num
theorem hc1981979 : (K28Cubic.c1 : ZMod 981979) ≠ 0 := by decide
theorem hpExp981979 : ¬ 981979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 981979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp981983 : Nat.Prime 981983 := by norm_num
theorem hc1981983 : (K28Cubic.c1 : ZMod 981983) ≠ 0 := by decide
theorem hpExp981983 : ¬ 981983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 981983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp982021 : Nat.Prime 982021 := by norm_num
theorem hc1982021 : (K28Cubic.c1 : ZMod 982021) ≠ 0 := by decide
theorem hpExp982021 : ¬ 982021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 982021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp982057 : Nat.Prime 982057 := by norm_num
theorem hc1982057 : (K28Cubic.c1 : ZMod 982057) ≠ 0 := by decide
theorem hpExp982057 : ¬ 982057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 982057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp982061 : Nat.Prime 982061 := by norm_num
theorem hc1982061 : (K28Cubic.c1 : ZMod 982061) ≠ 0 := by decide
theorem hpExp982061 : ¬ 982061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 982061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp982063 : Nat.Prime 982063 := by norm_num
theorem hc1982063 : (K28Cubic.c1 : ZMod 982063) ≠ 0 := by decide
theorem hpExp982063 : ¬ 982063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 982063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp982087 : Nat.Prime 982087 := by norm_num
theorem hc1982087 : (K28Cubic.c1 : ZMod 982087) ≠ 0 := by decide
theorem hpExp982087 : ¬ 982087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 982087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp982097 : Nat.Prime 982097 := by norm_num
theorem hc1982097 : (K28Cubic.c1 : ZMod 982097) ≠ 0 := by decide
theorem hpExp982097 : ¬ 982097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 982097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp982099 : Nat.Prime 982099 := by norm_num
theorem hc1982099 : (K28Cubic.c1 : ZMod 982099) ≠ 0 := by decide
theorem hpExp982099 : ¬ 982099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 982099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp982103 : Nat.Prime 982103 := by norm_num
theorem hc1982103 : (K28Cubic.c1 : ZMod 982103) ≠ 0 := by decide
theorem hpExp982103 : ¬ 982103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 982103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp982117 : Nat.Prime 982117 := by norm_num
theorem hc1982117 : (K28Cubic.c1 : ZMod 982117) ≠ 0 := by decide
theorem hpExp982117 : ¬ 982117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 982117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp982147 : Nat.Prime 982147 := by norm_num
theorem hc1982147 : (K28Cubic.c1 : ZMod 982147) ≠ 0 := by decide
theorem hpExp982147 : ¬ 982147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 982147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp982151 : Nat.Prime 982151 := by norm_num
theorem hc1982151 : (K28Cubic.c1 : ZMod 982151) ≠ 0 := by decide
theorem hpExp982151 : ¬ 982151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 982151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp982171 : Nat.Prime 982171 := by norm_num
theorem hc1982171 : (K28Cubic.c1 : ZMod 982171) ≠ 0 := by decide
theorem hpExp982171 : ¬ 982171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 982171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp982187 : Nat.Prime 982187 := by norm_num
theorem hc1982187 : (K28Cubic.c1 : ZMod 982187) ≠ 0 := by decide
theorem hpExp982187 : ¬ 982187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 982187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp982211 : Nat.Prime 982211 := by norm_num
theorem hc1982211 : (K28Cubic.c1 : ZMod 982211) ≠ 0 := by decide
theorem hpExp982211 : ¬ 982211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 982211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp982213 : Nat.Prime 982213 := by norm_num
theorem hc1982213 : (K28Cubic.c1 : ZMod 982213) ≠ 0 := by decide
theorem hpExp982213 : ¬ 982213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 982213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp982271 : Nat.Prime 982271 := by norm_num
theorem hc1982271 : (K28Cubic.c1 : ZMod 982271) ≠ 0 := by decide
theorem hpExp982271 : ¬ 982271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 982271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp982273 : Nat.Prime 982273 := by norm_num
theorem hc1982273 : (K28Cubic.c1 : ZMod 982273) ≠ 0 := by decide
theorem hpExp982273 : ¬ 982273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 982273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp982321 : Nat.Prime 982321 := by norm_num
theorem hc1982321 : (K28Cubic.c1 : ZMod 982321) ≠ 0 := by decide
theorem hpExp982321 : ¬ 982321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 982321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp982339 : Nat.Prime 982339 := by norm_num
theorem hc1982339 : (K28Cubic.c1 : ZMod 982339) ≠ 0 := by decide
theorem hpExp982339 : ¬ 982339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 982339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp982343 : Nat.Prime 982343 := by norm_num
theorem hc1982343 : (K28Cubic.c1 : ZMod 982343) ≠ 0 := by decide
theorem hpExp982343 : ¬ 982343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 982343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp982363 : Nat.Prime 982363 := by norm_num
theorem hc1982363 : (K28Cubic.c1 : ZMod 982363) ≠ 0 := by decide
theorem hpExp982363 : ¬ 982363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 982363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp982393 : Nat.Prime 982393 := by norm_num
theorem hc1982393 : (K28Cubic.c1 : ZMod 982393) ≠ 0 := by decide
theorem hpExp982393 : ¬ 982393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 982393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp982453 : Nat.Prime 982453 := by norm_num
theorem hc1982453 : (K28Cubic.c1 : ZMod 982453) ≠ 0 := by decide
theorem hpExp982453 : ¬ 982453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 982453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp982489 : Nat.Prime 982489 := by norm_num
theorem hc1982489 : (K28Cubic.c1 : ZMod 982489) ≠ 0 := by decide
theorem hpExp982489 : ¬ 982489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 982489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp982559 : Nat.Prime 982559 := by norm_num
theorem hc1982559 : (K28Cubic.c1 : ZMod 982559) ≠ 0 := by decide
theorem hpExp982559 : ¬ 982559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 982559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp982571 : Nat.Prime 982571 := by norm_num
theorem hc1982571 : (K28Cubic.c1 : ZMod 982571) ≠ 0 := by decide
theorem hpExp982571 : ¬ 982571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 982571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp982577 : Nat.Prime 982577 := by norm_num
theorem hc1982577 : (K28Cubic.c1 : ZMod 982577) ≠ 0 := by decide
theorem hpExp982577 : ¬ 982577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 982577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp982589 : Nat.Prime 982589 := by norm_num
theorem hc1982589 : (K28Cubic.c1 : ZMod 982589) ≠ 0 := by decide
theorem hpExp982589 : ¬ 982589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 982589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp982603 : Nat.Prime 982603 := by norm_num
theorem hc1982603 : (K28Cubic.c1 : ZMod 982603) ≠ 0 := by decide
theorem hpExp982603 : ¬ 982603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 982603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp982613 : Nat.Prime 982613 := by norm_num
theorem hc1982613 : (K28Cubic.c1 : ZMod 982613) ≠ 0 := by decide
theorem hpExp982613 : ¬ 982613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 982613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp982621 : Nat.Prime 982621 := by norm_num
theorem hc1982621 : (K28Cubic.c1 : ZMod 982621) ≠ 0 := by decide
theorem hpExp982621 : ¬ 982621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 982621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp982633 : Nat.Prime 982633 := by norm_num
theorem hc1982633 : (K28Cubic.c1 : ZMod 982633) ≠ 0 := by decide
theorem hpExp982633 : ¬ 982633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 982633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp982643 : Nat.Prime 982643 := by norm_num
theorem hc1982643 : (K28Cubic.c1 : ZMod 982643) ≠ 0 := by decide
theorem hpExp982643 : ¬ 982643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 982643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp982687 : Nat.Prime 982687 := by norm_num
theorem hc1982687 : (K28Cubic.c1 : ZMod 982687) ≠ 0 := by decide
theorem hpExp982687 : ¬ 982687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 982687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp982693 : Nat.Prime 982693 := by norm_num
theorem hc1982693 : (K28Cubic.c1 : ZMod 982693) ≠ 0 := by decide
theorem hpExp982693 : ¬ 982693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 982693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp982741 : Nat.Prime 982741 := by norm_num
theorem hc1982741 : (K28Cubic.c1 : ZMod 982741) ≠ 0 := by decide
theorem hpExp982741 : ¬ 982741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 982741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp982759 : Nat.Prime 982759 := by norm_num
theorem hc1982759 : (K28Cubic.c1 : ZMod 982759) ≠ 0 := by decide
theorem hpExp982759 : ¬ 982759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 982759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp982777 : Nat.Prime 982777 := by norm_num
theorem hc1982777 : (K28Cubic.c1 : ZMod 982777) ≠ 0 := by decide
theorem hpExp982777 : ¬ 982777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 982777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp982783 : Nat.Prime 982783 := by norm_num
theorem hc1982783 : (K28Cubic.c1 : ZMod 982783) ≠ 0 := by decide
theorem hpExp982783 : ¬ 982783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 982783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp982789 : Nat.Prime 982789 := by norm_num
theorem hc1982789 : (K28Cubic.c1 : ZMod 982789) ≠ 0 := by decide
theorem hpExp982789 : ¬ 982789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 982789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp982843 : Nat.Prime 982843 := by norm_num
theorem hc1982843 : (K28Cubic.c1 : ZMod 982843) ≠ 0 := by decide
theorem hpExp982843 : ¬ 982843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 982843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp982847 : Nat.Prime 982847 := by norm_num
theorem hc1982847 : (K28Cubic.c1 : ZMod 982847) ≠ 0 := by decide
theorem hpExp982847 : ¬ 982847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 982847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp982867 : Nat.Prime 982867 := by norm_num
theorem hc1982867 : (K28Cubic.c1 : ZMod 982867) ≠ 0 := by decide
theorem hpExp982867 : ¬ 982867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 982867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp982871 : Nat.Prime 982871 := by norm_num
theorem hc1982871 : (K28Cubic.c1 : ZMod 982871) ≠ 0 := by decide
theorem hpExp982871 : ¬ 982871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 982871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp982903 : Nat.Prime 982903 := by norm_num
theorem hc1982903 : (K28Cubic.c1 : ZMod 982903) ≠ 0 := by decide
theorem hpExp982903 : ¬ 982903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 982903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp982909 : Nat.Prime 982909 := by norm_num
theorem hc1982909 : (K28Cubic.c1 : ZMod 982909) ≠ 0 := by decide
theorem hpExp982909 : ¬ 982909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 982909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp982939 : Nat.Prime 982939 := by norm_num
theorem hc1982939 : (K28Cubic.c1 : ZMod 982939) ≠ 0 := by decide
theorem hpExp982939 : ¬ 982939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 982939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp982981 : Nat.Prime 982981 := by norm_num
theorem hc1982981 : (K28Cubic.c1 : ZMod 982981) ≠ 0 := by decide
theorem hpExp982981 : ¬ 982981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 982981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp983063 : Nat.Prime 983063 := by norm_num
theorem hc1983063 : (K28Cubic.c1 : ZMod 983063) ≠ 0 := by decide
theorem hpExp983063 : ¬ 983063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 983063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp983123 : Nat.Prime 983123 := by norm_num
theorem hc1983123 : (K28Cubic.c1 : ZMod 983123) ≠ 0 := by decide
theorem hpExp983123 : ¬ 983123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 983123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp983141 : Nat.Prime 983141 := by norm_num
theorem hc1983141 : (K28Cubic.c1 : ZMod 983141) ≠ 0 := by decide
theorem hpExp983141 : ¬ 983141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 983141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp983149 : Nat.Prime 983149 := by norm_num
theorem hc1983149 : (K28Cubic.c1 : ZMod 983149) ≠ 0 := by decide
theorem hpExp983149 : ¬ 983149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 983149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp983153 : Nat.Prime 983153 := by norm_num
theorem hc1983153 : (K28Cubic.c1 : ZMod 983153) ≠ 0 := by decide
theorem hpExp983153 : ¬ 983153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 983153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp983179 : Nat.Prime 983179 := by norm_num
theorem hc1983179 : (K28Cubic.c1 : ZMod 983179) ≠ 0 := by decide
theorem hpExp983179 : ¬ 983179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 983179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp983189 : Nat.Prime 983189 := by norm_num
theorem hc1983189 : (K28Cubic.c1 : ZMod 983189) ≠ 0 := by decide
theorem hpExp983189 : ¬ 983189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 983189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp983233 : Nat.Prime 983233 := by norm_num
theorem hc1983233 : (K28Cubic.c1 : ZMod 983233) ≠ 0 := by decide
theorem hpExp983233 : ¬ 983233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 983233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp983243 : Nat.Prime 983243 := by norm_num
theorem hc1983243 : (K28Cubic.c1 : ZMod 983243) ≠ 0 := by decide
theorem hpExp983243 : ¬ 983243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 983243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp983261 : Nat.Prime 983261 := by norm_num
theorem hc1983261 : (K28Cubic.c1 : ZMod 983261) ≠ 0 := by decide
theorem hpExp983261 : ¬ 983261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 983261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp983299 : Nat.Prime 983299 := by norm_num
theorem hc1983299 : (K28Cubic.c1 : ZMod 983299) ≠ 0 := by decide
theorem hpExp983299 : ¬ 983299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 983299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp983317 : Nat.Prime 983317 := by norm_num
theorem hc1983317 : (K28Cubic.c1 : ZMod 983317) ≠ 0 := by decide
theorem hpExp983317 : ¬ 983317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 983317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp983327 : Nat.Prime 983327 := by norm_num
theorem hc1983327 : (K28Cubic.c1 : ZMod 983327) ≠ 0 := by decide
theorem hpExp983327 : ¬ 983327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 983327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp983329 : Nat.Prime 983329 := by norm_num
theorem hc1983329 : (K28Cubic.c1 : ZMod 983329) ≠ 0 := by decide
theorem hpExp983329 : ¬ 983329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 983329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp983347 : Nat.Prime 983347 := by norm_num
theorem hc1983347 : (K28Cubic.c1 : ZMod 983347) ≠ 0 := by decide
theorem hpExp983347 : ¬ 983347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 983347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp983363 : Nat.Prime 983363 := by norm_num
theorem hc1983363 : (K28Cubic.c1 : ZMod 983363) ≠ 0 := by decide
theorem hpExp983363 : ¬ 983363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 983363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp983371 : Nat.Prime 983371 := by norm_num
theorem hc1983371 : (K28Cubic.c1 : ZMod 983371) ≠ 0 := by decide
theorem hpExp983371 : ¬ 983371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 983371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp983377 : Nat.Prime 983377 := by norm_num
theorem hc1983377 : (K28Cubic.c1 : ZMod 983377) ≠ 0 := by decide
theorem hpExp983377 : ¬ 983377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 983377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp983431 : Nat.Prime 983431 := by norm_num
theorem hc1983431 : (K28Cubic.c1 : ZMod 983431) ≠ 0 := by decide
theorem hpExp983431 : ¬ 983431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 983431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp983441 : Nat.Prime 983441 := by norm_num
theorem hc1983441 : (K28Cubic.c1 : ZMod 983441) ≠ 0 := by decide
theorem hpExp983441 : ¬ 983441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 983441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp983443 : Nat.Prime 983443 := by norm_num
theorem hc1983443 : (K28Cubic.c1 : ZMod 983443) ≠ 0 := by decide
theorem hpExp983443 : ¬ 983443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 983443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp983449 : Nat.Prime 983449 := by norm_num
theorem hc1983449 : (K28Cubic.c1 : ZMod 983449) ≠ 0 := by decide
theorem hpExp983449 : ¬ 983449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 983449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp983461 : Nat.Prime 983461 := by norm_num
theorem hc1983461 : (K28Cubic.c1 : ZMod 983461) ≠ 0 := by decide
theorem hpExp983461 : ¬ 983461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 983461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp983491 : Nat.Prime 983491 := by norm_num
theorem hc1983491 : (K28Cubic.c1 : ZMod 983491) ≠ 0 := by decide
theorem hpExp983491 : ¬ 983491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 983491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp983513 : Nat.Prime 983513 := by norm_num
theorem hc1983513 : (K28Cubic.c1 : ZMod 983513) ≠ 0 := by decide
theorem hpExp983513 : ¬ 983513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 983513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp983519 : Nat.Prime 983519 := by norm_num
theorem hc1983519 : (K28Cubic.c1 : ZMod 983519) ≠ 0 := by decide
theorem hpExp983519 : ¬ 983519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 983519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp983527 : Nat.Prime 983527 := by norm_num
theorem hc1983527 : (K28Cubic.c1 : ZMod 983527) ≠ 0 := by decide
theorem hpExp983527 : ¬ 983527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 983527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp983579 : Nat.Prime 983579 := by norm_num
theorem hc1983579 : (K28Cubic.c1 : ZMod 983579) ≠ 0 := by decide
theorem hpExp983579 : ¬ 983579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 983579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp983581 : Nat.Prime 983581 := by norm_num
theorem hc1983581 : (K28Cubic.c1 : ZMod 983581) ≠ 0 := by decide
theorem hpExp983581 : ¬ 983581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 983581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp983659 : Nat.Prime 983659 := by norm_num
theorem hc1983659 : (K28Cubic.c1 : ZMod 983659) ≠ 0 := by decide
theorem hpExp983659 : ¬ 983659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 983659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp983699 : Nat.Prime 983699 := by norm_num
theorem hc1983699 : (K28Cubic.c1 : ZMod 983699) ≠ 0 := by decide
theorem hpExp983699 : ¬ 983699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 983699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp983701 : Nat.Prime 983701 := by norm_num
theorem hc1983701 : (K28Cubic.c1 : ZMod 983701) ≠ 0 := by decide
theorem hpExp983701 : ¬ 983701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 983701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp983737 : Nat.Prime 983737 := by norm_num
theorem hc1983737 : (K28Cubic.c1 : ZMod 983737) ≠ 0 := by decide
theorem hpExp983737 : ¬ 983737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 983737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp983771 : Nat.Prime 983771 := by norm_num
theorem hc1983771 : (K28Cubic.c1 : ZMod 983771) ≠ 0 := by decide
theorem hpExp983771 : ¬ 983771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 983771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp983791 : Nat.Prime 983791 := by norm_num
theorem hc1983791 : (K28Cubic.c1 : ZMod 983791) ≠ 0 := by decide
theorem hpExp983791 : ¬ 983791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 983791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp983803 : Nat.Prime 983803 := by norm_num
theorem hc1983803 : (K28Cubic.c1 : ZMod 983803) ≠ 0 := by decide
theorem hpExp983803 : ¬ 983803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 983803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp983809 : Nat.Prime 983809 := by norm_num
theorem hc1983809 : (K28Cubic.c1 : ZMod 983809) ≠ 0 := by decide
theorem hpExp983809 : ¬ 983809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 983809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block77056

/-- Raw-root certificates 77056 through 77311; original columns are stored explicitly. -/
def cert77056 : Fin 256 → RootCert := ![
  { original := ⟨77073, by norm_num⟩, p := 980731, hp := Block77056.hp980731, r := 527519, t := 465672, hrt := by decide, hc1 := Block77056.hc1980731, hpExp := Block77056.hpExp980731, ht := by decide },
  { original := ⟨77074, by norm_num⟩, p := 980731, hp := Block77056.hp980731, r := 602844, t := 296842, hrt := by decide, hc1 := Block77056.hc1980731, hpExp := Block77056.hpExp980731, ht := by decide },
  { original := ⟨77075, by norm_num⟩, p := 980731, hp := Block77056.hp980731, r := 683669, t := 218217, hrt := by decide, hc1 := Block77056.hc1980731, hpExp := Block77056.hpExp980731, ht := by decide },
  { original := ⟨77076, by norm_num⟩, p := 980803, hp := Block77056.hp980803, r := 660045, t := 374135, hrt := by decide, hc1 := Block77056.hc1980803, hpExp := Block77056.hpExp980803, ht := by decide },
  { original := ⟨77077, by norm_num⟩, p := 980803, hp := Block77056.hp980803, r := 831476, t := 700688, hrt := by decide, hc1 := Block77056.hc1980803, hpExp := Block77056.hpExp980803, ht := by decide },
  { original := ⟨77078, by norm_num⟩, p := 980803, hp := Block77056.hp980803, r := 951838, t := 886783, hrt := by decide, hc1 := Block77056.hc1980803, hpExp := Block77056.hpExp980803, ht := by decide },
  { original := ⟨77079, by norm_num⟩, p := 980827, hp := Block77056.hp980827, r := 662929, t := 544914, hrt := by decide, hc1 := Block77056.hc1980827, hpExp := Block77056.hpExp980827, ht := by decide },
  { original := ⟨77080, by norm_num⟩, p := 980831, hp := Block77056.hp980831, r := 846121, t := 601449, hrt := by decide, hc1 := Block77056.hc1980831, hpExp := Block77056.hpExp980831, ht := by decide },
  { original := ⟨77081, by norm_num⟩, p := 980851, hp := Block77056.hp980851, r := 403269, t := 975667, hrt := by decide, hc1 := Block77056.hc1980851, hpExp := Block77056.hpExp980851, ht := by decide },
  { original := ⟨77082, by norm_num⟩, p := 980887, hp := Block77056.hp980887, r := 720252, t := 336020, hrt := by decide, hc1 := Block77056.hc1980887, hpExp := Block77056.hpExp980887, ht := by decide },
  { original := ⟨77083, by norm_num⟩, p := 980887, hp := Block77056.hp980887, r := 923332, t := 911473, hrt := by decide, hc1 := Block77056.hc1980887, hpExp := Block77056.hpExp980887, ht := by decide },
  { original := ⟨77084, by norm_num⟩, p := 980887, hp := Block77056.hp980887, r := 932366, t := 714281, hrt := by decide, hc1 := Block77056.hc1980887, hpExp := Block77056.hpExp980887, ht := by decide },
  { original := ⟨77085, by norm_num⟩, p := 980893, hp := Block77056.hp980893, r := 244497, t := 964755, hrt := by decide, hc1 := Block77056.hc1980893, hpExp := Block77056.hpExp980893, ht := by decide },
  { original := ⟨77086, by norm_num⟩, p := 980897, hp := Block77056.hp980897, r := 282241, t := 877479, hrt := by decide, hc1 := Block77056.hc1980897, hpExp := Block77056.hpExp980897, ht := by decide },
  { original := ⟨77087, by norm_num⟩, p := 980911, hp := Block77056.hp980911, r := 238934, t := 78541, hrt := by decide, hc1 := Block77056.hc1980911, hpExp := Block77056.hpExp980911, ht := by decide },
  { original := ⟨77088, by norm_num⟩, p := 980921, hp := Block77056.hp980921, r := 648229, t := 513826, hrt := by decide, hc1 := Block77056.hc1980921, hpExp := Block77056.hpExp980921, ht := by decide },
  { original := ⟨77089, by norm_num⟩, p := 980957, hp := Block77056.hp980957, r := 15390, t := 746433, hrt := by decide, hc1 := Block77056.hc1980957, hpExp := Block77056.hpExp980957, ht := by decide },
  { original := ⟨77090, by norm_num⟩, p := 980999, hp := Block77056.hp980999, r := 367854, t := 611189, hrt := by decide, hc1 := Block77056.hc1980999, hpExp := Block77056.hpExp980999, ht := by decide },
  { original := ⟨77091, by norm_num⟩, p := 980999, hp := Block77056.hp980999, r := 758495, t := 441375, hrt := by decide, hc1 := Block77056.hc1980999, hpExp := Block77056.hpExp980999, ht := by decide },
  { original := ⟨77092, by norm_num⟩, p := 980999, hp := Block77056.hp980999, r := 887288, t := 909434, hrt := by decide, hc1 := Block77056.hc1980999, hpExp := Block77056.hpExp980999, ht := by decide },
  { original := ⟨77093, by norm_num⟩, p := 981011, hp := Block77056.hp981011, r := 313604, t := 841388, hrt := by decide, hc1 := Block77056.hc1981011, hpExp := Block77056.hpExp981011, ht := by decide },
  { original := ⟨77094, by norm_num⟩, p := 981011, hp := Block77056.hp981011, r := 378393, t := 805603, hrt := by decide, hc1 := Block77056.hc1981011, hpExp := Block77056.hpExp981011, ht := by decide },
  { original := ⟨77095, by norm_num⟩, p := 981011, hp := Block77056.hp981011, r := 912991, t := 315031, hrt := by decide, hc1 := Block77056.hc1981011, hpExp := Block77056.hpExp981011, ht := by decide },
  { original := ⟨77096, by norm_num⟩, p := 981017, hp := Block77056.hp981017, r := 41531, t := 718229, hrt := by decide, hc1 := Block77056.hc1981017, hpExp := Block77056.hpExp981017, ht := by decide },
  { original := ⟨77097, by norm_num⟩, p := 981017, hp := Block77056.hp981017, r := 166221, t := 294258, hrt := by decide, hc1 := Block77056.hc1981017, hpExp := Block77056.hpExp981017, ht := by decide },
  { original := ⟨77098, by norm_num⟩, p := 981017, hp := Block77056.hp981017, r := 216115, t := 949547, hrt := by decide, hc1 := Block77056.hc1981017, hpExp := Block77056.hpExp981017, ht := by decide },
  { original := ⟨77099, by norm_num⟩, p := 981023, hp := Block77056.hp981023, r := 103584, t := 210831, hrt := by decide, hc1 := Block77056.hc1981023, hpExp := Block77056.hpExp981023, ht := by decide },
  { original := ⟨77100, by norm_num⟩, p := 981023, hp := Block77056.hp981023, r := 269124, t := 379797, hrt := by decide, hc1 := Block77056.hc1981023, hpExp := Block77056.hpExp981023, ht := by decide },
  { original := ⟨77101, by norm_num⟩, p := 981023, hp := Block77056.hp981023, r := 689425, t := 390395, hrt := by decide, hc1 := Block77056.hc1981023, hpExp := Block77056.hpExp981023, ht := by decide },
  { original := ⟨77102, by norm_num⟩, p := 981037, hp := Block77056.hp981037, r := 304061, t := 428609, hrt := by decide, hc1 := Block77056.hc1981037, hpExp := Block77056.hpExp981037, ht := by decide },
  { original := ⟨77103, by norm_num⟩, p := 981037, hp := Block77056.hp981037, r := 578431, t := 550522, hrt := by decide, hc1 := Block77056.hc1981037, hpExp := Block77056.hpExp981037, ht := by decide },
  { original := ⟨77104, by norm_num⟩, p := 981037, hp := Block77056.hp981037, r := 944737, t := 1906, hrt := by decide, hc1 := Block77056.hc1981037, hpExp := Block77056.hpExp981037, ht := by decide },
  { original := ⟨77105, by norm_num⟩, p := 981049, hp := Block77056.hp981049, r := 571837, t := 553877, hrt := by decide, hc1 := Block77056.hc1981049, hpExp := Block77056.hpExp981049, ht := by decide },
  { original := ⟨77106, by norm_num⟩, p := 981067, hp := Block77056.hp981067, r := 695244, t := 631018, hrt := by decide, hc1 := Block77056.hc1981067, hpExp := Block77056.hpExp981067, ht := by decide },
  { original := ⟨77107, by norm_num⟩, p := 981133, hp := Block77056.hp981133, r := 833761, t := 773333, hrt := by decide, hc1 := Block77056.hc1981133, hpExp := Block77056.hpExp981133, ht := by decide },
  { original := ⟨77108, by norm_num⟩, p := 981139, hp := Block77056.hp981139, r := 927707, t := 929932, hrt := by decide, hc1 := Block77056.hc1981139, hpExp := Block77056.hpExp981139, ht := by decide },
  { original := ⟨77109, by norm_num⟩, p := 981173, hp := Block77056.hp981173, r := 391646, t := 53678, hrt := by decide, hc1 := Block77056.hc1981173, hpExp := Block77056.hpExp981173, ht := by decide },
  { original := ⟨77110, by norm_num⟩, p := 981187, hp := Block77056.hp981187, r := 646823, t := 15612, hrt := by decide, hc1 := Block77056.hc1981187, hpExp := Block77056.hpExp981187, ht := by decide },
  { original := ⟨77111, by norm_num⟩, p := 981187, hp := Block77056.hp981187, r := 888092, t := 318587, hrt := by decide, hc1 := Block77056.hc1981187, hpExp := Block77056.hpExp981187, ht := by decide },
  { original := ⟨77112, by norm_num⟩, p := 981187, hp := Block77056.hp981187, r := 894942, t := 646988, hrt := by decide, hc1 := Block77056.hc1981187, hpExp := Block77056.hpExp981187, ht := by decide },
  { original := ⟨77113, by norm_num⟩, p := 981199, hp := Block77056.hp981199, r := 189119, t := 241692, hrt := by decide, hc1 := Block77056.hc1981199, hpExp := Block77056.hpExp981199, ht := by decide },
  { original := ⟨77114, by norm_num⟩, p := 981199, hp := Block77056.hp981199, r := 437120, t := 486566, hrt := by decide, hc1 := Block77056.hc1981199, hpExp := Block77056.hpExp981199, ht := by decide },
  { original := ⟨77115, by norm_num⟩, p := 981199, hp := Block77056.hp981199, r := 879430, t := 252941, hrt := by decide, hc1 := Block77056.hc1981199, hpExp := Block77056.hpExp981199, ht := by decide },
  { original := ⟨77116, by norm_num⟩, p := 981209, hp := Block77056.hp981209, r := 15569, t := 785359, hrt := by decide, hc1 := Block77056.hc1981209, hpExp := Block77056.hpExp981209, ht := by decide },
  { original := ⟨77117, by norm_num⟩, p := 981209, hp := Block77056.hp981209, r := 365564, t := 31396, hrt := by decide, hc1 := Block77056.hc1981209, hpExp := Block77056.hpExp981209, ht := by decide },
  { original := ⟨77118, by norm_num⟩, p := 981209, hp := Block77056.hp981209, r := 965213, t := 164454, hrt := by decide, hc1 := Block77056.hc1981209, hpExp := Block77056.hpExp981209, ht := by decide },
  { original := ⟨77119, by norm_num⟩, p := 981221, hp := Block77056.hp981221, r := 697784, t := 314125, hrt := by decide, hc1 := Block77056.hc1981221, hpExp := Block77056.hpExp981221, ht := by decide },
  { original := ⟨77120, by norm_num⟩, p := 981241, hp := Block77056.hp981241, r := 340298, t := 709564, hrt := by decide, hc1 := Block77056.hc1981241, hpExp := Block77056.hpExp981241, ht := by decide },
  { original := ⟨77121, by norm_num⟩, p := 981283, hp := Block77056.hp981283, r := 325568, t := 715421, hrt := by decide, hc1 := Block77056.hc1981283, hpExp := Block77056.hpExp981283, ht := by decide },
  { original := ⟨77122, by norm_num⟩, p := 981283, hp := Block77056.hp981283, r := 396983, t := 646349, hrt := by decide, hc1 := Block77056.hc1981283, hpExp := Block77056.hpExp981283, ht := by decide },
  { original := ⟨77123, by norm_num⟩, p := 981283, hp := Block77056.hp981283, r := 860777, t := 600796, hrt := by decide, hc1 := Block77056.hc1981283, hpExp := Block77056.hpExp981283, ht := by decide },
  { original := ⟨77124, by norm_num⟩, p := 981287, hp := Block77056.hp981287, r := 643163, t := 620380, hrt := by decide, hc1 := Block77056.hc1981287, hpExp := Block77056.hpExp981287, ht := by decide },
  { original := ⟨77125, by norm_num⟩, p := 981287, hp := Block77056.hp981287, r := 654040, t := 732500, hrt := by decide, hc1 := Block77056.hc1981287, hpExp := Block77056.hpExp981287, ht := by decide },
  { original := ⟨77126, by norm_num⟩, p := 981287, hp := Block77056.hp981287, r := 891264, t := 609694, hrt := by decide, hc1 := Block77056.hc1981287, hpExp := Block77056.hpExp981287, ht := by decide },
  { original := ⟨77127, by norm_num⟩, p := 981289, hp := Block77056.hp981289, r := 98799, t := 977985, hrt := by decide, hc1 := Block77056.hc1981289, hpExp := Block77056.hpExp981289, ht := by decide },
  { original := ⟨77128, by norm_num⟩, p := 981289, hp := Block77056.hp981289, r := 540047, t := 143257, hrt := by decide, hc1 := Block77056.hc1981289, hpExp := Block77056.hpExp981289, ht := by decide },
  { original := ⟨77129, by norm_num⟩, p := 981289, hp := Block77056.hp981289, r := 926630, t := 841336, hrt := by decide, hc1 := Block77056.hc1981289, hpExp := Block77056.hpExp981289, ht := by decide },
  { original := ⟨77130, by norm_num⟩, p := 981301, hp := Block77056.hp981301, r := 718486, t := 296458, hrt := by decide, hc1 := Block77056.hc1981301, hpExp := Block77056.hpExp981301, ht := by decide },
  { original := ⟨77131, by norm_num⟩, p := 981311, hp := Block77056.hp981311, r := 277382, t := 41623, hrt := by decide, hc1 := Block77056.hc1981311, hpExp := Block77056.hpExp981311, ht := by decide },
  { original := ⟨77132, by norm_num⟩, p := 981311, hp := Block77056.hp981311, r := 507029, t := 104671, hrt := by decide, hc1 := Block77056.hc1981311, hpExp := Block77056.hpExp981311, ht := by decide },
  { original := ⟨77133, by norm_num⟩, p := 981311, hp := Block77056.hp981311, r := 938384, t := 835017, hrt := by decide, hc1 := Block77056.hc1981311, hpExp := Block77056.hpExp981311, ht := by decide },
  { original := ⟨77134, by norm_num⟩, p := 981319, hp := Block77056.hp981319, r := 448727, t := 317393, hrt := by decide, hc1 := Block77056.hc1981319, hpExp := Block77056.hpExp981319, ht := by decide },
  { original := ⟨77135, by norm_num⟩, p := 981373, hp := Block77056.hp981373, r := 251943, t := 133759, hrt := by decide, hc1 := Block77056.hc1981373, hpExp := Block77056.hpExp981373, ht := by decide },
  { original := ⟨77136, by norm_num⟩, p := 981373, hp := Block77056.hp981373, r := 822343, t := 453428, hrt := by decide, hc1 := Block77056.hc1981373, hpExp := Block77056.hpExp981373, ht := by decide },
  { original := ⟨77137, by norm_num⟩, p := 981373, hp := Block77056.hp981373, r := 889084, t := 394186, hrt := by decide, hc1 := Block77056.hc1981373, hpExp := Block77056.hpExp981373, ht := by decide },
  { original := ⟨77138, by norm_num⟩, p := 981377, hp := Block77056.hp981377, r := 357562, t := 433477, hrt := by decide, hc1 := Block77056.hc1981377, hpExp := Block77056.hpExp981377, ht := by decide },
  { original := ⟨77139, by norm_num⟩, p := 981377, hp := Block77056.hp981377, r := 422117, t := 510369, hrt := by decide, hc1 := Block77056.hc1981377, hpExp := Block77056.hpExp981377, ht := by decide },
  { original := ⟨77140, by norm_num⟩, p := 981377, hp := Block77056.hp981377, r := 791106, t := 37531, hrt := by decide, hc1 := Block77056.hc1981377, hpExp := Block77056.hpExp981377, ht := by decide },
  { original := ⟨77141, by norm_num⟩, p := 981391, hp := Block77056.hp981391, r := 48031, t := 757000, hrt := by decide, hc1 := Block77056.hc1981391, hpExp := Block77056.hpExp981391, ht := by decide },
  { original := ⟨77142, by norm_num⟩, p := 981391, hp := Block77056.hp981391, r := 355468, t := 717379, hrt := by decide, hc1 := Block77056.hc1981391, hpExp := Block77056.hpExp981391, ht := by decide },
  { original := ⟨77143, by norm_num⟩, p := 981391, hp := Block77056.hp981391, r := 607015, t := 488403, hrt := by decide, hc1 := Block77056.hc1981391, hpExp := Block77056.hpExp981391, ht := by decide },
  { original := ⟨77144, by norm_num⟩, p := 981397, hp := Block77056.hp981397, r := 412296, t := 534807, hrt := by decide, hc1 := Block77056.hc1981397, hpExp := Block77056.hpExp981397, ht := by decide },
  { original := ⟨77145, by norm_num⟩, p := 981397, hp := Block77056.hp981397, r := 771823, t := 29429, hrt := by decide, hc1 := Block77056.hc1981397, hpExp := Block77056.hpExp981397, ht := by decide },
  { original := ⟨77146, by norm_num⟩, p := 981397, hp := Block77056.hp981397, r := 980274, t := 417161, hrt := by decide, hc1 := Block77056.hc1981397, hpExp := Block77056.hpExp981397, ht := by decide },
  { original := ⟨77147, by norm_num⟩, p := 981419, hp := Block77056.hp981419, r := 108602, t := 140581, hrt := by decide, hc1 := Block77056.hc1981419, hpExp := Block77056.hpExp981419, ht := by decide },
  { original := ⟨77148, by norm_num⟩, p := 981437, hp := Block77056.hp981437, r := 278317, t := 554409, hrt := by decide, hc1 := Block77056.hc1981437, hpExp := Block77056.hpExp981437, ht := by decide },
  { original := ⟨77149, by norm_num⟩, p := 981437, hp := Block77056.hp981437, r := 595330, t := 290397, hrt := by decide, hc1 := Block77056.hc1981437, hpExp := Block77056.hpExp981437, ht := by decide },
  { original := ⟨77150, by norm_num⟩, p := 981437, hp := Block77056.hp981437, r := 977024, t := 136631, hrt := by decide, hc1 := Block77056.hc1981437, hpExp := Block77056.hpExp981437, ht := by decide },
  { original := ⟨77151, by norm_num⟩, p := 981439, hp := Block77056.hp981439, r := 910125, t := 425089, hrt := by decide, hc1 := Block77056.hc1981439, hpExp := Block77056.hpExp981439, ht := by decide },
  { original := ⟨77152, by norm_num⟩, p := 981451, hp := Block77056.hp981451, r := 130949, t := 458999, hrt := by decide, hc1 := Block77056.hc1981451, hpExp := Block77056.hpExp981451, ht := by decide },
  { original := ⟨77153, by norm_num⟩, p := 981481, hp := Block77056.hp981481, r := 758041, t := 667453, hrt := by decide, hc1 := Block77056.hc1981481, hpExp := Block77056.hpExp981481, ht := by decide },
  { original := ⟨77154, by norm_num⟩, p := 981493, hp := Block77056.hp981493, r := 566931, t := 198892, hrt := by decide, hc1 := Block77056.hc1981493, hpExp := Block77056.hpExp981493, ht := by decide },
  { original := ⟨77155, by norm_num⟩, p := 981517, hp := Block77056.hp981517, r := 427690, t := 862196, hrt := by decide, hc1 := Block77056.hc1981517, hpExp := Block77056.hpExp981517, ht := by decide },
  { original := ⟨77156, by norm_num⟩, p := 981523, hp := Block77056.hp981523, r := 933994, t := 654588, hrt := by decide, hc1 := Block77056.hc1981523, hpExp := Block77056.hpExp981523, ht := by decide },
  { original := ⟨77157, by norm_num⟩, p := 981569, hp := Block77056.hp981569, r := 868807, t := 929176, hrt := by decide, hc1 := Block77056.hc1981569, hpExp := Block77056.hpExp981569, ht := by decide },
  { original := ⟨77158, by norm_num⟩, p := 981577, hp := Block77056.hp981577, r := 548, t := 276239, hrt := by decide, hc1 := Block77056.hc1981577, hpExp := Block77056.hpExp981577, ht := by decide },
  { original := ⟨77159, by norm_num⟩, p := 981577, hp := Block77056.hp981577, r := 875481, t := 160097, hrt := by decide, hc1 := Block77056.hc1981577, hpExp := Block77056.hpExp981577, ht := by decide },
  { original := ⟨77160, by norm_num⟩, p := 981577, hp := Block77056.hp981577, r := 916912, t := 545241, hrt := by decide, hc1 := Block77056.hc1981577, hpExp := Block77056.hpExp981577, ht := by decide },
  { original := ⟨77161, by norm_num⟩, p := 981587, hp := Block77056.hp981587, r := 59120, t := 622591, hrt := by decide, hc1 := Block77056.hc1981587, hpExp := Block77056.hpExp981587, ht := by decide },
  { original := ⟨77162, by norm_num⟩, p := 981587, hp := Block77056.hp981587, r := 734994, t := 923297, hrt := by decide, hc1 := Block77056.hc1981587, hpExp := Block77056.hpExp981587, ht := by decide },
  { original := ⟨77163, by norm_num⟩, p := 981587, hp := Block77056.hp981587, r := 795569, t := 417286, hrt := by decide, hc1 := Block77056.hc1981587, hpExp := Block77056.hpExp981587, ht := by decide },
  { original := ⟨77164, by norm_num⟩, p := 981599, hp := Block77056.hp981599, r := 933794, t := 773883, hrt := by decide, hc1 := Block77056.hc1981599, hpExp := Block77056.hpExp981599, ht := by decide },
  { original := ⟨77165, by norm_num⟩, p := 981623, hp := Block77056.hp981623, r := 509265, t := 117483, hrt := by decide, hc1 := Block77056.hc1981623, hpExp := Block77056.hpExp981623, ht := by decide },
  { original := ⟨77166, by norm_num⟩, p := 981691, hp := Block77056.hp981691, r := 863065, t := 307017, hrt := by decide, hc1 := Block77056.hc1981691, hpExp := Block77056.hpExp981691, ht := by decide },
  { original := ⟨77167, by norm_num⟩, p := 981697, hp := Block77056.hp981697, r := 804477, t := 929576, hrt := by decide, hc1 := Block77056.hc1981697, hpExp := Block77056.hpExp981697, ht := by decide },
  { original := ⟨77168, by norm_num⟩, p := 981703, hp := Block77056.hp981703, r := 95183, t := 278841, hrt := by decide, hc1 := Block77056.hc1981703, hpExp := Block77056.hpExp981703, ht := by decide },
  { original := ⟨77169, by norm_num⟩, p := 981703, hp := Block77056.hp981703, r := 221806, t := 942685, hrt := by decide, hc1 := Block77056.hc1981703, hpExp := Block77056.hpExp981703, ht := by decide },
  { original := ⟨77170, by norm_num⟩, p := 981703, hp := Block77056.hp981703, r := 561130, t := 741880, hrt := by decide, hc1 := Block77056.hc1981703, hpExp := Block77056.hpExp981703, ht := by decide },
  { original := ⟨77171, by norm_num⟩, p := 981713, hp := Block77056.hp981713, r := 457702, t := 45877, hrt := by decide, hc1 := Block77056.hc1981713, hpExp := Block77056.hpExp981713, ht := by decide },
  { original := ⟨77172, by norm_num⟩, p := 981713, hp := Block77056.hp981713, r := 818618, t := 720148, hrt := by decide, hc1 := Block77056.hc1981713, hpExp := Block77056.hpExp981713, ht := by decide },
  { original := ⟨77173, by norm_num⟩, p := 981713, hp := Block77056.hp981713, r := 828974, t := 215688, hrt := by decide, hc1 := Block77056.hc1981713, hpExp := Block77056.hpExp981713, ht := by decide },
  { original := ⟨77174, by norm_num⟩, p := 981769, hp := Block77056.hp981769, r := 951487, t := 298750, hrt := by decide, hc1 := Block77056.hc1981769, hpExp := Block77056.hpExp981769, ht := by decide },
  { original := ⟨77175, by norm_num⟩, p := 981797, hp := Block77056.hp981797, r := 21334, t := 289292, hrt := by decide, hc1 := Block77056.hc1981797, hpExp := Block77056.hpExp981797, ht := by decide },
  { original := ⟨77176, by norm_num⟩, p := 981797, hp := Block77056.hp981797, r := 354338, t := 809377, hrt := by decide, hc1 := Block77056.hc1981797, hpExp := Block77056.hpExp981797, ht := by decide },
  { original := ⟨77177, by norm_num⟩, p := 981797, hp := Block77056.hp981797, r := 958327, t := 864925, hrt := by decide, hc1 := Block77056.hc1981797, hpExp := Block77056.hpExp981797, ht := by decide },
  { original := ⟨77178, by norm_num⟩, p := 981811, hp := Block77056.hp981811, r := 162728, t := 623785, hrt := by decide, hc1 := Block77056.hc1981811, hpExp := Block77056.hpExp981811, ht := by decide },
  { original := ⟨77179, by norm_num⟩, p := 981811, hp := Block77056.hp981811, r := 446374, t := 958624, hrt := by decide, hc1 := Block77056.hc1981811, hpExp := Block77056.hpExp981811, ht := by decide },
  { original := ⟨77180, by norm_num⟩, p := 981811, hp := Block77056.hp981811, r := 564440, t := 381213, hrt := by decide, hc1 := Block77056.hc1981811, hpExp := Block77056.hpExp981811, ht := by decide },
  { original := ⟨77181, by norm_num⟩, p := 981887, hp := Block77056.hp981887, r := 772895, t := 644695, hrt := by decide, hc1 := Block77056.hc1981887, hpExp := Block77056.hpExp981887, ht := by decide },
  { original := ⟨77182, by norm_num⟩, p := 981889, hp := Block77056.hp981889, r := 818072, t := 911604, hrt := by decide, hc1 := Block77056.hc1981889, hpExp := Block77056.hpExp981889, ht := by decide },
  { original := ⟨77183, by norm_num⟩, p := 981913, hp := Block77056.hp981913, r := 8058, t := 185027, hrt := by decide, hc1 := Block77056.hc1981913, hpExp := Block77056.hpExp981913, ht := by decide },
  { original := ⟨77184, by norm_num⟩, p := 981913, hp := Block77056.hp981913, r := 116624, t := 742672, hrt := by decide, hc1 := Block77056.hc1981913, hpExp := Block77056.hpExp981913, ht := by decide },
  { original := ⟨77185, by norm_num⟩, p := 981913, hp := Block77056.hp981913, r := 302551, t := 54214, hrt := by decide, hc1 := Block77056.hc1981913, hpExp := Block77056.hpExp981913, ht := by decide },
  { original := ⟨77186, by norm_num⟩, p := 981919, hp := Block77056.hp981919, r := 461528, t := 827509, hrt := by decide, hc1 := Block77056.hc1981919, hpExp := Block77056.hpExp981919, ht := by decide },
  { original := ⟨77187, by norm_num⟩, p := 981941, hp := Block77056.hp981941, r := 564869, t := 243299, hrt := by decide, hc1 := Block77056.hc1981941, hpExp := Block77056.hpExp981941, ht := by decide },
  { original := ⟨77188, by norm_num⟩, p := 981947, hp := Block77056.hp981947, r := 41438, t := 272937, hrt := by decide, hc1 := Block77056.hc1981947, hpExp := Block77056.hpExp981947, ht := by decide },
  { original := ⟨77189, by norm_num⟩, p := 981961, hp := Block77056.hp981961, r := 596, t := 435916, hrt := by decide, hc1 := Block77056.hc1981961, hpExp := Block77056.hpExp981961, ht := by decide },
  { original := ⟨77190, by norm_num⟩, p := 981979, hp := Block77056.hp981979, r := 721186, t := 460558, hrt := by decide, hc1 := Block77056.hc1981979, hpExp := Block77056.hpExp981979, ht := by decide },
  { original := ⟨77191, by norm_num⟩, p := 981983, hp := Block77056.hp981983, r := 761074, t := 596501, hrt := by decide, hc1 := Block77056.hc1981983, hpExp := Block77056.hpExp981983, ht := by decide },
  { original := ⟨77192, by norm_num⟩, p := 982021, hp := Block77056.hp982021, r := 169720, t := 333188, hrt := by decide, hc1 := Block77056.hc1982021, hpExp := Block77056.hpExp982021, ht := by decide },
  { original := ⟨77193, by norm_num⟩, p := 982057, hp := Block77056.hp982057, r := 465618, t := 54916, hrt := by decide, hc1 := Block77056.hc1982057, hpExp := Block77056.hpExp982057, ht := by decide },
  { original := ⟨77194, by norm_num⟩, p := 982057, hp := Block77056.hp982057, r := 634641, t := 455408, hrt := by decide, hc1 := Block77056.hc1982057, hpExp := Block77056.hpExp982057, ht := by decide },
  { original := ⟨77195, by norm_num⟩, p := 982057, hp := Block77056.hp982057, r := 713459, t := 471733, hrt := by decide, hc1 := Block77056.hc1982057, hpExp := Block77056.hpExp982057, ht := by decide },
  { original := ⟨77196, by norm_num⟩, p := 982061, hp := Block77056.hp982061, r := 244451, t := 216193, hrt := by decide, hc1 := Block77056.hc1982061, hpExp := Block77056.hpExp982061, ht := by decide },
  { original := ⟨77197, by norm_num⟩, p := 982061, hp := Block77056.hp982061, r := 358411, t := 256441, hrt := by decide, hc1 := Block77056.hc1982061, hpExp := Block77056.hpExp982061, ht := by decide },
  { original := ⟨77198, by norm_num⟩, p := 982061, hp := Block77056.hp982061, r := 898850, t := 509427, hrt := by decide, hc1 := Block77056.hc1982061, hpExp := Block77056.hpExp982061, ht := by decide },
  { original := ⟨77199, by norm_num⟩, p := 982063, hp := Block77056.hp982063, r := 717982, t := 609758, hrt := by decide, hc1 := Block77056.hc1982063, hpExp := Block77056.hpExp982063, ht := by decide },
  { original := ⟨77200, by norm_num⟩, p := 982087, hp := Block77056.hp982087, r := 305785, t := 574544, hrt := by decide, hc1 := Block77056.hc1982087, hpExp := Block77056.hpExp982087, ht := by decide },
  { original := ⟨77201, by norm_num⟩, p := 982097, hp := Block77056.hp982097, r := 3142, t := 102696, hrt := by decide, hc1 := Block77056.hc1982097, hpExp := Block77056.hpExp982097, ht := by decide },
  { original := ⟨77202, by norm_num⟩, p := 982099, hp := Block77056.hp982099, r := 725405, t := 620247, hrt := by decide, hc1 := Block77056.hc1982099, hpExp := Block77056.hpExp982099, ht := by decide },
  { original := ⟨77203, by norm_num⟩, p := 982103, hp := Block77056.hp982103, r := 677375, t := 408405, hrt := by decide, hc1 := Block77056.hc1982103, hpExp := Block77056.hpExp982103, ht := by decide },
  { original := ⟨77204, by norm_num⟩, p := 982117, hp := Block77056.hp982117, r := 149663, t := 144146, hrt := by decide, hc1 := Block77056.hc1982117, hpExp := Block77056.hpExp982117, ht := by decide },
  { original := ⟨77205, by norm_num⟩, p := 982147, hp := Block77056.hp982147, r := 347378, t := 602531, hrt := by decide, hc1 := Block77056.hc1982147, hpExp := Block77056.hpExp982147, ht := by decide },
  { original := ⟨77206, by norm_num⟩, p := 982151, hp := Block77056.hp982151, r := 735239, t := 298733, hrt := by decide, hc1 := Block77056.hc1982151, hpExp := Block77056.hpExp982151, ht := by decide },
  { original := ⟨77207, by norm_num⟩, p := 982171, hp := Block77056.hp982171, r := 295351, t := 43470, hrt := by decide, hc1 := Block77056.hc1982171, hpExp := Block77056.hpExp982171, ht := by decide },
  { original := ⟨77208, by norm_num⟩, p := 982187, hp := Block77056.hp982187, r := 921697, t := 767122, hrt := by decide, hc1 := Block77056.hc1982187, hpExp := Block77056.hpExp982187, ht := by decide },
  { original := ⟨77209, by norm_num⟩, p := 982211, hp := Block77056.hp982211, r := 319761, t := 662948, hrt := by decide, hc1 := Block77056.hc1982211, hpExp := Block77056.hpExp982211, ht := by decide },
  { original := ⟨77210, by norm_num⟩, p := 982213, hp := Block77056.hp982213, r := 263456, t := 484015, hrt := by decide, hc1 := Block77056.hc1982213, hpExp := Block77056.hpExp982213, ht := by decide },
  { original := ⟨77211, by norm_num⟩, p := 982271, hp := Block77056.hp982271, r := 16813, t := 438838, hrt := by decide, hc1 := Block77056.hc1982271, hpExp := Block77056.hpExp982271, ht := by decide },
  { original := ⟨77212, by norm_num⟩, p := 982271, hp := Block77056.hp982271, r := 356126, t := 285635, hrt := by decide, hc1 := Block77056.hc1982271, hpExp := Block77056.hpExp982271, ht := by decide },
  { original := ⟨77213, by norm_num⟩, p := 982271, hp := Block77056.hp982271, r := 919279, t := 257798, hrt := by decide, hc1 := Block77056.hc1982271, hpExp := Block77056.hpExp982271, ht := by decide },
  { original := ⟨77214, by norm_num⟩, p := 982273, hp := Block77056.hp982273, r := 653098, t := 248196, hrt := by decide, hc1 := Block77056.hc1982273, hpExp := Block77056.hpExp982273, ht := by decide },
  { original := ⟨77215, by norm_num⟩, p := 982321, hp := Block77056.hp982321, r := 183952, t := 889671, hrt := by decide, hc1 := Block77056.hc1982321, hpExp := Block77056.hpExp982321, ht := by decide },
  { original := ⟨77216, by norm_num⟩, p := 982321, hp := Block77056.hp982321, r := 193207, t := 131881, hrt := by decide, hc1 := Block77056.hc1982321, hpExp := Block77056.hpExp982321, ht := by decide },
  { original := ⟨77217, by norm_num⟩, p := 982321, hp := Block77056.hp982321, r := 655936, t := 943090, hrt := by decide, hc1 := Block77056.hc1982321, hpExp := Block77056.hpExp982321, ht := by decide },
  { original := ⟨77218, by norm_num⟩, p := 982339, hp := Block77056.hp982339, r := 38977, t := 914054, hrt := by decide, hc1 := Block77056.hc1982339, hpExp := Block77056.hpExp982339, ht := by decide },
  { original := ⟨77219, by norm_num⟩, p := 982343, hp := Block77056.hp982343, r := 780303, t := 746850, hrt := by decide, hc1 := Block77056.hc1982343, hpExp := Block77056.hpExp982343, ht := by decide },
  { original := ⟨77220, by norm_num⟩, p := 982363, hp := Block77056.hp982363, r := 1070, t := 633604, hrt := by decide, hc1 := Block77056.hc1982363, hpExp := Block77056.hpExp982363, ht := by decide },
  { original := ⟨77221, by norm_num⟩, p := 982393, hp := Block77056.hp982393, r := 97280, t := 726126, hrt := by decide, hc1 := Block77056.hc1982393, hpExp := Block77056.hpExp982393, ht := by decide },
  { original := ⟨77222, by norm_num⟩, p := 982453, hp := Block77056.hp982453, r := 114772, t := 725476, hrt := by decide, hc1 := Block77056.hc1982453, hpExp := Block77056.hpExp982453, ht := by decide },
  { original := ⟨77223, by norm_num⟩, p := 982489, hp := Block77056.hp982489, r := 251424, t := 756382, hrt := by decide, hc1 := Block77056.hc1982489, hpExp := Block77056.hpExp982489, ht := by decide },
  { original := ⟨77224, by norm_num⟩, p := 982559, hp := Block77056.hp982559, r := 418701, t := 114727, hrt := by decide, hc1 := Block77056.hc1982559, hpExp := Block77056.hpExp982559, ht := by decide },
  { original := ⟨77225, by norm_num⟩, p := 982571, hp := Block77056.hp982571, r := 375917, t := 437806, hrt := by decide, hc1 := Block77056.hc1982571, hpExp := Block77056.hpExp982571, ht := by decide },
  { original := ⟨77226, by norm_num⟩, p := 982571, hp := Block77056.hp982571, r := 409503, t := 130300, hrt := by decide, hc1 := Block77056.hc1982571, hpExp := Block77056.hpExp982571, ht := by decide },
  { original := ⟨77227, by norm_num⟩, p := 982571, hp := Block77056.hp982571, r := 454265, t := 414465, hrt := by decide, hc1 := Block77056.hc1982571, hpExp := Block77056.hpExp982571, ht := by decide },
  { original := ⟨77228, by norm_num⟩, p := 982577, hp := Block77056.hp982577, r := 115202, t := 854680, hrt := by decide, hc1 := Block77056.hc1982577, hpExp := Block77056.hpExp982577, ht := by decide },
  { original := ⟨77229, by norm_num⟩, p := 982589, hp := Block77056.hp982589, r := 280307, t := 267499, hrt := by decide, hc1 := Block77056.hc1982589, hpExp := Block77056.hpExp982589, ht := by decide },
  { original := ⟨77230, by norm_num⟩, p := 982603, hp := Block77056.hp982603, r := 418374, t := 188479, hrt := by decide, hc1 := Block77056.hc1982603, hpExp := Block77056.hpExp982603, ht := by decide },
  { original := ⟨77231, by norm_num⟩, p := 982613, hp := Block77056.hp982613, r := 638087, t := 7346, hrt := by decide, hc1 := Block77056.hc1982613, hpExp := Block77056.hpExp982613, ht := by decide },
  { original := ⟨77232, by norm_num⟩, p := 982621, hp := Block77056.hp982621, r := 562437, t := 358925, hrt := by decide, hc1 := Block77056.hc1982621, hpExp := Block77056.hpExp982621, ht := by decide },
  { original := ⟨77233, by norm_num⟩, p := 982633, hp := Block77056.hp982633, r := 507553, t := 791969, hrt := by decide, hc1 := Block77056.hc1982633, hpExp := Block77056.hpExp982633, ht := by decide },
  { original := ⟨77234, by norm_num⟩, p := 982633, hp := Block77056.hp982633, r := 568551, t := 283506, hrt := by decide, hc1 := Block77056.hc1982633, hpExp := Block77056.hpExp982633, ht := by decide },
  { original := ⟨77235, by norm_num⟩, p := 982633, hp := Block77056.hp982633, r := 880634, t := 889791, hrt := by decide, hc1 := Block77056.hc1982633, hpExp := Block77056.hpExp982633, ht := by decide },
  { original := ⟨77236, by norm_num⟩, p := 982643, hp := Block77056.hp982643, r := 148299, t := 852081, hrt := by decide, hc1 := Block77056.hc1982643, hpExp := Block77056.hpExp982643, ht := by decide },
  { original := ⟨77237, by norm_num⟩, p := 982643, hp := Block77056.hp982643, r := 234272, t := 134614, hrt := by decide, hc1 := Block77056.hc1982643, hpExp := Block77056.hpExp982643, ht := by decide },
  { original := ⟨77238, by norm_num⟩, p := 982643, hp := Block77056.hp982643, r := 806813, t := 978591, hrt := by decide, hc1 := Block77056.hc1982643, hpExp := Block77056.hpExp982643, ht := by decide },
  { original := ⟨77239, by norm_num⟩, p := 982687, hp := Block77056.hp982687, r := 650042, t := 685282, hrt := by decide, hc1 := Block77056.hc1982687, hpExp := Block77056.hpExp982687, ht := by decide },
  { original := ⟨77240, by norm_num⟩, p := 982693, hp := Block77056.hp982693, r := 427966, t := 459507, hrt := by decide, hc1 := Block77056.hc1982693, hpExp := Block77056.hpExp982693, ht := by decide },
  { original := ⟨77241, by norm_num⟩, p := 982693, hp := Block77056.hp982693, r := 566325, t := 81116, hrt := by decide, hc1 := Block77056.hc1982693, hpExp := Block77056.hpExp982693, ht := by decide },
  { original := ⟨77242, by norm_num⟩, p := 982693, hp := Block77056.hp982693, r := 624351, t := 442070, hrt := by decide, hc1 := Block77056.hc1982693, hpExp := Block77056.hpExp982693, ht := by decide },
  { original := ⟨77243, by norm_num⟩, p := 982741, hp := Block77056.hp982741, r := 322449, t := 722211, hrt := by decide, hc1 := Block77056.hc1982741, hpExp := Block77056.hpExp982741, ht := by decide },
  { original := ⟨77244, by norm_num⟩, p := 982759, hp := Block77056.hp982759, r := 707960, t := 551963, hrt := by decide, hc1 := Block77056.hc1982759, hpExp := Block77056.hpExp982759, ht := by decide },
  { original := ⟨77245, by norm_num⟩, p := 982777, hp := Block77056.hp982777, r := 447547, t := 544761, hrt := by decide, hc1 := Block77056.hc1982777, hpExp := Block77056.hpExp982777, ht := by decide },
  { original := ⟨77246, by norm_num⟩, p := 982777, hp := Block77056.hp982777, r := 503956, t := 160621, hrt := by decide, hc1 := Block77056.hc1982777, hpExp := Block77056.hpExp982777, ht := by decide },
  { original := ⟨77247, by norm_num⟩, p := 982777, hp := Block77056.hp982777, r := 753796, t := 277395, hrt := by decide, hc1 := Block77056.hc1982777, hpExp := Block77056.hpExp982777, ht := by decide },
  { original := ⟨77248, by norm_num⟩, p := 982783, hp := Block77056.hp982783, r := 473476, t := 324040, hrt := by decide, hc1 := Block77056.hc1982783, hpExp := Block77056.hpExp982783, ht := by decide },
  { original := ⟨77249, by norm_num⟩, p := 982789, hp := Block77056.hp982789, r := 432992, t := 801550, hrt := by decide, hc1 := Block77056.hc1982789, hpExp := Block77056.hpExp982789, ht := by decide },
  { original := ⟨77250, by norm_num⟩, p := 982843, hp := Block77056.hp982843, r := 451059, t := 961768, hrt := by decide, hc1 := Block77056.hc1982843, hpExp := Block77056.hpExp982843, ht := by decide },
  { original := ⟨77251, by norm_num⟩, p := 982843, hp := Block77056.hp982843, r := 605635, t := 959090, hrt := by decide, hc1 := Block77056.hc1982843, hpExp := Block77056.hpExp982843, ht := by decide },
  { original := ⟨77252, by norm_num⟩, p := 982843, hp := Block77056.hp982843, r := 777382, t := 44828, hrt := by decide, hc1 := Block77056.hc1982843, hpExp := Block77056.hpExp982843, ht := by decide },
  { original := ⟨77253, by norm_num⟩, p := 982847, hp := Block77056.hp982847, r := 57047, t := 326553, hrt := by decide, hc1 := Block77056.hc1982847, hpExp := Block77056.hpExp982847, ht := by decide },
  { original := ⟨77254, by norm_num⟩, p := 982867, hp := Block77056.hp982867, r := 120600, t := 393813, hrt := by decide, hc1 := Block77056.hc1982867, hpExp := Block77056.hpExp982867, ht := by decide },
  { original := ⟨77255, by norm_num⟩, p := 982871, hp := Block77056.hp982871, r := 155691, t := 70050, hrt := by decide, hc1 := Block77056.hc1982871, hpExp := Block77056.hpExp982871, ht := by decide },
  { original := ⟨77256, by norm_num⟩, p := 982871, hp := Block77056.hp982871, r := 622867, t := 349181, hrt := by decide, hc1 := Block77056.hc1982871, hpExp := Block77056.hpExp982871, ht := by decide },
  { original := ⟨77257, by norm_num⟩, p := 982871, hp := Block77056.hp982871, r := 951172, t := 563640, hrt := by decide, hc1 := Block77056.hc1982871, hpExp := Block77056.hpExp982871, ht := by decide },
  { original := ⟨77258, by norm_num⟩, p := 982903, hp := Block77056.hp982903, r := 448655, t := 441724, hrt := by decide, hc1 := Block77056.hc1982903, hpExp := Block77056.hpExp982903, ht := by decide },
  { original := ⟨77259, by norm_num⟩, p := 982909, hp := Block77056.hp982909, r := 198634, t := 565607, hrt := by decide, hc1 := Block77056.hc1982909, hpExp := Block77056.hpExp982909, ht := by decide },
  { original := ⟨77260, by norm_num⟩, p := 982909, hp := Block77056.hp982909, r := 426897, t := 600582, hrt := by decide, hc1 := Block77056.hc1982909, hpExp := Block77056.hpExp982909, ht := by decide },
  { original := ⟨77261, by norm_num⟩, p := 982909, hp := Block77056.hp982909, r := 979015, t := 799629, hrt := by decide, hc1 := Block77056.hc1982909, hpExp := Block77056.hpExp982909, ht := by decide },
  { original := ⟨77262, by norm_num⟩, p := 982939, hp := Block77056.hp982939, r := 429805, t := 893818, hrt := by decide, hc1 := Block77056.hc1982939, hpExp := Block77056.hpExp982939, ht := by decide },
  { original := ⟨77263, by norm_num⟩, p := 982981, hp := Block77056.hp982981, r := 729189, t := 845056, hrt := by decide, hc1 := Block77056.hc1982981, hpExp := Block77056.hpExp982981, ht := by decide },
  { original := ⟨77264, by norm_num⟩, p := 983063, hp := Block77056.hp983063, r := 877255, t := 363127, hrt := by decide, hc1 := Block77056.hc1983063, hpExp := Block77056.hpExp983063, ht := by decide },
  { original := ⟨77265, by norm_num⟩, p := 983123, hp := Block77056.hp983123, r := 525170, t := 249968, hrt := by decide, hc1 := Block77056.hc1983123, hpExp := Block77056.hpExp983123, ht := by decide },
  { original := ⟨77266, by norm_num⟩, p := 983123, hp := Block77056.hp983123, r := 578756, t := 159056, hrt := by decide, hc1 := Block77056.hc1983123, hpExp := Block77056.hpExp983123, ht := by decide },
  { original := ⟨77267, by norm_num⟩, p := 983123, hp := Block77056.hp983123, r := 800440, t := 574099, hrt := by decide, hc1 := Block77056.hc1983123, hpExp := Block77056.hpExp983123, ht := by decide },
  { original := ⟨77268, by norm_num⟩, p := 983141, hp := Block77056.hp983141, r := 463408, t := 965458, hrt := by decide, hc1 := Block77056.hc1983141, hpExp := Block77056.hpExp983141, ht := by decide },
  { original := ⟨77269, by norm_num⟩, p := 983149, hp := Block77056.hp983149, r := 759009, t := 973160, hrt := by decide, hc1 := Block77056.hc1983149, hpExp := Block77056.hpExp983149, ht := by decide },
  { original := ⟨77270, by norm_num⟩, p := 983153, hp := Block77056.hp983153, r := 195102, t := 892895, hrt := by decide, hc1 := Block77056.hc1983153, hpExp := Block77056.hpExp983153, ht := by decide },
  { original := ⟨77271, by norm_num⟩, p := 983179, hp := Block77056.hp983179, r := 156722, t := 699247, hrt := by decide, hc1 := Block77056.hc1983179, hpExp := Block77056.hpExp983179, ht := by decide },
  { original := ⟨77272, by norm_num⟩, p := 983179, hp := Block77056.hp983179, r := 584717, t := 405587, hrt := by decide, hc1 := Block77056.hc1983179, hpExp := Block77056.hpExp983179, ht := by decide },
  { original := ⟨77273, by norm_num⟩, p := 983179, hp := Block77056.hp983179, r := 859481, t := 861524, hrt := by decide, hc1 := Block77056.hc1983179, hpExp := Block77056.hpExp983179, ht := by decide },
  { original := ⟨77274, by norm_num⟩, p := 983189, hp := Block77056.hp983189, r := 367268, t := 56584, hrt := by decide, hc1 := Block77056.hc1983189, hpExp := Block77056.hpExp983189, ht := by decide },
  { original := ⟨77275, by norm_num⟩, p := 983189, hp := Block77056.hp983189, r := 727032, t := 975616, hrt := by decide, hc1 := Block77056.hc1983189, hpExp := Block77056.hpExp983189, ht := by decide },
  { original := ⟨77276, by norm_num⟩, p := 983189, hp := Block77056.hp983189, r := 911738, t := 934178, hrt := by decide, hc1 := Block77056.hc1983189, hpExp := Block77056.hpExp983189, ht := by decide },
  { original := ⟨77277, by norm_num⟩, p := 983233, hp := Block77056.hp983233, r := 667726, t := 247489, hrt := by decide, hc1 := Block77056.hc1983233, hpExp := Block77056.hpExp983233, ht := by decide },
  { original := ⟨77278, by norm_num⟩, p := 983243, hp := Block77056.hp983243, r := 197296, t := 45895, hrt := by decide, hc1 := Block77056.hc1983243, hpExp := Block77056.hpExp983243, ht := by decide },
  { original := ⟨77279, by norm_num⟩, p := 983261, hp := Block77056.hp983261, r := 977373, t := 696312, hrt := by decide, hc1 := Block77056.hc1983261, hpExp := Block77056.hpExp983261, ht := by decide },
  { original := ⟨77280, by norm_num⟩, p := 983299, hp := Block77056.hp983299, r := 293274, t := 781483, hrt := by decide, hc1 := Block77056.hc1983299, hpExp := Block77056.hpExp983299, ht := by decide },
  { original := ⟨77281, by norm_num⟩, p := 983299, hp := Block77056.hp983299, r := 503873, t := 946863, hrt := by decide, hc1 := Block77056.hc1983299, hpExp := Block77056.hpExp983299, ht := by decide },
  { original := ⟨77282, by norm_num⟩, p := 983299, hp := Block77056.hp983299, r := 622927, t := 238252, hrt := by decide, hc1 := Block77056.hc1983299, hpExp := Block77056.hpExp983299, ht := by decide },
  { original := ⟨77283, by norm_num⟩, p := 983317, hp := Block77056.hp983317, r := 106185, t := 374158, hrt := by decide, hc1 := Block77056.hc1983317, hpExp := Block77056.hpExp983317, ht := by decide },
  { original := ⟨77284, by norm_num⟩, p := 983317, hp := Block77056.hp983317, r := 412166, t := 739991, hrt := by decide, hc1 := Block77056.hc1983317, hpExp := Block77056.hpExp983317, ht := by decide },
  { original := ⟨77285, by norm_num⟩, p := 983317, hp := Block77056.hp983317, r := 576420, t := 852485, hrt := by decide, hc1 := Block77056.hc1983317, hpExp := Block77056.hpExp983317, ht := by decide },
  { original := ⟨77286, by norm_num⟩, p := 983327, hp := Block77056.hp983327, r := 254274, t := 796154, hrt := by decide, hc1 := Block77056.hc1983327, hpExp := Block77056.hpExp983327, ht := by decide },
  { original := ⟨77287, by norm_num⟩, p := 983329, hp := Block77056.hp983329, r := 882974, t := 331800, hrt := by decide, hc1 := Block77056.hc1983329, hpExp := Block77056.hpExp983329, ht := by decide },
  { original := ⟨77288, by norm_num⟩, p := 983347, hp := Block77056.hp983347, r := 319776, t := 389381, hrt := by decide, hc1 := Block77056.hc1983347, hpExp := Block77056.hpExp983347, ht := by decide },
  { original := ⟨77289, by norm_num⟩, p := 983363, hp := Block77056.hp983363, r := 35650, t := 948228, hrt := by decide, hc1 := Block77056.hc1983363, hpExp := Block77056.hpExp983363, ht := by decide },
  { original := ⟨77290, by norm_num⟩, p := 983363, hp := Block77056.hp983363, r := 462789, t := 585426, hrt := by decide, hc1 := Block77056.hc1983363, hpExp := Block77056.hpExp983363, ht := by decide },
  { original := ⟨77291, by norm_num⟩, p := 983363, hp := Block77056.hp983363, r := 848774, t := 433072, hrt := by decide, hc1 := Block77056.hc1983363, hpExp := Block77056.hpExp983363, ht := by decide },
  { original := ⟨77292, by norm_num⟩, p := 983371, hp := Block77056.hp983371, r := 683284, t := 717347, hrt := by decide, hc1 := Block77056.hc1983371, hpExp := Block77056.hpExp983371, ht := by decide },
  { original := ⟨77293, by norm_num⟩, p := 983377, hp := Block77056.hp983377, r := 175448, t := 614021, hrt := by decide, hc1 := Block77056.hc1983377, hpExp := Block77056.hpExp983377, ht := by decide },
  { original := ⟨77294, by norm_num⟩, p := 983377, hp := Block77056.hp983377, r := 363568, t := 233761, hrt := by decide, hc1 := Block77056.hc1983377, hpExp := Block77056.hpExp983377, ht := by decide },
  { original := ⟨77295, by norm_num⟩, p := 983377, hp := Block77056.hp983377, r := 446113, t := 135595, hrt := by decide, hc1 := Block77056.hc1983377, hpExp := Block77056.hpExp983377, ht := by decide },
  { original := ⟨77296, by norm_num⟩, p := 983431, hp := Block77056.hp983431, r := 788080, t := 835784, hrt := by decide, hc1 := Block77056.hc1983431, hpExp := Block77056.hpExp983431, ht := by decide },
  { original := ⟨77297, by norm_num⟩, p := 983441, hp := Block77056.hp983441, r := 195558, t := 795850, hrt := by decide, hc1 := Block77056.hc1983441, hpExp := Block77056.hpExp983441, ht := by decide },
  { original := ⟨77298, by norm_num⟩, p := 983441, hp := Block77056.hp983441, r := 520397, t := 629623, hrt := by decide, hc1 := Block77056.hc1983441, hpExp := Block77056.hpExp983441, ht := by decide },
  { original := ⟨77299, by norm_num⟩, p := 983441, hp := Block77056.hp983441, r := 682176, t := 541409, hrt := by decide, hc1 := Block77056.hc1983441, hpExp := Block77056.hpExp983441, ht := by decide },
  { original := ⟨77300, by norm_num⟩, p := 983443, hp := Block77056.hp983443, r := 407849, t := 401151, hrt := by decide, hc1 := Block77056.hc1983443, hpExp := Block77056.hpExp983443, ht := by decide },
  { original := ⟨77301, by norm_num⟩, p := 983449, hp := Block77056.hp983449, r := 323298, t := 128389, hrt := by decide, hc1 := Block77056.hc1983449, hpExp := Block77056.hpExp983449, ht := by decide },
  { original := ⟨77302, by norm_num⟩, p := 983461, hp := Block77056.hp983461, r := 16878, t := 959836, hrt := by decide, hc1 := Block77056.hc1983461, hpExp := Block77056.hpExp983461, ht := by decide },
  { original := ⟨77303, by norm_num⟩, p := 983461, hp := Block77056.hp983461, r := 443239, t := 505820, hrt := by decide, hc1 := Block77056.hc1983461, hpExp := Block77056.hpExp983461, ht := by decide },
  { original := ⟨77304, by norm_num⟩, p := 983461, hp := Block77056.hp983461, r := 600042, t := 501266, hrt := by decide, hc1 := Block77056.hc1983461, hpExp := Block77056.hpExp983461, ht := by decide },
  { original := ⟨77305, by norm_num⟩, p := 983491, hp := Block77056.hp983491, r := 304482, t := 398318, hrt := by decide, hc1 := Block77056.hc1983491, hpExp := Block77056.hpExp983491, ht := by decide },
  { original := ⟨77306, by norm_num⟩, p := 983491, hp := Block77056.hp983491, r := 497708, t := 509264, hrt := by decide, hc1 := Block77056.hc1983491, hpExp := Block77056.hpExp983491, ht := by decide },
  { original := ⟨77307, by norm_num⟩, p := 983491, hp := Block77056.hp983491, r := 834305, t := 75909, hrt := by decide, hc1 := Block77056.hc1983491, hpExp := Block77056.hpExp983491, ht := by decide },
  { original := ⟨77308, by norm_num⟩, p := 983513, hp := Block77056.hp983513, r := 898324, t := 284035, hrt := by decide, hc1 := Block77056.hc1983513, hpExp := Block77056.hpExp983513, ht := by decide },
  { original := ⟨77309, by norm_num⟩, p := 983519, hp := Block77056.hp983519, r := 459567, t := 265993, hrt := by decide, hc1 := Block77056.hc1983519, hpExp := Block77056.hpExp983519, ht := by decide },
  { original := ⟨77310, by norm_num⟩, p := 983527, hp := Block77056.hp983527, r := 18879, t := 876369, hrt := by decide, hc1 := Block77056.hc1983527, hpExp := Block77056.hpExp983527, ht := by decide },
  { original := ⟨77311, by norm_num⟩, p := 983579, hp := Block77056.hp983579, r := 871146, t := 12413, hrt := by decide, hc1 := Block77056.hc1983579, hpExp := Block77056.hpExp983579, ht := by decide },
  { original := ⟨77312, by norm_num⟩, p := 983581, hp := Block77056.hp983581, r := 516605, t := 920005, hrt := by decide, hc1 := Block77056.hc1983581, hpExp := Block77056.hpExp983581, ht := by decide },
  { original := ⟨77313, by norm_num⟩, p := 983659, hp := Block77056.hp983659, r := 17445, t := 518593, hrt := by decide, hc1 := Block77056.hc1983659, hpExp := Block77056.hpExp983659, ht := by decide },
  { original := ⟨77314, by norm_num⟩, p := 983699, hp := Block77056.hp983699, r := 116274, t := 758933, hrt := by decide, hc1 := Block77056.hc1983699, hpExp := Block77056.hpExp983699, ht := by decide },
  { original := ⟨77315, by norm_num⟩, p := 983699, hp := Block77056.hp983699, r := 419789, t := 901651, hrt := by decide, hc1 := Block77056.hc1983699, hpExp := Block77056.hpExp983699, ht := by decide },
  { original := ⟨77316, by norm_num⟩, p := 983699, hp := Block77056.hp983699, r := 790937, t := 306814, hrt := by decide, hc1 := Block77056.hc1983699, hpExp := Block77056.hpExp983699, ht := by decide },
  { original := ⟨77317, by norm_num⟩, p := 983701, hp := Block77056.hp983701, r := 206213, t := 161479, hrt := by decide, hc1 := Block77056.hc1983701, hpExp := Block77056.hpExp983701, ht := by decide },
  { original := ⟨77318, by norm_num⟩, p := 983737, hp := Block77056.hp983737, r := 376519, t := 154213, hrt := by decide, hc1 := Block77056.hc1983737, hpExp := Block77056.hpExp983737, ht := by decide },
  { original := ⟨77319, by norm_num⟩, p := 983737, hp := Block77056.hp983737, r := 578111, t := 580149, hrt := by decide, hc1 := Block77056.hc1983737, hpExp := Block77056.hpExp983737, ht := by decide },
  { original := ⟨77320, by norm_num⟩, p := 983737, hp := Block77056.hp983737, r := 961337, t := 249375, hrt := by decide, hc1 := Block77056.hc1983737, hpExp := Block77056.hpExp983737, ht := by decide },
  { original := ⟨77321, by norm_num⟩, p := 983771, hp := Block77056.hp983771, r := 70021, t := 379328, hrt := by decide, hc1 := Block77056.hc1983771, hpExp := Block77056.hpExp983771, ht := by decide },
  { original := ⟨77322, by norm_num⟩, p := 983771, hp := Block77056.hp983771, r := 655448, t := 695496, hrt := by decide, hc1 := Block77056.hc1983771, hpExp := Block77056.hpExp983771, ht := by decide },
  { original := ⟨77323, by norm_num⟩, p := 983771, hp := Block77056.hp983771, r := 783811, t := 892718, hrt := by decide, hc1 := Block77056.hc1983771, hpExp := Block77056.hpExp983771, ht := by decide },
  { original := ⟨77324, by norm_num⟩, p := 983791, hp := Block77056.hp983791, r := 749715, t := 405131, hrt := by decide, hc1 := Block77056.hc1983791, hpExp := Block77056.hpExp983791, ht := by decide },
  { original := ⟨77325, by norm_num⟩, p := 983803, hp := Block77056.hp983803, r := 554292, t := 687778, hrt := by decide, hc1 := Block77056.hc1983803, hpExp := Block77056.hpExp983803, ht := by decide },
  { original := ⟨77326, by norm_num⟩, p := 983803, hp := Block77056.hp983803, r := 830958, t := 777935, hrt := by decide, hc1 := Block77056.hc1983803, hpExp := Block77056.hpExp983803, ht := by decide },
  { original := ⟨77327, by norm_num⟩, p := 983803, hp := Block77056.hp983803, r := 967940, t := 501893, hrt := by decide, hc1 := Block77056.hc1983803, hpExp := Block77056.hpExp983803, ht := by decide },
  { original := ⟨77328, by norm_num⟩, p := 983809, hp := Block77056.hp983809, r := 547939, t := 485499, hrt := by decide, hc1 := Block77056.hc1983809, hpExp := Block77056.hpExp983809, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime77056 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert77056 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert77056_original : CertSeq 77056 cert77056 := by intro i; fin_cases i <;> rfl

theorem cert77056_rawRoot (i : Fin 256) : rawEval (cert77056 i).p (cert77056 i).r = 0 := by
  exact cert_rawRoot (cert77056 i)

@[simp] theorem prime77056_absNorm (i : Fin 256) :
    (prime77056 i).asIdeal.absNorm = (cert77056 i).p := by
  simp [prime77056]

@[simp] theorem prime77056_inertiaDeg (i : Fin 256) :
    (prime77056 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime77056]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert77056_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert77056_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime77056_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime77056_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
