import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block19200
theorem hp215197 : Nat.Prime 215197 := by norm_num
theorem hc1215197 : (K28Cubic.c1 : ZMod 215197) ≠ 0 := by decide
theorem hpExp215197 : ¬ 215197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 215197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp215249 : Nat.Prime 215249 := by norm_num
theorem hc1215249 : (K28Cubic.c1 : ZMod 215249) ≠ 0 := by decide
theorem hpExp215249 : ¬ 215249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 215249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp215273 : Nat.Prime 215273 := by norm_num
theorem hc1215273 : (K28Cubic.c1 : ZMod 215273) ≠ 0 := by decide
theorem hpExp215273 : ¬ 215273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 215273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp215279 : Nat.Prime 215279 := by norm_num
theorem hc1215279 : (K28Cubic.c1 : ZMod 215279) ≠ 0 := by decide
theorem hpExp215279 : ¬ 215279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 215279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp215297 : Nat.Prime 215297 := by norm_num
theorem hc1215297 : (K28Cubic.c1 : ZMod 215297) ≠ 0 := by decide
theorem hpExp215297 : ¬ 215297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 215297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp215309 : Nat.Prime 215309 := by norm_num
theorem hc1215309 : (K28Cubic.c1 : ZMod 215309) ≠ 0 := by decide
theorem hpExp215309 : ¬ 215309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 215309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp215317 : Nat.Prime 215317 := by norm_num
theorem hc1215317 : (K28Cubic.c1 : ZMod 215317) ≠ 0 := by decide
theorem hpExp215317 : ¬ 215317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 215317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp215329 : Nat.Prime 215329 := by norm_num
theorem hc1215329 : (K28Cubic.c1 : ZMod 215329) ≠ 0 := by decide
theorem hpExp215329 : ¬ 215329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 215329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp215351 : Nat.Prime 215351 := by norm_num
theorem hc1215351 : (K28Cubic.c1 : ZMod 215351) ≠ 0 := by decide
theorem hpExp215351 : ¬ 215351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 215351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp215353 : Nat.Prime 215353 := by norm_num
theorem hc1215353 : (K28Cubic.c1 : ZMod 215353) ≠ 0 := by decide
theorem hpExp215353 : ¬ 215353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 215353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp215359 : Nat.Prime 215359 := by norm_num
theorem hc1215359 : (K28Cubic.c1 : ZMod 215359) ≠ 0 := by decide
theorem hpExp215359 : ¬ 215359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 215359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp215393 : Nat.Prime 215393 := by norm_num
theorem hc1215393 : (K28Cubic.c1 : ZMod 215393) ≠ 0 := by decide
theorem hpExp215393 : ¬ 215393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 215393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp215417 : Nat.Prime 215417 := by norm_num
theorem hc1215417 : (K28Cubic.c1 : ZMod 215417) ≠ 0 := by decide
theorem hpExp215417 : ¬ 215417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 215417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp215447 : Nat.Prime 215447 := by norm_num
theorem hc1215447 : (K28Cubic.c1 : ZMod 215447) ≠ 0 := by decide
theorem hpExp215447 : ¬ 215447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 215447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp215459 : Nat.Prime 215459 := by norm_num
theorem hc1215459 : (K28Cubic.c1 : ZMod 215459) ≠ 0 := by decide
theorem hpExp215459 : ¬ 215459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 215459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp215461 : Nat.Prime 215461 := by norm_num
theorem hc1215461 : (K28Cubic.c1 : ZMod 215461) ≠ 0 := by decide
theorem hpExp215461 : ¬ 215461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 215461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp215471 : Nat.Prime 215471 := by norm_num
theorem hc1215471 : (K28Cubic.c1 : ZMod 215471) ≠ 0 := by decide
theorem hpExp215471 : ¬ 215471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 215471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp215483 : Nat.Prime 215483 := by norm_num
theorem hc1215483 : (K28Cubic.c1 : ZMod 215483) ≠ 0 := by decide
theorem hpExp215483 : ¬ 215483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 215483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp215497 : Nat.Prime 215497 := by norm_num
theorem hc1215497 : (K28Cubic.c1 : ZMod 215497) ≠ 0 := by decide
theorem hpExp215497 : ¬ 215497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 215497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp215507 : Nat.Prime 215507 := by norm_num
theorem hc1215507 : (K28Cubic.c1 : ZMod 215507) ≠ 0 := by decide
theorem hpExp215507 : ¬ 215507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 215507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp215521 : Nat.Prime 215521 := by norm_num
theorem hc1215521 : (K28Cubic.c1 : ZMod 215521) ≠ 0 := by decide
theorem hpExp215521 : ¬ 215521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 215521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp215531 : Nat.Prime 215531 := by norm_num
theorem hc1215531 : (K28Cubic.c1 : ZMod 215531) ≠ 0 := by decide
theorem hpExp215531 : ¬ 215531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 215531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp215563 : Nat.Prime 215563 := by norm_num
theorem hc1215563 : (K28Cubic.c1 : ZMod 215563) ≠ 0 := by decide
theorem hpExp215563 : ¬ 215563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 215563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp215587 : Nat.Prime 215587 := by norm_num
theorem hc1215587 : (K28Cubic.c1 : ZMod 215587) ≠ 0 := by decide
theorem hpExp215587 : ¬ 215587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 215587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp215617 : Nat.Prime 215617 := by norm_num
theorem hc1215617 : (K28Cubic.c1 : ZMod 215617) ≠ 0 := by decide
theorem hpExp215617 : ¬ 215617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 215617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp215653 : Nat.Prime 215653 := by norm_num
theorem hc1215653 : (K28Cubic.c1 : ZMod 215653) ≠ 0 := by decide
theorem hpExp215653 : ¬ 215653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 215653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp215659 : Nat.Prime 215659 := by norm_num
theorem hc1215659 : (K28Cubic.c1 : ZMod 215659) ≠ 0 := by decide
theorem hpExp215659 : ¬ 215659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 215659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp215681 : Nat.Prime 215681 := by norm_num
theorem hc1215681 : (K28Cubic.c1 : ZMod 215681) ≠ 0 := by decide
theorem hpExp215681 : ¬ 215681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 215681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp215687 : Nat.Prime 215687 := by norm_num
theorem hc1215687 : (K28Cubic.c1 : ZMod 215687) ≠ 0 := by decide
theorem hpExp215687 : ¬ 215687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 215687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp215689 : Nat.Prime 215689 := by norm_num
theorem hc1215689 : (K28Cubic.c1 : ZMod 215689) ≠ 0 := by decide
theorem hpExp215689 : ¬ 215689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 215689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp215723 : Nat.Prime 215723 := by norm_num
theorem hc1215723 : (K28Cubic.c1 : ZMod 215723) ≠ 0 := by decide
theorem hpExp215723 : ¬ 215723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 215723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp215737 : Nat.Prime 215737 := by norm_num
theorem hc1215737 : (K28Cubic.c1 : ZMod 215737) ≠ 0 := by decide
theorem hpExp215737 : ¬ 215737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 215737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp215771 : Nat.Prime 215771 := by norm_num
theorem hc1215771 : (K28Cubic.c1 : ZMod 215771) ≠ 0 := by decide
theorem hpExp215771 : ¬ 215771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 215771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp215797 : Nat.Prime 215797 := by norm_num
theorem hc1215797 : (K28Cubic.c1 : ZMod 215797) ≠ 0 := by decide
theorem hpExp215797 : ¬ 215797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 215797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp215801 : Nat.Prime 215801 := by norm_num
theorem hc1215801 : (K28Cubic.c1 : ZMod 215801) ≠ 0 := by decide
theorem hpExp215801 : ¬ 215801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 215801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp215827 : Nat.Prime 215827 := by norm_num
theorem hc1215827 : (K28Cubic.c1 : ZMod 215827) ≠ 0 := by decide
theorem hpExp215827 : ¬ 215827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 215827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp215833 : Nat.Prime 215833 := by norm_num
theorem hc1215833 : (K28Cubic.c1 : ZMod 215833) ≠ 0 := by decide
theorem hpExp215833 : ¬ 215833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 215833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp215843 : Nat.Prime 215843 := by norm_num
theorem hc1215843 : (K28Cubic.c1 : ZMod 215843) ≠ 0 := by decide
theorem hpExp215843 : ¬ 215843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 215843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp215857 : Nat.Prime 215857 := by norm_num
theorem hc1215857 : (K28Cubic.c1 : ZMod 215857) ≠ 0 := by decide
theorem hpExp215857 : ¬ 215857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 215857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp215863 : Nat.Prime 215863 := by norm_num
theorem hc1215863 : (K28Cubic.c1 : ZMod 215863) ≠ 0 := by decide
theorem hpExp215863 : ¬ 215863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 215863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp215899 : Nat.Prime 215899 := by norm_num
theorem hc1215899 : (K28Cubic.c1 : ZMod 215899) ≠ 0 := by decide
theorem hpExp215899 : ¬ 215899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 215899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp215909 : Nat.Prime 215909 := by norm_num
theorem hc1215909 : (K28Cubic.c1 : ZMod 215909) ≠ 0 := by decide
theorem hpExp215909 : ¬ 215909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 215909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp215939 : Nat.Prime 215939 := by norm_num
theorem hc1215939 : (K28Cubic.c1 : ZMod 215939) ≠ 0 := by decide
theorem hpExp215939 : ¬ 215939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 215939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp215959 : Nat.Prime 215959 := by norm_num
theorem hc1215959 : (K28Cubic.c1 : ZMod 215959) ≠ 0 := by decide
theorem hpExp215959 : ¬ 215959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 215959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp215981 : Nat.Prime 215981 := by norm_num
theorem hc1215981 : (K28Cubic.c1 : ZMod 215981) ≠ 0 := by decide
theorem hpExp215981 : ¬ 215981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 215981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp215983 : Nat.Prime 215983 := by norm_num
theorem hc1215983 : (K28Cubic.c1 : ZMod 215983) ≠ 0 := by decide
theorem hpExp215983 : ¬ 215983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 215983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp216023 : Nat.Prime 216023 := by norm_num
theorem hc1216023 : (K28Cubic.c1 : ZMod 216023) ≠ 0 := by decide
theorem hpExp216023 : ¬ 216023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 216023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp216037 : Nat.Prime 216037 := by norm_num
theorem hc1216037 : (K28Cubic.c1 : ZMod 216037) ≠ 0 := by decide
theorem hpExp216037 : ¬ 216037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 216037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp216061 : Nat.Prime 216061 := by norm_num
theorem hc1216061 : (K28Cubic.c1 : ZMod 216061) ≠ 0 := by decide
theorem hpExp216061 : ¬ 216061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 216061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp216071 : Nat.Prime 216071 := by norm_num
theorem hc1216071 : (K28Cubic.c1 : ZMod 216071) ≠ 0 := by decide
theorem hpExp216071 : ¬ 216071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 216071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp216091 : Nat.Prime 216091 := by norm_num
theorem hc1216091 : (K28Cubic.c1 : ZMod 216091) ≠ 0 := by decide
theorem hpExp216091 : ¬ 216091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 216091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp216119 : Nat.Prime 216119 := by norm_num
theorem hc1216119 : (K28Cubic.c1 : ZMod 216119) ≠ 0 := by decide
theorem hpExp216119 : ¬ 216119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 216119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp216127 : Nat.Prime 216127 := by norm_num
theorem hc1216127 : (K28Cubic.c1 : ZMod 216127) ≠ 0 := by decide
theorem hpExp216127 : ¬ 216127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 216127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp216149 : Nat.Prime 216149 := by norm_num
theorem hc1216149 : (K28Cubic.c1 : ZMod 216149) ≠ 0 := by decide
theorem hpExp216149 : ¬ 216149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 216149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp216173 : Nat.Prime 216173 := by norm_num
theorem hc1216173 : (K28Cubic.c1 : ZMod 216173) ≠ 0 := by decide
theorem hpExp216173 : ¬ 216173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 216173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp216179 : Nat.Prime 216179 := by norm_num
theorem hc1216179 : (K28Cubic.c1 : ZMod 216179) ≠ 0 := by decide
theorem hpExp216179 : ¬ 216179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 216179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp216211 : Nat.Prime 216211 := by norm_num
theorem hc1216211 : (K28Cubic.c1 : ZMod 216211) ≠ 0 := by decide
theorem hpExp216211 : ¬ 216211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 216211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp216217 : Nat.Prime 216217 := by norm_num
theorem hc1216217 : (K28Cubic.c1 : ZMod 216217) ≠ 0 := by decide
theorem hpExp216217 : ¬ 216217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 216217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp216233 : Nat.Prime 216233 := by norm_num
theorem hc1216233 : (K28Cubic.c1 : ZMod 216233) ≠ 0 := by decide
theorem hpExp216233 : ¬ 216233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 216233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp216259 : Nat.Prime 216259 := by norm_num
theorem hc1216259 : (K28Cubic.c1 : ZMod 216259) ≠ 0 := by decide
theorem hpExp216259 : ¬ 216259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 216259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp216263 : Nat.Prime 216263 := by norm_num
theorem hc1216263 : (K28Cubic.c1 : ZMod 216263) ≠ 0 := by decide
theorem hpExp216263 : ¬ 216263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 216263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp216329 : Nat.Prime 216329 := by norm_num
theorem hc1216329 : (K28Cubic.c1 : ZMod 216329) ≠ 0 := by decide
theorem hpExp216329 : ¬ 216329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 216329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp216371 : Nat.Prime 216371 := by norm_num
theorem hc1216371 : (K28Cubic.c1 : ZMod 216371) ≠ 0 := by decide
theorem hpExp216371 : ¬ 216371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 216371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp216373 : Nat.Prime 216373 := by norm_num
theorem hc1216373 : (K28Cubic.c1 : ZMod 216373) ≠ 0 := by decide
theorem hpExp216373 : ¬ 216373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 216373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp216379 : Nat.Prime 216379 := by norm_num
theorem hc1216379 : (K28Cubic.c1 : ZMod 216379) ≠ 0 := by decide
theorem hpExp216379 : ¬ 216379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 216379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp216401 : Nat.Prime 216401 := by norm_num
theorem hc1216401 : (K28Cubic.c1 : ZMod 216401) ≠ 0 := by decide
theorem hpExp216401 : ¬ 216401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 216401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp216421 : Nat.Prime 216421 := by norm_num
theorem hc1216421 : (K28Cubic.c1 : ZMod 216421) ≠ 0 := by decide
theorem hpExp216421 : ¬ 216421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 216421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp216431 : Nat.Prime 216431 := by norm_num
theorem hc1216431 : (K28Cubic.c1 : ZMod 216431) ≠ 0 := by decide
theorem hpExp216431 : ¬ 216431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 216431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp216451 : Nat.Prime 216451 := by norm_num
theorem hc1216451 : (K28Cubic.c1 : ZMod 216451) ≠ 0 := by decide
theorem hpExp216451 : ¬ 216451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 216451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp216481 : Nat.Prime 216481 := by norm_num
theorem hc1216481 : (K28Cubic.c1 : ZMod 216481) ≠ 0 := by decide
theorem hpExp216481 : ¬ 216481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 216481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp216493 : Nat.Prime 216493 := by norm_num
theorem hc1216493 : (K28Cubic.c1 : ZMod 216493) ≠ 0 := by decide
theorem hpExp216493 : ¬ 216493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 216493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp216509 : Nat.Prime 216509 := by norm_num
theorem hc1216509 : (K28Cubic.c1 : ZMod 216509) ≠ 0 := by decide
theorem hpExp216509 : ¬ 216509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 216509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp216569 : Nat.Prime 216569 := by norm_num
theorem hc1216569 : (K28Cubic.c1 : ZMod 216569) ≠ 0 := by decide
theorem hpExp216569 : ¬ 216569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 216569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp216577 : Nat.Prime 216577 := by norm_num
theorem hc1216577 : (K28Cubic.c1 : ZMod 216577) ≠ 0 := by decide
theorem hpExp216577 : ¬ 216577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 216577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp216607 : Nat.Prime 216607 := by norm_num
theorem hc1216607 : (K28Cubic.c1 : ZMod 216607) ≠ 0 := by decide
theorem hpExp216607 : ¬ 216607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 216607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp216617 : Nat.Prime 216617 := by norm_num
theorem hc1216617 : (K28Cubic.c1 : ZMod 216617) ≠ 0 := by decide
theorem hpExp216617 : ¬ 216617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 216617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp216647 : Nat.Prime 216647 := by norm_num
theorem hc1216647 : (K28Cubic.c1 : ZMod 216647) ≠ 0 := by decide
theorem hpExp216647 : ¬ 216647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 216647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp216649 : Nat.Prime 216649 := by norm_num
theorem hc1216649 : (K28Cubic.c1 : ZMod 216649) ≠ 0 := by decide
theorem hpExp216649 : ¬ 216649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 216649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp216653 : Nat.Prime 216653 := by norm_num
theorem hc1216653 : (K28Cubic.c1 : ZMod 216653) ≠ 0 := by decide
theorem hpExp216653 : ¬ 216653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 216653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp216661 : Nat.Prime 216661 := by norm_num
theorem hc1216661 : (K28Cubic.c1 : ZMod 216661) ≠ 0 := by decide
theorem hpExp216661 : ¬ 216661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 216661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp216679 : Nat.Prime 216679 := by norm_num
theorem hc1216679 : (K28Cubic.c1 : ZMod 216679) ≠ 0 := by decide
theorem hpExp216679 : ¬ 216679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 216679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp216703 : Nat.Prime 216703 := by norm_num
theorem hc1216703 : (K28Cubic.c1 : ZMod 216703) ≠ 0 := by decide
theorem hpExp216703 : ¬ 216703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 216703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp216719 : Nat.Prime 216719 := by norm_num
theorem hc1216719 : (K28Cubic.c1 : ZMod 216719) ≠ 0 := by decide
theorem hpExp216719 : ¬ 216719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 216719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp216731 : Nat.Prime 216731 := by norm_num
theorem hc1216731 : (K28Cubic.c1 : ZMod 216731) ≠ 0 := by decide
theorem hpExp216731 : ¬ 216731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 216731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp216751 : Nat.Prime 216751 := by norm_num
theorem hc1216751 : (K28Cubic.c1 : ZMod 216751) ≠ 0 := by decide
theorem hpExp216751 : ¬ 216751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 216751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp216761 : Nat.Prime 216761 := by norm_num
theorem hc1216761 : (K28Cubic.c1 : ZMod 216761) ≠ 0 := by decide
theorem hpExp216761 : ¬ 216761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 216761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp216779 : Nat.Prime 216779 := by norm_num
theorem hc1216779 : (K28Cubic.c1 : ZMod 216779) ≠ 0 := by decide
theorem hpExp216779 : ¬ 216779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 216779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp216781 : Nat.Prime 216781 := by norm_num
theorem hc1216781 : (K28Cubic.c1 : ZMod 216781) ≠ 0 := by decide
theorem hpExp216781 : ¬ 216781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 216781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp216787 : Nat.Prime 216787 := by norm_num
theorem hc1216787 : (K28Cubic.c1 : ZMod 216787) ≠ 0 := by decide
theorem hpExp216787 : ¬ 216787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 216787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp216791 : Nat.Prime 216791 := by norm_num
theorem hc1216791 : (K28Cubic.c1 : ZMod 216791) ≠ 0 := by decide
theorem hpExp216791 : ¬ 216791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 216791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp216803 : Nat.Prime 216803 := by norm_num
theorem hc1216803 : (K28Cubic.c1 : ZMod 216803) ≠ 0 := by decide
theorem hpExp216803 : ¬ 216803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 216803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp216829 : Nat.Prime 216829 := by norm_num
theorem hc1216829 : (K28Cubic.c1 : ZMod 216829) ≠ 0 := by decide
theorem hpExp216829 : ¬ 216829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 216829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp216841 : Nat.Prime 216841 := by norm_num
theorem hc1216841 : (K28Cubic.c1 : ZMod 216841) ≠ 0 := by decide
theorem hpExp216841 : ¬ 216841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 216841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp216859 : Nat.Prime 216859 := by norm_num
theorem hc1216859 : (K28Cubic.c1 : ZMod 216859) ≠ 0 := by decide
theorem hpExp216859 : ¬ 216859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 216859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp216877 : Nat.Prime 216877 := by norm_num
theorem hc1216877 : (K28Cubic.c1 : ZMod 216877) ≠ 0 := by decide
theorem hpExp216877 : ¬ 216877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 216877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp216899 : Nat.Prime 216899 := by norm_num
theorem hc1216899 : (K28Cubic.c1 : ZMod 216899) ≠ 0 := by decide
theorem hpExp216899 : ¬ 216899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 216899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp216901 : Nat.Prime 216901 := by norm_num
theorem hc1216901 : (K28Cubic.c1 : ZMod 216901) ≠ 0 := by decide
theorem hpExp216901 : ¬ 216901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 216901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp216917 : Nat.Prime 216917 := by norm_num
theorem hc1216917 : (K28Cubic.c1 : ZMod 216917) ≠ 0 := by decide
theorem hpExp216917 : ¬ 216917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 216917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp216919 : Nat.Prime 216919 := by norm_num
theorem hc1216919 : (K28Cubic.c1 : ZMod 216919) ≠ 0 := by decide
theorem hpExp216919 : ¬ 216919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 216919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp216947 : Nat.Prime 216947 := by norm_num
theorem hc1216947 : (K28Cubic.c1 : ZMod 216947) ≠ 0 := by decide
theorem hpExp216947 : ¬ 216947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 216947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp216973 : Nat.Prime 216973 := by norm_num
theorem hc1216973 : (K28Cubic.c1 : ZMod 216973) ≠ 0 := by decide
theorem hpExp216973 : ¬ 216973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 216973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp216991 : Nat.Prime 216991 := by norm_num
theorem hc1216991 : (K28Cubic.c1 : ZMod 216991) ≠ 0 := by decide
theorem hpExp216991 : ¬ 216991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 216991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp217001 : Nat.Prime 217001 := by norm_num
theorem hc1217001 : (K28Cubic.c1 : ZMod 217001) ≠ 0 := by decide
theorem hpExp217001 : ¬ 217001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 217001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp217003 : Nat.Prime 217003 := by norm_num
theorem hc1217003 : (K28Cubic.c1 : ZMod 217003) ≠ 0 := by decide
theorem hpExp217003 : ¬ 217003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 217003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp217027 : Nat.Prime 217027 := by norm_num
theorem hc1217027 : (K28Cubic.c1 : ZMod 217027) ≠ 0 := by decide
theorem hpExp217027 : ¬ 217027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 217027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp217033 : Nat.Prime 217033 := by norm_num
theorem hc1217033 : (K28Cubic.c1 : ZMod 217033) ≠ 0 := by decide
theorem hpExp217033 : ¬ 217033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 217033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp217081 : Nat.Prime 217081 := by norm_num
theorem hc1217081 : (K28Cubic.c1 : ZMod 217081) ≠ 0 := by decide
theorem hpExp217081 : ¬ 217081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 217081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp217163 : Nat.Prime 217163 := by norm_num
theorem hc1217163 : (K28Cubic.c1 : ZMod 217163) ≠ 0 := by decide
theorem hpExp217163 : ¬ 217163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 217163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp217169 : Nat.Prime 217169 := by norm_num
theorem hc1217169 : (K28Cubic.c1 : ZMod 217169) ≠ 0 := by decide
theorem hpExp217169 : ¬ 217169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 217169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp217201 : Nat.Prime 217201 := by norm_num
theorem hc1217201 : (K28Cubic.c1 : ZMod 217201) ≠ 0 := by decide
theorem hpExp217201 : ¬ 217201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 217201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp217207 : Nat.Prime 217207 := by norm_num
theorem hc1217207 : (K28Cubic.c1 : ZMod 217207) ≠ 0 := by decide
theorem hpExp217207 : ¬ 217207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 217207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp217219 : Nat.Prime 217219 := by norm_num
theorem hc1217219 : (K28Cubic.c1 : ZMod 217219) ≠ 0 := by decide
theorem hpExp217219 : ¬ 217219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 217219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp217223 : Nat.Prime 217223 := by norm_num
theorem hc1217223 : (K28Cubic.c1 : ZMod 217223) ≠ 0 := by decide
theorem hpExp217223 : ¬ 217223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 217223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp217229 : Nat.Prime 217229 := by norm_num
theorem hc1217229 : (K28Cubic.c1 : ZMod 217229) ≠ 0 := by decide
theorem hpExp217229 : ¬ 217229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 217229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp217241 : Nat.Prime 217241 := by norm_num
theorem hc1217241 : (K28Cubic.c1 : ZMod 217241) ≠ 0 := by decide
theorem hpExp217241 : ¬ 217241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 217241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp217253 : Nat.Prime 217253 := by norm_num
theorem hc1217253 : (K28Cubic.c1 : ZMod 217253) ≠ 0 := by decide
theorem hpExp217253 : ¬ 217253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 217253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp217307 : Nat.Prime 217307 := by norm_num
theorem hc1217307 : (K28Cubic.c1 : ZMod 217307) ≠ 0 := by decide
theorem hpExp217307 : ¬ 217307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 217307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp217313 : Nat.Prime 217313 := by norm_num
theorem hc1217313 : (K28Cubic.c1 : ZMod 217313) ≠ 0 := by decide
theorem hpExp217313 : ¬ 217313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 217313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp217319 : Nat.Prime 217319 := by norm_num
theorem hc1217319 : (K28Cubic.c1 : ZMod 217319) ≠ 0 := by decide
theorem hpExp217319 : ¬ 217319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 217319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp217337 : Nat.Prime 217337 := by norm_num
theorem hc1217337 : (K28Cubic.c1 : ZMod 217337) ≠ 0 := by decide
theorem hpExp217337 : ¬ 217337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 217337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp217339 : Nat.Prime 217339 := by norm_num
theorem hc1217339 : (K28Cubic.c1 : ZMod 217339) ≠ 0 := by decide
theorem hpExp217339 : ¬ 217339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 217339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp217351 : Nat.Prime 217351 := by norm_num
theorem hc1217351 : (K28Cubic.c1 : ZMod 217351) ≠ 0 := by decide
theorem hpExp217351 : ¬ 217351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 217351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp217361 : Nat.Prime 217361 := by norm_num
theorem hc1217361 : (K28Cubic.c1 : ZMod 217361) ≠ 0 := by decide
theorem hpExp217361 : ¬ 217361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 217361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp217367 : Nat.Prime 217367 := by norm_num
theorem hc1217367 : (K28Cubic.c1 : ZMod 217367) ≠ 0 := by decide
theorem hpExp217367 : ¬ 217367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 217367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp217369 : Nat.Prime 217369 := by norm_num
theorem hc1217369 : (K28Cubic.c1 : ZMod 217369) ≠ 0 := by decide
theorem hpExp217369 : ¬ 217369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 217369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp217397 : Nat.Prime 217397 := by norm_num
theorem hc1217397 : (K28Cubic.c1 : ZMod 217397) ≠ 0 := by decide
theorem hpExp217397 : ¬ 217397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 217397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp217409 : Nat.Prime 217409 := by norm_num
theorem hc1217409 : (K28Cubic.c1 : ZMod 217409) ≠ 0 := by decide
theorem hpExp217409 : ¬ 217409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 217409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp217411 : Nat.Prime 217411 := by norm_num
theorem hc1217411 : (K28Cubic.c1 : ZMod 217411) ≠ 0 := by decide
theorem hpExp217411 : ¬ 217411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 217411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp217421 : Nat.Prime 217421 := by norm_num
theorem hc1217421 : (K28Cubic.c1 : ZMod 217421) ≠ 0 := by decide
theorem hpExp217421 : ¬ 217421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 217421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp217429 : Nat.Prime 217429 := by norm_num
theorem hc1217429 : (K28Cubic.c1 : ZMod 217429) ≠ 0 := by decide
theorem hpExp217429 : ¬ 217429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 217429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp217439 : Nat.Prime 217439 := by norm_num
theorem hc1217439 : (K28Cubic.c1 : ZMod 217439) ≠ 0 := by decide
theorem hpExp217439 : ¬ 217439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 217439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp217457 : Nat.Prime 217457 := by norm_num
theorem hc1217457 : (K28Cubic.c1 : ZMod 217457) ≠ 0 := by decide
theorem hpExp217457 : ¬ 217457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 217457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp217463 : Nat.Prime 217463 := by norm_num
theorem hc1217463 : (K28Cubic.c1 : ZMod 217463) ≠ 0 := by decide
theorem hpExp217463 : ¬ 217463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 217463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp217489 : Nat.Prime 217489 := by norm_num
theorem hc1217489 : (K28Cubic.c1 : ZMod 217489) ≠ 0 := by decide
theorem hpExp217489 : ¬ 217489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 217489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp217499 : Nat.Prime 217499 := by norm_num
theorem hc1217499 : (K28Cubic.c1 : ZMod 217499) ≠ 0 := by decide
theorem hpExp217499 : ¬ 217499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 217499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp217517 : Nat.Prime 217517 := by norm_num
theorem hc1217517 : (K28Cubic.c1 : ZMod 217517) ≠ 0 := by decide
theorem hpExp217517 : ¬ 217517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 217517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp217577 : Nat.Prime 217577 := by norm_num
theorem hc1217577 : (K28Cubic.c1 : ZMod 217577) ≠ 0 := by decide
theorem hpExp217577 : ¬ 217577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 217577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp217579 : Nat.Prime 217579 := by norm_num
theorem hc1217579 : (K28Cubic.c1 : ZMod 217579) ≠ 0 := by decide
theorem hpExp217579 : ¬ 217579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 217579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp217681 : Nat.Prime 217681 := by norm_num
theorem hc1217681 : (K28Cubic.c1 : ZMod 217681) ≠ 0 := by decide
theorem hpExp217681 : ¬ 217681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 217681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp217697 : Nat.Prime 217697 := by norm_num
theorem hc1217697 : (K28Cubic.c1 : ZMod 217697) ≠ 0 := by decide
theorem hpExp217697 : ¬ 217697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 217697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp217717 : Nat.Prime 217717 := by norm_num
theorem hc1217717 : (K28Cubic.c1 : ZMod 217717) ≠ 0 := by decide
theorem hpExp217717 : ¬ 217717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 217717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp217727 : Nat.Prime 217727 := by norm_num
theorem hc1217727 : (K28Cubic.c1 : ZMod 217727) ≠ 0 := by decide
theorem hpExp217727 : ¬ 217727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 217727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp217733 : Nat.Prime 217733 := by norm_num
theorem hc1217733 : (K28Cubic.c1 : ZMod 217733) ≠ 0 := by decide
theorem hpExp217733 : ¬ 217733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 217733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp217747 : Nat.Prime 217747 := by norm_num
theorem hc1217747 : (K28Cubic.c1 : ZMod 217747) ≠ 0 := by decide
theorem hpExp217747 : ¬ 217747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 217747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp217771 : Nat.Prime 217771 := by norm_num
theorem hc1217771 : (K28Cubic.c1 : ZMod 217771) ≠ 0 := by decide
theorem hpExp217771 : ¬ 217771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 217771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp217781 : Nat.Prime 217781 := by norm_num
theorem hc1217781 : (K28Cubic.c1 : ZMod 217781) ≠ 0 := by decide
theorem hpExp217781 : ¬ 217781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 217781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp217793 : Nat.Prime 217793 := by norm_num
theorem hc1217793 : (K28Cubic.c1 : ZMod 217793) ≠ 0 := by decide
theorem hpExp217793 : ¬ 217793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 217793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp217823 : Nat.Prime 217823 := by norm_num
theorem hc1217823 : (K28Cubic.c1 : ZMod 217823) ≠ 0 := by decide
theorem hpExp217823 : ¬ 217823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 217823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp217829 : Nat.Prime 217829 := by norm_num
theorem hc1217829 : (K28Cubic.c1 : ZMod 217829) ≠ 0 := by decide
theorem hpExp217829 : ¬ 217829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 217829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp217849 : Nat.Prime 217849 := by norm_num
theorem hc1217849 : (K28Cubic.c1 : ZMod 217849) ≠ 0 := by decide
theorem hpExp217849 : ¬ 217849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 217849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp217859 : Nat.Prime 217859 := by norm_num
theorem hc1217859 : (K28Cubic.c1 : ZMod 217859) ≠ 0 := by decide
theorem hpExp217859 : ¬ 217859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 217859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp217901 : Nat.Prime 217901 := by norm_num
theorem hc1217901 : (K28Cubic.c1 : ZMod 217901) ≠ 0 := by decide
theorem hpExp217901 : ¬ 217901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 217901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp217907 : Nat.Prime 217907 := by norm_num
theorem hc1217907 : (K28Cubic.c1 : ZMod 217907) ≠ 0 := by decide
theorem hpExp217907 : ¬ 217907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 217907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp217933 : Nat.Prime 217933 := by norm_num
theorem hc1217933 : (K28Cubic.c1 : ZMod 217933) ≠ 0 := by decide
theorem hpExp217933 : ¬ 217933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 217933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp217969 : Nat.Prime 217969 := by norm_num
theorem hc1217969 : (K28Cubic.c1 : ZMod 217969) ≠ 0 := by decide
theorem hpExp217969 : ¬ 217969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 217969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp217979 : Nat.Prime 217979 := by norm_num
theorem hc1217979 : (K28Cubic.c1 : ZMod 217979) ≠ 0 := by decide
theorem hpExp217979 : ¬ 217979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 217979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp218003 : Nat.Prime 218003 := by norm_num
theorem hc1218003 : (K28Cubic.c1 : ZMod 218003) ≠ 0 := by decide
theorem hpExp218003 : ¬ 218003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 218003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp218021 : Nat.Prime 218021 := by norm_num
theorem hc1218021 : (K28Cubic.c1 : ZMod 218021) ≠ 0 := by decide
theorem hpExp218021 : ¬ 218021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 218021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp218069 : Nat.Prime 218069 := by norm_num
theorem hc1218069 : (K28Cubic.c1 : ZMod 218069) ≠ 0 := by decide
theorem hpExp218069 : ¬ 218069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 218069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp218077 : Nat.Prime 218077 := by norm_num
theorem hc1218077 : (K28Cubic.c1 : ZMod 218077) ≠ 0 := by decide
theorem hpExp218077 : ¬ 218077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 218077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp218081 : Nat.Prime 218081 := by norm_num
theorem hc1218081 : (K28Cubic.c1 : ZMod 218081) ≠ 0 := by decide
theorem hpExp218081 : ¬ 218081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 218081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp218087 : Nat.Prime 218087 := by norm_num
theorem hc1218087 : (K28Cubic.c1 : ZMod 218087) ≠ 0 := by decide
theorem hpExp218087 : ¬ 218087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 218087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp218117 : Nat.Prime 218117 := by norm_num
theorem hc1218117 : (K28Cubic.c1 : ZMod 218117) ≠ 0 := by decide
theorem hpExp218117 : ¬ 218117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 218117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp218131 : Nat.Prime 218131 := by norm_num
theorem hc1218131 : (K28Cubic.c1 : ZMod 218131) ≠ 0 := by decide
theorem hpExp218131 : ¬ 218131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 218131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp218137 : Nat.Prime 218137 := by norm_num
theorem hc1218137 : (K28Cubic.c1 : ZMod 218137) ≠ 0 := by decide
theorem hpExp218137 : ¬ 218137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 218137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp218143 : Nat.Prime 218143 := by norm_num
theorem hc1218143 : (K28Cubic.c1 : ZMod 218143) ≠ 0 := by decide
theorem hpExp218143 : ¬ 218143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 218143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp218149 : Nat.Prime 218149 := by norm_num
theorem hc1218149 : (K28Cubic.c1 : ZMod 218149) ≠ 0 := by decide
theorem hpExp218149 : ¬ 218149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 218149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block19200

/-- Raw-root certificates 19200 through 19455; original columns are stored explicitly. -/
def cert19200 : Fin 256 → RootCert := ![
  { original := ⟨19217, by norm_num⟩, p := 215197, hp := Block19200.hp215197, r := 83658, t := 37774, hrt := by decide, hc1 := Block19200.hc1215197, hpExp := Block19200.hpExp215197, ht := by decide },
  { original := ⟨19218, by norm_num⟩, p := 215249, hp := Block19200.hp215249, r := 122450, t := 12851, hrt := by decide, hc1 := Block19200.hc1215249, hpExp := Block19200.hpExp215249, ht := by decide },
  { original := ⟨19219, by norm_num⟩, p := 215273, hp := Block19200.hp215273, r := 126266, t := 53540, hrt := by decide, hc1 := Block19200.hc1215273, hpExp := Block19200.hpExp215273, ht := by decide },
  { original := ⟨19220, by norm_num⟩, p := 215279, hp := Block19200.hp215279, r := 40176, t := 183942, hrt := by decide, hc1 := Block19200.hc1215279, hpExp := Block19200.hpExp215279, ht := by decide },
  { original := ⟨19221, by norm_num⟩, p := 215279, hp := Block19200.hp215279, r := 53359, t := 63898, hrt := by decide, hc1 := Block19200.hc1215279, hpExp := Block19200.hpExp215279, ht := by decide },
  { original := ⟨19222, by norm_num⟩, p := 215279, hp := Block19200.hp215279, r := 123392, t := 182718, hrt := by decide, hc1 := Block19200.hc1215279, hpExp := Block19200.hpExp215279, ht := by decide },
  { original := ⟨19223, by norm_num⟩, p := 215297, hp := Block19200.hp215297, r := 6246, t := 113708, hrt := by decide, hc1 := Block19200.hc1215297, hpExp := Block19200.hpExp215297, ht := by decide },
  { original := ⟨19224, by norm_num⟩, p := 215297, hp := Block19200.hp215297, r := 32147, t := 70804, hrt := by decide, hc1 := Block19200.hc1215297, hpExp := Block19200.hpExp215297, ht := by decide },
  { original := ⟨19225, by norm_num⟩, p := 215297, hp := Block19200.hp215297, r := 137123, t := 30785, hrt := by decide, hc1 := Block19200.hc1215297, hpExp := Block19200.hpExp215297, ht := by decide },
  { original := ⟨19226, by norm_num⟩, p := 215309, hp := Block19200.hp215309, r := 184705, t := 74265, hrt := by decide, hc1 := Block19200.hc1215309, hpExp := Block19200.hpExp215309, ht := by decide },
  { original := ⟨19227, by norm_num⟩, p := 215317, hp := Block19200.hp215317, r := 1378, t := 8765, hrt := by decide, hc1 := Block19200.hc1215317, hpExp := Block19200.hpExp215317, ht := by decide },
  { original := ⟨19228, by norm_num⟩, p := 215317, hp := Block19200.hp215317, r := 61314, t := 158729, hrt := by decide, hc1 := Block19200.hc1215317, hpExp := Block19200.hpExp215317, ht := by decide },
  { original := ⟨19229, by norm_num⟩, p := 215317, hp := Block19200.hp215317, r := 200402, t := 47823, hrt := by decide, hc1 := Block19200.hc1215317, hpExp := Block19200.hpExp215317, ht := by decide },
  { original := ⟨19230, by norm_num⟩, p := 215329, hp := Block19200.hp215329, r := 28763, t := 3438, hrt := by decide, hc1 := Block19200.hc1215329, hpExp := Block19200.hpExp215329, ht := by decide },
  { original := ⟨19231, by norm_num⟩, p := 215351, hp := Block19200.hp215351, r := 139509, t := 108394, hrt := by decide, hc1 := Block19200.hc1215351, hpExp := Block19200.hpExp215351, ht := by decide },
  { original := ⟨19232, by norm_num⟩, p := 215351, hp := Block19200.hp215351, r := 151377, t := 116248, hrt := by decide, hc1 := Block19200.hc1215351, hpExp := Block19200.hpExp215351, ht := by decide },
  { original := ⟨19233, by norm_num⟩, p := 215351, hp := Block19200.hp215351, r := 204503, t := 206060, hrt := by decide, hc1 := Block19200.hc1215351, hpExp := Block19200.hpExp215351, ht := by decide },
  { original := ⟨19234, by norm_num⟩, p := 215353, hp := Block19200.hp215353, r := 818, t := 137629, hrt := by decide, hc1 := Block19200.hc1215353, hpExp := Block19200.hpExp215353, ht := by decide },
  { original := ⟨19235, by norm_num⟩, p := 215359, hp := Block19200.hp215359, r := 43977, t := 78849, hrt := by decide, hc1 := Block19200.hc1215359, hpExp := Block19200.hpExp215359, ht := by decide },
  { original := ⟨19236, by norm_num⟩, p := 215393, hp := Block19200.hp215393, r := 146144, t := 161189, hrt := by decide, hc1 := Block19200.hc1215393, hpExp := Block19200.hpExp215393, ht := by decide },
  { original := ⟨19237, by norm_num⟩, p := 215417, hp := Block19200.hp215417, r := 16972, t := 144484, hrt := by decide, hc1 := Block19200.hc1215417, hpExp := Block19200.hpExp215417, ht := by decide },
  { original := ⟨19238, by norm_num⟩, p := 215417, hp := Block19200.hp215417, r := 143117, t := 90207, hrt := by decide, hc1 := Block19200.hc1215417, hpExp := Block19200.hpExp215417, ht := by decide },
  { original := ⟨19239, by norm_num⟩, p := 215417, hp := Block19200.hp215417, r := 179525, t := 196143, hrt := by decide, hc1 := Block19200.hc1215417, hpExp := Block19200.hpExp215417, ht := by decide },
  { original := ⟨19240, by norm_num⟩, p := 215447, hp := Block19200.hp215447, r := 59200, t := 159142, hrt := by decide, hc1 := Block19200.hc1215447, hpExp := Block19200.hpExp215447, ht := by decide },
  { original := ⟨19241, by norm_num⟩, p := 215459, hp := Block19200.hp215459, r := 23691, t := 60052, hrt := by decide, hc1 := Block19200.hc1215459, hpExp := Block19200.hpExp215459, ht := by decide },
  { original := ⟨19242, by norm_num⟩, p := 215461, hp := Block19200.hp215461, r := 42706, t := 141893, hrt := by decide, hc1 := Block19200.hc1215461, hpExp := Block19200.hpExp215461, ht := by decide },
  { original := ⟨19243, by norm_num⟩, p := 215471, hp := Block19200.hp215471, r := 157998, t := 38433, hrt := by decide, hc1 := Block19200.hc1215471, hpExp := Block19200.hpExp215471, ht := by decide },
  { original := ⟨19244, by norm_num⟩, p := 215483, hp := Block19200.hp215483, r := 50233, t := 212537, hrt := by decide, hc1 := Block19200.hc1215483, hpExp := Block19200.hpExp215483, ht := by decide },
  { original := ⟨19245, by norm_num⟩, p := 215483, hp := Block19200.hp215483, r := 120222, t := 105090, hrt := by decide, hc1 := Block19200.hc1215483, hpExp := Block19200.hpExp215483, ht := by decide },
  { original := ⟨19246, by norm_num⟩, p := 215483, hp := Block19200.hp215483, r := 162499, t := 113339, hrt := by decide, hc1 := Block19200.hc1215483, hpExp := Block19200.hpExp215483, ht := by decide },
  { original := ⟨19247, by norm_num⟩, p := 215497, hp := Block19200.hp215497, r := 198977, t := 85055, hrt := by decide, hc1 := Block19200.hc1215497, hpExp := Block19200.hpExp215497, ht := by decide },
  { original := ⟨19248, by norm_num⟩, p := 215507, hp := Block19200.hp215507, r := 15759, t := 76513, hrt := by decide, hc1 := Block19200.hc1215507, hpExp := Block19200.hpExp215507, ht := by decide },
  { original := ⟨19249, by norm_num⟩, p := 215507, hp := Block19200.hp215507, r := 117829, t := 166856, hrt := by decide, hc1 := Block19200.hc1215507, hpExp := Block19200.hpExp215507, ht := by decide },
  { original := ⟨19250, by norm_num⟩, p := 215507, hp := Block19200.hp215507, r := 154861, t := 187645, hrt := by decide, hc1 := Block19200.hc1215507, hpExp := Block19200.hpExp215507, ht := by decide },
  { original := ⟨19251, by norm_num⟩, p := 215521, hp := Block19200.hp215521, r := 43882, t := 138040, hrt := by decide, hc1 := Block19200.hc1215521, hpExp := Block19200.hpExp215521, ht := by decide },
  { original := ⟨19252, by norm_num⟩, p := 215521, hp := Block19200.hp215521, r := 85182, t := 98444, hrt := by decide, hc1 := Block19200.hc1215521, hpExp := Block19200.hpExp215521, ht := by decide },
  { original := ⟨19253, by norm_num⟩, p := 215521, hp := Block19200.hp215521, r := 105418, t := 194558, hrt := by decide, hc1 := Block19200.hc1215521, hpExp := Block19200.hpExp215521, ht := by decide },
  { original := ⟨19254, by norm_num⟩, p := 215531, hp := Block19200.hp215531, r := 11955, t := 211835, hrt := by decide, hc1 := Block19200.hc1215531, hpExp := Block19200.hpExp215531, ht := by decide },
  { original := ⟨19255, by norm_num⟩, p := 215563, hp := Block19200.hp215563, r := 164483, t := 194686, hrt := by decide, hc1 := Block19200.hc1215563, hpExp := Block19200.hpExp215563, ht := by decide },
  { original := ⟨19256, by norm_num⟩, p := 215587, hp := Block19200.hp215587, r := 90654, t := 118619, hrt := by decide, hc1 := Block19200.hc1215587, hpExp := Block19200.hpExp215587, ht := by decide },
  { original := ⟨19257, by norm_num⟩, p := 215617, hp := Block19200.hp215617, r := 106311, t := 143599, hrt := by decide, hc1 := Block19200.hc1215617, hpExp := Block19200.hpExp215617, ht := by decide },
  { original := ⟨19258, by norm_num⟩, p := 215653, hp := Block19200.hp215653, r := 177557, t := 179483, hrt := by decide, hc1 := Block19200.hc1215653, hpExp := Block19200.hpExp215653, ht := by decide },
  { original := ⟨19259, by norm_num⟩, p := 215659, hp := Block19200.hp215659, r := 39785, t := 72653, hrt := by decide, hc1 := Block19200.hc1215659, hpExp := Block19200.hpExp215659, ht := by decide },
  { original := ⟨19260, by norm_num⟩, p := 215681, hp := Block19200.hp215681, r := 187124, t := 110286, hrt := by decide, hc1 := Block19200.hc1215681, hpExp := Block19200.hpExp215681, ht := by decide },
  { original := ⟨19261, by norm_num⟩, p := 215687, hp := Block19200.hp215687, r := 107363, t := 38666, hrt := by decide, hc1 := Block19200.hc1215687, hpExp := Block19200.hpExp215687, ht := by decide },
  { original := ⟨19262, by norm_num⟩, p := 215687, hp := Block19200.hp215687, r := 187972, t := 118731, hrt := by decide, hc1 := Block19200.hc1215687, hpExp := Block19200.hpExp215687, ht := by decide },
  { original := ⟨19263, by norm_num⟩, p := 215687, hp := Block19200.hp215687, r := 191025, t := 58290, hrt := by decide, hc1 := Block19200.hc1215687, hpExp := Block19200.hpExp215687, ht := by decide },
  { original := ⟨19264, by norm_num⟩, p := 215689, hp := Block19200.hp215689, r := 102463, t := 120040, hrt := by decide, hc1 := Block19200.hc1215689, hpExp := Block19200.hpExp215689, ht := by decide },
  { original := ⟨19265, by norm_num⟩, p := 215723, hp := Block19200.hp215723, r := 7916, t := 199959, hrt := by decide, hc1 := Block19200.hc1215723, hpExp := Block19200.hpExp215723, ht := by decide },
  { original := ⟨19266, by norm_num⟩, p := 215737, hp := Block19200.hp215737, r := 4692, t := 206022, hrt := by decide, hc1 := Block19200.hc1215737, hpExp := Block19200.hpExp215737, ht := by decide },
  { original := ⟨19267, by norm_num⟩, p := 215737, hp := Block19200.hp215737, r := 144054, t := 208818, hrt := by decide, hc1 := Block19200.hc1215737, hpExp := Block19200.hpExp215737, ht := by decide },
  { original := ⟨19268, by norm_num⟩, p := 215737, hp := Block19200.hp215737, r := 181460, t := 16634, hrt := by decide, hc1 := Block19200.hc1215737, hpExp := Block19200.hpExp215737, ht := by decide },
  { original := ⟨19269, by norm_num⟩, p := 215771, hp := Block19200.hp215771, r := 189071, t := 156677, hrt := by decide, hc1 := Block19200.hc1215771, hpExp := Block19200.hpExp215771, ht := by decide },
  { original := ⟨19270, by norm_num⟩, p := 215797, hp := Block19200.hp215797, r := 148751, t := 52892, hrt := by decide, hc1 := Block19200.hc1215797, hpExp := Block19200.hpExp215797, ht := by decide },
  { original := ⟨19271, by norm_num⟩, p := 215797, hp := Block19200.hp215797, r := 155980, t := 154599, hrt := by decide, hc1 := Block19200.hc1215797, hpExp := Block19200.hpExp215797, ht := by decide },
  { original := ⟨19272, by norm_num⟩, p := 215797, hp := Block19200.hp215797, r := 173570, t := 8306, hrt := by decide, hc1 := Block19200.hc1215797, hpExp := Block19200.hpExp215797, ht := by decide },
  { original := ⟨19273, by norm_num⟩, p := 215801, hp := Block19200.hp215801, r := 73402, t := 146419, hrt := by decide, hc1 := Block19200.hc1215801, hpExp := Block19200.hpExp215801, ht := by decide },
  { original := ⟨19274, by norm_num⟩, p := 215827, hp := Block19200.hp215827, r := 163607, t := 59101, hrt := by decide, hc1 := Block19200.hc1215827, hpExp := Block19200.hpExp215827, ht := by decide },
  { original := ⟨19275, by norm_num⟩, p := 215833, hp := Block19200.hp215833, r := 81912, t := 157826, hrt := by decide, hc1 := Block19200.hc1215833, hpExp := Block19200.hpExp215833, ht := by decide },
  { original := ⟨19276, by norm_num⟩, p := 215843, hp := Block19200.hp215843, r := 168468, t := 49498, hrt := by decide, hc1 := Block19200.hc1215843, hpExp := Block19200.hpExp215843, ht := by decide },
  { original := ⟨19277, by norm_num⟩, p := 215857, hp := Block19200.hp215857, r := 128784, t := 17790, hrt := by decide, hc1 := Block19200.hc1215857, hpExp := Block19200.hpExp215857, ht := by decide },
  { original := ⟨19278, by norm_num⟩, p := 215857, hp := Block19200.hp215857, r := 148321, t := 8351, hrt := by decide, hc1 := Block19200.hc1215857, hpExp := Block19200.hpExp215857, ht := by decide },
  { original := ⟨19279, by norm_num⟩, p := 215857, hp := Block19200.hp215857, r := 198148, t := 189716, hrt := by decide, hc1 := Block19200.hc1215857, hpExp := Block19200.hpExp215857, ht := by decide },
  { original := ⟨19280, by norm_num⟩, p := 215863, hp := Block19200.hp215863, r := 13008, t := 6992, hrt := by decide, hc1 := Block19200.hc1215863, hpExp := Block19200.hpExp215863, ht := by decide },
  { original := ⟨19281, by norm_num⟩, p := 215863, hp := Block19200.hp215863, r := 97269, t := 15820, hrt := by decide, hc1 := Block19200.hc1215863, hpExp := Block19200.hpExp215863, ht := by decide },
  { original := ⟨19282, by norm_num⟩, p := 215863, hp := Block19200.hp215863, r := 162023, t := 193051, hrt := by decide, hc1 := Block19200.hc1215863, hpExp := Block19200.hpExp215863, ht := by decide },
  { original := ⟨19283, by norm_num⟩, p := 215899, hp := Block19200.hp215899, r := 75337, t := 72335, hrt := by decide, hc1 := Block19200.hc1215899, hpExp := Block19200.hpExp215899, ht := by decide },
  { original := ⟨19284, by norm_num⟩, p := 215899, hp := Block19200.hp215899, r := 108271, t := 205502, hrt := by decide, hc1 := Block19200.hc1215899, hpExp := Block19200.hpExp215899, ht := by decide },
  { original := ⟨19285, by norm_num⟩, p := 215899, hp := Block19200.hp215899, r := 214337, t := 153961, hrt := by decide, hc1 := Block19200.hc1215899, hpExp := Block19200.hpExp215899, ht := by decide },
  { original := ⟨19286, by norm_num⟩, p := 215909, hp := Block19200.hp215909, r := 7269, t := 45215, hrt := by decide, hc1 := Block19200.hc1215909, hpExp := Block19200.hpExp215909, ht := by decide },
  { original := ⟨19287, by norm_num⟩, p := 215939, hp := Block19200.hp215939, r := 5143, t := 200678, hrt := by decide, hc1 := Block19200.hc1215939, hpExp := Block19200.hpExp215939, ht := by decide },
  { original := ⟨19288, by norm_num⟩, p := 215939, hp := Block19200.hp215939, r := 49655, t := 93007, hrt := by decide, hc1 := Block19200.hc1215939, hpExp := Block19200.hpExp215939, ht := by decide },
  { original := ⟨19289, by norm_num⟩, p := 215939, hp := Block19200.hp215939, r := 94719, t := 138193, hrt := by decide, hc1 := Block19200.hc1215939, hpExp := Block19200.hpExp215939, ht := by decide },
  { original := ⟨19290, by norm_num⟩, p := 215959, hp := Block19200.hp215959, r := 45814, t := 98234, hrt := by decide, hc1 := Block19200.hc1215959, hpExp := Block19200.hpExp215959, ht := by decide },
  { original := ⟨19291, by norm_num⟩, p := 215981, hp := Block19200.hp215981, r := 28731, t := 156732, hrt := by decide, hc1 := Block19200.hc1215981, hpExp := Block19200.hpExp215981, ht := by decide },
  { original := ⟨19292, by norm_num⟩, p := 215981, hp := Block19200.hp215981, r := 34932, t := 80622, hrt := by decide, hc1 := Block19200.hc1215981, hpExp := Block19200.hpExp215981, ht := by decide },
  { original := ⟨19293, by norm_num⟩, p := 215981, hp := Block19200.hp215981, r := 61588, t := 194608, hrt := by decide, hc1 := Block19200.hc1215981, hpExp := Block19200.hpExp215981, ht := by decide },
  { original := ⟨19294, by norm_num⟩, p := 215983, hp := Block19200.hp215983, r := 161129, t := 183158, hrt := by decide, hc1 := Block19200.hc1215983, hpExp := Block19200.hpExp215983, ht := by decide },
  { original := ⟨19295, by norm_num⟩, p := 216023, hp := Block19200.hp216023, r := 116032, t := 109673, hrt := by decide, hc1 := Block19200.hc1216023, hpExp := Block19200.hpExp216023, ht := by decide },
  { original := ⟨19296, by norm_num⟩, p := 216037, hp := Block19200.hp216037, r := 157596, t := 70052, hrt := by decide, hc1 := Block19200.hc1216037, hpExp := Block19200.hpExp216037, ht := by decide },
  { original := ⟨19297, by norm_num⟩, p := 216061, hp := Block19200.hp216061, r := 52177, t := 68601, hrt := by decide, hc1 := Block19200.hc1216061, hpExp := Block19200.hpExp216061, ht := by decide },
  { original := ⟨19298, by norm_num⟩, p := 216071, hp := Block19200.hp216071, r := 87339, t := 189683, hrt := by decide, hc1 := Block19200.hc1216071, hpExp := Block19200.hpExp216071, ht := by decide },
  { original := ⟨19299, by norm_num⟩, p := 216091, hp := Block19200.hp216091, r := 97463, t := 84752, hrt := by decide, hc1 := Block19200.hc1216091, hpExp := Block19200.hpExp216091, ht := by decide },
  { original := ⟨19300, by norm_num⟩, p := 216119, hp := Block19200.hp216119, r := 37484, t := 178228, hrt := by decide, hc1 := Block19200.hc1216119, hpExp := Block19200.hpExp216119, ht := by decide },
  { original := ⟨19301, by norm_num⟩, p := 216127, hp := Block19200.hp216127, r := 144027, t := 12982, hrt := by decide, hc1 := Block19200.hc1216127, hpExp := Block19200.hpExp216127, ht := by decide },
  { original := ⟨19302, by norm_num⟩, p := 216149, hp := Block19200.hp216149, r := 111715, t := 127589, hrt := by decide, hc1 := Block19200.hc1216149, hpExp := Block19200.hpExp216149, ht := by decide },
  { original := ⟨19303, by norm_num⟩, p := 216173, hp := Block19200.hp216173, r := 159069, t := 26658, hrt := by decide, hc1 := Block19200.hc1216173, hpExp := Block19200.hpExp216173, ht := by decide },
  { original := ⟨19304, by norm_num⟩, p := 216173, hp := Block19200.hp216173, r := 192857, t := 131711, hrt := by decide, hc1 := Block19200.hc1216173, hpExp := Block19200.hpExp216173, ht := by decide },
  { original := ⟨19305, by norm_num⟩, p := 216173, hp := Block19200.hp216173, r := 202778, t := 57804, hrt := by decide, hc1 := Block19200.hc1216173, hpExp := Block19200.hpExp216173, ht := by decide },
  { original := ⟨19306, by norm_num⟩, p := 216179, hp := Block19200.hp216179, r := 26693, t := 56869, hrt := by decide, hc1 := Block19200.hc1216179, hpExp := Block19200.hpExp216179, ht := by decide },
  { original := ⟨19307, by norm_num⟩, p := 216179, hp := Block19200.hp216179, r := 63884, t := 91895, hrt := by decide, hc1 := Block19200.hc1216179, hpExp := Block19200.hpExp216179, ht := by decide },
  { original := ⟨19308, by norm_num⟩, p := 216179, hp := Block19200.hp216179, r := 171415, t := 67415, hrt := by decide, hc1 := Block19200.hc1216179, hpExp := Block19200.hpExp216179, ht := by decide },
  { original := ⟨19309, by norm_num⟩, p := 216211, hp := Block19200.hp216211, r := 6429, t := 163406, hrt := by decide, hc1 := Block19200.hc1216211, hpExp := Block19200.hpExp216211, ht := by decide },
  { original := ⟨19310, by norm_num⟩, p := 216211, hp := Block19200.hp216211, r := 174527, t := 172374, hrt := by decide, hc1 := Block19200.hc1216211, hpExp := Block19200.hpExp216211, ht := by decide },
  { original := ⟨19311, by norm_num⟩, p := 216211, hp := Block19200.hp216211, r := 181868, t := 96642, hrt := by decide, hc1 := Block19200.hc1216211, hpExp := Block19200.hpExp216211, ht := by decide },
  { original := ⟨19312, by norm_num⟩, p := 216217, hp := Block19200.hp216217, r := 190047, t := 109912, hrt := by decide, hc1 := Block19200.hc1216217, hpExp := Block19200.hpExp216217, ht := by decide },
  { original := ⟨19313, by norm_num⟩, p := 216233, hp := Block19200.hp216233, r := 139816, t := 213275, hrt := by decide, hc1 := Block19200.hc1216233, hpExp := Block19200.hpExp216233, ht := by decide },
  { original := ⟨19314, by norm_num⟩, p := 216259, hp := Block19200.hp216259, r := 14624, t := 62875, hrt := by decide, hc1 := Block19200.hc1216259, hpExp := Block19200.hpExp216259, ht := by decide },
  { original := ⟨19315, by norm_num⟩, p := 216263, hp := Block19200.hp216263, r := 31269, t := 147056, hrt := by decide, hc1 := Block19200.hc1216263, hpExp := Block19200.hpExp216263, ht := by decide },
  { original := ⟨19316, by norm_num⟩, p := 216263, hp := Block19200.hp216263, r := 82945, t := 118112, hrt := by decide, hc1 := Block19200.hc1216263, hpExp := Block19200.hpExp216263, ht := by decide },
  { original := ⟨19317, by norm_num⟩, p := 216263, hp := Block19200.hp216263, r := 106262, t := 167358, hrt := by decide, hc1 := Block19200.hc1216263, hpExp := Block19200.hpExp216263, ht := by decide },
  { original := ⟨19318, by norm_num⟩, p := 216329, hp := Block19200.hp216329, r := 114576, t := 78891, hrt := by decide, hc1 := Block19200.hc1216329, hpExp := Block19200.hpExp216329, ht := by decide },
  { original := ⟨19319, by norm_num⟩, p := 216371, hp := Block19200.hp216371, r := 8754, t := 60078, hrt := by decide, hc1 := Block19200.hc1216371, hpExp := Block19200.hpExp216371, ht := by decide },
  { original := ⟨19320, by norm_num⟩, p := 216373, hp := Block19200.hp216373, r := 124429, t := 130821, hrt := by decide, hc1 := Block19200.hc1216373, hpExp := Block19200.hpExp216373, ht := by decide },
  { original := ⟨19321, by norm_num⟩, p := 216379, hp := Block19200.hp216379, r := 43044, t := 169700, hrt := by decide, hc1 := Block19200.hc1216379, hpExp := Block19200.hpExp216379, ht := by decide },
  { original := ⟨19322, by norm_num⟩, p := 216401, hp := Block19200.hp216401, r := 140038, t := 151092, hrt := by decide, hc1 := Block19200.hc1216401, hpExp := Block19200.hpExp216401, ht := by decide },
  { original := ⟨19323, by norm_num⟩, p := 216421, hp := Block19200.hp216421, r := 124792, t := 168051, hrt := by decide, hc1 := Block19200.hc1216421, hpExp := Block19200.hpExp216421, ht := by decide },
  { original := ⟨19324, by norm_num⟩, p := 216431, hp := Block19200.hp216431, r := 12336, t := 182454, hrt := by decide, hc1 := Block19200.hc1216431, hpExp := Block19200.hpExp216431, ht := by decide },
  { original := ⟨19325, by norm_num⟩, p := 216431, hp := Block19200.hp216431, r := 88967, t := 175268, hrt := by decide, hc1 := Block19200.hc1216431, hpExp := Block19200.hpExp216431, ht := by decide },
  { original := ⟨19326, by norm_num⟩, p := 216431, hp := Block19200.hp216431, r := 109929, t := 75140, hrt := by decide, hc1 := Block19200.hc1216431, hpExp := Block19200.hpExp216431, ht := by decide },
  { original := ⟨19327, by norm_num⟩, p := 216451, hp := Block19200.hp216451, r := 66819, t := 79291, hrt := by decide, hc1 := Block19200.hc1216451, hpExp := Block19200.hpExp216451, ht := by decide },
  { original := ⟨19328, by norm_num⟩, p := 216481, hp := Block19200.hp216481, r := 166336, t := 191498, hrt := by decide, hc1 := Block19200.hc1216481, hpExp := Block19200.hpExp216481, ht := by decide },
  { original := ⟨19329, by norm_num⟩, p := 216493, hp := Block19200.hp216493, r := 56312, t := 69611, hrt := by decide, hc1 := Block19200.hc1216493, hpExp := Block19200.hpExp216493, ht := by decide },
  { original := ⟨19330, by norm_num⟩, p := 216509, hp := Block19200.hp216509, r := 147119, t := 97693, hrt := by decide, hc1 := Block19200.hc1216509, hpExp := Block19200.hpExp216509, ht := by decide },
  { original := ⟨19331, by norm_num⟩, p := 216569, hp := Block19200.hp216569, r := 174564, t := 157558, hrt := by decide, hc1 := Block19200.hc1216569, hpExp := Block19200.hpExp216569, ht := by decide },
  { original := ⟨19332, by norm_num⟩, p := 216577, hp := Block19200.hp216577, r := 10346, t := 64298, hrt := by decide, hc1 := Block19200.hc1216577, hpExp := Block19200.hpExp216577, ht := by decide },
  { original := ⟨19333, by norm_num⟩, p := 216607, hp := Block19200.hp216607, r := 17362, t := 103069, hrt := by decide, hc1 := Block19200.hc1216607, hpExp := Block19200.hpExp216607, ht := by decide },
  { original := ⟨19334, by norm_num⟩, p := 216617, hp := Block19200.hp216617, r := 101666, t := 45163, hrt := by decide, hc1 := Block19200.hc1216617, hpExp := Block19200.hpExp216617, ht := by decide },
  { original := ⟨19335, by norm_num⟩, p := 216647, hp := Block19200.hp216647, r := 132296, t := 64619, hrt := by decide, hc1 := Block19200.hc1216647, hpExp := Block19200.hpExp216647, ht := by decide },
  { original := ⟨19336, by norm_num⟩, p := 216649, hp := Block19200.hp216649, r := 154019, t := 198905, hrt := by decide, hc1 := Block19200.hc1216649, hpExp := Block19200.hpExp216649, ht := by decide },
  { original := ⟨19337, by norm_num⟩, p := 216653, hp := Block19200.hp216653, r := 31851, t := 134034, hrt := by decide, hc1 := Block19200.hc1216653, hpExp := Block19200.hpExp216653, ht := by decide },
  { original := ⟨19338, by norm_num⟩, p := 216661, hp := Block19200.hp216661, r := 24878, t := 165257, hrt := by decide, hc1 := Block19200.hc1216661, hpExp := Block19200.hpExp216661, ht := by decide },
  { original := ⟨19339, by norm_num⟩, p := 216661, hp := Block19200.hp216661, r := 55540, t := 51648, hrt := by decide, hc1 := Block19200.hc1216661, hpExp := Block19200.hpExp216661, ht := by decide },
  { original := ⟨19340, by norm_num⟩, p := 216661, hp := Block19200.hp216661, r := 204015, t := 216417, hrt := by decide, hc1 := Block19200.hc1216661, hpExp := Block19200.hpExp216661, ht := by decide },
  { original := ⟨19341, by norm_num⟩, p := 216679, hp := Block19200.hp216679, r := 21604, t := 133839, hrt := by decide, hc1 := Block19200.hc1216679, hpExp := Block19200.hpExp216679, ht := by decide },
  { original := ⟨19342, by norm_num⟩, p := 216703, hp := Block19200.hp216703, r := 193385, t := 33387, hrt := by decide, hc1 := Block19200.hc1216703, hpExp := Block19200.hpExp216703, ht := by decide },
  { original := ⟨19343, by norm_num⟩, p := 216719, hp := Block19200.hp216719, r := 200987, t := 156670, hrt := by decide, hc1 := Block19200.hc1216719, hpExp := Block19200.hpExp216719, ht := by decide },
  { original := ⟨19344, by norm_num⟩, p := 216731, hp := Block19200.hp216731, r := 23369, t := 211226, hrt := by decide, hc1 := Block19200.hc1216731, hpExp := Block19200.hpExp216731, ht := by decide },
  { original := ⟨19345, by norm_num⟩, p := 216731, hp := Block19200.hp216731, r := 87402, t := 53877, hrt := by decide, hc1 := Block19200.hc1216731, hpExp := Block19200.hpExp216731, ht := by decide },
  { original := ⟨19346, by norm_num⟩, p := 216731, hp := Block19200.hp216731, r := 191609, t := 168359, hrt := by decide, hc1 := Block19200.hc1216731, hpExp := Block19200.hpExp216731, ht := by decide },
  { original := ⟨19347, by norm_num⟩, p := 216751, hp := Block19200.hp216751, r := 47599, t := 117721, hrt := by decide, hc1 := Block19200.hc1216751, hpExp := Block19200.hpExp216751, ht := by decide },
  { original := ⟨19348, by norm_num⟩, p := 216751, hp := Block19200.hp216751, r := 49952, t := 103598, hrt := by decide, hc1 := Block19200.hc1216751, hpExp := Block19200.hpExp216751, ht := by decide },
  { original := ⟨19349, by norm_num⟩, p := 216751, hp := Block19200.hp216751, r := 186056, t := 212183, hrt := by decide, hc1 := Block19200.hc1216751, hpExp := Block19200.hpExp216751, ht := by decide },
  { original := ⟨19350, by norm_num⟩, p := 216761, hp := Block19200.hp216761, r := 116295, t := 41270, hrt := by decide, hc1 := Block19200.hc1216761, hpExp := Block19200.hpExp216761, ht := by decide },
  { original := ⟨19351, by norm_num⟩, p := 216779, hp := Block19200.hp216779, r := 25161, t := 55563, hrt := by decide, hc1 := Block19200.hc1216779, hpExp := Block19200.hpExp216779, ht := by decide },
  { original := ⟨19352, by norm_num⟩, p := 216781, hp := Block19200.hp216781, r := 172810, t := 116156, hrt := by decide, hc1 := Block19200.hc1216781, hpExp := Block19200.hpExp216781, ht := by decide },
  { original := ⟨19353, by norm_num⟩, p := 216787, hp := Block19200.hp216787, r := 151186, t := 53942, hrt := by decide, hc1 := Block19200.hc1216787, hpExp := Block19200.hpExp216787, ht := by decide },
  { original := ⟨19354, by norm_num⟩, p := 216791, hp := Block19200.hp216791, r := 185, t := 27737, hrt := by decide, hc1 := Block19200.hc1216791, hpExp := Block19200.hpExp216791, ht := by decide },
  { original := ⟨19355, by norm_num⟩, p := 216803, hp := Block19200.hp216803, r := 184667, t := 170950, hrt := by decide, hc1 := Block19200.hc1216803, hpExp := Block19200.hpExp216803, ht := by decide },
  { original := ⟨19356, by norm_num⟩, p := 216829, hp := Block19200.hp216829, r := 128492, t := 71858, hrt := by decide, hc1 := Block19200.hc1216829, hpExp := Block19200.hpExp216829, ht := by decide },
  { original := ⟨19357, by norm_num⟩, p := 216841, hp := Block19200.hp216841, r := 130080, t := 65672, hrt := by decide, hc1 := Block19200.hc1216841, hpExp := Block19200.hpExp216841, ht := by decide },
  { original := ⟨19358, by norm_num⟩, p := 216859, hp := Block19200.hp216859, r := 171456, t := 139480, hrt := by decide, hc1 := Block19200.hc1216859, hpExp := Block19200.hpExp216859, ht := by decide },
  { original := ⟨19359, by norm_num⟩, p := 216877, hp := Block19200.hp216877, r := 59214, t := 62517, hrt := by decide, hc1 := Block19200.hc1216877, hpExp := Block19200.hpExp216877, ht := by decide },
  { original := ⟨19360, by norm_num⟩, p := 216899, hp := Block19200.hp216899, r := 175245, t := 120096, hrt := by decide, hc1 := Block19200.hc1216899, hpExp := Block19200.hpExp216899, ht := by decide },
  { original := ⟨19361, by norm_num⟩, p := 216901, hp := Block19200.hp216901, r := 50068, t := 95623, hrt := by decide, hc1 := Block19200.hc1216901, hpExp := Block19200.hpExp216901, ht := by decide },
  { original := ⟨19362, by norm_num⟩, p := 216917, hp := Block19200.hp216917, r := 168113, t := 93492, hrt := by decide, hc1 := Block19200.hc1216917, hpExp := Block19200.hpExp216917, ht := by decide },
  { original := ⟨19363, by norm_num⟩, p := 216919, hp := Block19200.hp216919, r := 32098, t := 115153, hrt := by decide, hc1 := Block19200.hc1216919, hpExp := Block19200.hpExp216919, ht := by decide },
  { original := ⟨19364, by norm_num⟩, p := 216947, hp := Block19200.hp216947, r := 63989, t := 15608, hrt := by decide, hc1 := Block19200.hc1216947, hpExp := Block19200.hpExp216947, ht := by decide },
  { original := ⟨19365, by norm_num⟩, p := 216973, hp := Block19200.hp216973, r := 192724, t := 125118, hrt := by decide, hc1 := Block19200.hc1216973, hpExp := Block19200.hpExp216973, ht := by decide },
  { original := ⟨19366, by norm_num⟩, p := 216991, hp := Block19200.hp216991, r := 187007, t := 134216, hrt := by decide, hc1 := Block19200.hc1216991, hpExp := Block19200.hpExp216991, ht := by decide },
  { original := ⟨19367, by norm_num⟩, p := 217001, hp := Block19200.hp217001, r := 215194, t := 122739, hrt := by decide, hc1 := Block19200.hc1217001, hpExp := Block19200.hpExp217001, ht := by decide },
  { original := ⟨19368, by norm_num⟩, p := 217003, hp := Block19200.hp217003, r := 87038, t := 94668, hrt := by decide, hc1 := Block19200.hc1217003, hpExp := Block19200.hpExp217003, ht := by decide },
  { original := ⟨19369, by norm_num⟩, p := 217027, hp := Block19200.hp217027, r := 17321, t := 99741, hrt := by decide, hc1 := Block19200.hc1217027, hpExp := Block19200.hpExp217027, ht := by decide },
  { original := ⟨19370, by norm_num⟩, p := 217033, hp := Block19200.hp217033, r := 42274, t := 49342, hrt := by decide, hc1 := Block19200.hc1217033, hpExp := Block19200.hpExp217033, ht := by decide },
  { original := ⟨19371, by norm_num⟩, p := 217081, hp := Block19200.hp217081, r := 15166, t := 5298, hrt := by decide, hc1 := Block19200.hc1217081, hpExp := Block19200.hpExp217081, ht := by decide },
  { original := ⟨19372, by norm_num⟩, p := 217081, hp := Block19200.hp217081, r := 98600, t := 209807, hrt := by decide, hc1 := Block19200.hc1217081, hpExp := Block19200.hpExp217081, ht := by decide },
  { original := ⟨19373, by norm_num⟩, p := 217081, hp := Block19200.hp217081, r := 187919, t := 1976, hrt := by decide, hc1 := Block19200.hc1217081, hpExp := Block19200.hpExp217081, ht := by decide },
  { original := ⟨19374, by norm_num⟩, p := 217163, hp := Block19200.hp217163, r := 68088, t := 138729, hrt := by decide, hc1 := Block19200.hc1217163, hpExp := Block19200.hpExp217163, ht := by decide },
  { original := ⟨19375, by norm_num⟩, p := 217169, hp := Block19200.hp217169, r := 199045, t := 130771, hrt := by decide, hc1 := Block19200.hc1217169, hpExp := Block19200.hpExp217169, ht := by decide },
  { original := ⟨19376, by norm_num⟩, p := 217201, hp := Block19200.hp217201, r := 125787, t := 11520, hrt := by decide, hc1 := Block19200.hc1217201, hpExp := Block19200.hpExp217201, ht := by decide },
  { original := ⟨19377, by norm_num⟩, p := 217207, hp := Block19200.hp217207, r := 34241, t := 66637, hrt := by decide, hc1 := Block19200.hc1217207, hpExp := Block19200.hpExp217207, ht := by decide },
  { original := ⟨19378, by norm_num⟩, p := 217207, hp := Block19200.hp217207, r := 181484, t := 201686, hrt := by decide, hc1 := Block19200.hc1217207, hpExp := Block19200.hpExp217207, ht := by decide },
  { original := ⟨19379, by norm_num⟩, p := 217207, hp := Block19200.hp217207, r := 207992, t := 166091, hrt := by decide, hc1 := Block19200.hc1217207, hpExp := Block19200.hpExp217207, ht := by decide },
  { original := ⟨19380, by norm_num⟩, p := 217219, hp := Block19200.hp217219, r := 94992, t := 86677, hrt := by decide, hc1 := Block19200.hc1217219, hpExp := Block19200.hpExp217219, ht := by decide },
  { original := ⟨19381, by norm_num⟩, p := 217223, hp := Block19200.hp217223, r := 58644, t := 151005, hrt := by decide, hc1 := Block19200.hc1217223, hpExp := Block19200.hpExp217223, ht := by decide },
  { original := ⟨19382, by norm_num⟩, p := 217229, hp := Block19200.hp217229, r := 120215, t := 17283, hrt := by decide, hc1 := Block19200.hc1217229, hpExp := Block19200.hpExp217229, ht := by decide },
  { original := ⟨19383, by norm_num⟩, p := 217241, hp := Block19200.hp217241, r := 68322, t := 182105, hrt := by decide, hc1 := Block19200.hc1217241, hpExp := Block19200.hpExp217241, ht := by decide },
  { original := ⟨19384, by norm_num⟩, p := 217241, hp := Block19200.hp217241, r := 150724, t := 39911, hrt := by decide, hc1 := Block19200.hc1217241, hpExp := Block19200.hpExp217241, ht := by decide },
  { original := ⟨19385, by norm_num⟩, p := 217241, hp := Block19200.hp217241, r := 181695, t := 212466, hrt := by decide, hc1 := Block19200.hc1217241, hpExp := Block19200.hpExp217241, ht := by decide },
  { original := ⟨19386, by norm_num⟩, p := 217253, hp := Block19200.hp217253, r := 206022, t := 194572, hrt := by decide, hc1 := Block19200.hc1217253, hpExp := Block19200.hpExp217253, ht := by decide },
  { original := ⟨19387, by norm_num⟩, p := 217307, hp := Block19200.hp217307, r := 97582, t := 77819, hrt := by decide, hc1 := Block19200.hc1217307, hpExp := Block19200.hpExp217307, ht := by decide },
  { original := ⟨19388, by norm_num⟩, p := 217313, hp := Block19200.hp217313, r := 126465, t := 192763, hrt := by decide, hc1 := Block19200.hc1217313, hpExp := Block19200.hpExp217313, ht := by decide },
  { original := ⟨19389, by norm_num⟩, p := 217319, hp := Block19200.hp217319, r := 43656, t := 78689, hrt := by decide, hc1 := Block19200.hc1217319, hpExp := Block19200.hpExp217319, ht := by decide },
  { original := ⟨19390, by norm_num⟩, p := 217337, hp := Block19200.hp217337, r := 212357, t := 186900, hrt := by decide, hc1 := Block19200.hc1217337, hpExp := Block19200.hpExp217337, ht := by decide },
  { original := ⟨19391, by norm_num⟩, p := 217339, hp := Block19200.hp217339, r := 134911, t := 173014, hrt := by decide, hc1 := Block19200.hc1217339, hpExp := Block19200.hpExp217339, ht := by decide },
  { original := ⟨19392, by norm_num⟩, p := 217339, hp := Block19200.hp217339, r := 165039, t := 160932, hrt := by decide, hc1 := Block19200.hc1217339, hpExp := Block19200.hpExp217339, ht := by decide },
  { original := ⟨19393, by norm_num⟩, p := 217339, hp := Block19200.hp217339, r := 166569, t := 100732, hrt := by decide, hc1 := Block19200.hc1217339, hpExp := Block19200.hpExp217339, ht := by decide },
  { original := ⟨19394, by norm_num⟩, p := 217351, hp := Block19200.hp217351, r := 29272, t := 50514, hrt := by decide, hc1 := Block19200.hc1217351, hpExp := Block19200.hpExp217351, ht := by decide },
  { original := ⟨19395, by norm_num⟩, p := 217361, hp := Block19200.hp217361, r := 37964, t := 110572, hrt := by decide, hc1 := Block19200.hc1217361, hpExp := Block19200.hpExp217361, ht := by decide },
  { original := ⟨19396, by norm_num⟩, p := 217367, hp := Block19200.hp217367, r := 140942, t := 109263, hrt := by decide, hc1 := Block19200.hc1217367, hpExp := Block19200.hpExp217367, ht := by decide },
  { original := ⟨19397, by norm_num⟩, p := 217369, hp := Block19200.hp217369, r := 21141, t := 186443, hrt := by decide, hc1 := Block19200.hc1217369, hpExp := Block19200.hpExp217369, ht := by decide },
  { original := ⟨19398, by norm_num⟩, p := 217369, hp := Block19200.hp217369, r := 61190, t := 63300, hrt := by decide, hc1 := Block19200.hc1217369, hpExp := Block19200.hpExp217369, ht := by decide },
  { original := ⟨19399, by norm_num⟩, p := 217369, hp := Block19200.hp217369, r := 106591, t := 184995, hrt := by decide, hc1 := Block19200.hc1217369, hpExp := Block19200.hpExp217369, ht := by decide },
  { original := ⟨19400, by norm_num⟩, p := 217397, hp := Block19200.hp217397, r := 150801, t := 2599, hrt := by decide, hc1 := Block19200.hc1217397, hpExp := Block19200.hpExp217397, ht := by decide },
  { original := ⟨19401, by norm_num⟩, p := 217397, hp := Block19200.hp217397, r := 175276, t := 174766, hrt := by decide, hc1 := Block19200.hc1217397, hpExp := Block19200.hpExp217397, ht := by decide },
  { original := ⟨19402, by norm_num⟩, p := 217397, hp := Block19200.hp217397, r := 211318, t := 40032, hrt := by decide, hc1 := Block19200.hc1217397, hpExp := Block19200.hpExp217397, ht := by decide },
  { original := ⟨19403, by norm_num⟩, p := 217409, hp := Block19200.hp217409, r := 116402, t := 18799, hrt := by decide, hc1 := Block19200.hc1217409, hpExp := Block19200.hpExp217409, ht := by decide },
  { original := ⟨19404, by norm_num⟩, p := 217411, hp := Block19200.hp217411, r := 77177, t := 78314, hrt := by decide, hc1 := Block19200.hc1217411, hpExp := Block19200.hpExp217411, ht := by decide },
  { original := ⟨19405, by norm_num⟩, p := 217421, hp := Block19200.hp217421, r := 150490, t := 4144, hrt := by decide, hc1 := Block19200.hc1217421, hpExp := Block19200.hpExp217421, ht := by decide },
  { original := ⟨19406, by norm_num⟩, p := 217429, hp := Block19200.hp217429, r := 118249, t := 104731, hrt := by decide, hc1 := Block19200.hc1217429, hpExp := Block19200.hpExp217429, ht := by decide },
  { original := ⟨19407, by norm_num⟩, p := 217439, hp := Block19200.hp217439, r := 108655, t := 156197, hrt := by decide, hc1 := Block19200.hc1217439, hpExp := Block19200.hpExp217439, ht := by decide },
  { original := ⟨19408, by norm_num⟩, p := 217439, hp := Block19200.hp217439, r := 111709, t := 172741, hrt := by decide, hc1 := Block19200.hc1217439, hpExp := Block19200.hpExp217439, ht := by decide },
  { original := ⟨19409, by norm_num⟩, p := 217439, hp := Block19200.hp217439, r := 165645, t := 105940, hrt := by decide, hc1 := Block19200.hc1217439, hpExp := Block19200.hpExp217439, ht := by decide },
  { original := ⟨19410, by norm_num⟩, p := 217457, hp := Block19200.hp217457, r := 15942, t := 180334, hrt := by decide, hc1 := Block19200.hc1217457, hpExp := Block19200.hpExp217457, ht := by decide },
  { original := ⟨19411, by norm_num⟩, p := 217457, hp := Block19200.hp217457, r := 78105, t := 211066, hrt := by decide, hc1 := Block19200.hc1217457, hpExp := Block19200.hpExp217457, ht := by decide },
  { original := ⟨19412, by norm_num⟩, p := 217457, hp := Block19200.hp217457, r := 94967, t := 43514, hrt := by decide, hc1 := Block19200.hc1217457, hpExp := Block19200.hpExp217457, ht := by decide },
  { original := ⟨19413, by norm_num⟩, p := 217463, hp := Block19200.hp217463, r := 83038, t := 144025, hrt := by decide, hc1 := Block19200.hc1217463, hpExp := Block19200.hpExp217463, ht := by decide },
  { original := ⟨19414, by norm_num⟩, p := 217463, hp := Block19200.hp217463, r := 162545, t := 50850, hrt := by decide, hc1 := Block19200.hc1217463, hpExp := Block19200.hpExp217463, ht := by decide },
  { original := ⟨19415, by norm_num⟩, p := 217463, hp := Block19200.hp217463, r := 167306, t := 22588, hrt := by decide, hc1 := Block19200.hc1217463, hpExp := Block19200.hpExp217463, ht := by decide },
  { original := ⟨19416, by norm_num⟩, p := 217489, hp := Block19200.hp217489, r := 12763, t := 137677, hrt := by decide, hc1 := Block19200.hc1217489, hpExp := Block19200.hpExp217489, ht := by decide },
  { original := ⟨19417, by norm_num⟩, p := 217499, hp := Block19200.hp217499, r := 4744, t := 102084, hrt := by decide, hc1 := Block19200.hc1217499, hpExp := Block19200.hpExp217499, ht := by decide },
  { original := ⟨19418, by norm_num⟩, p := 217517, hp := Block19200.hp217517, r := 139390, t := 76607, hrt := by decide, hc1 := Block19200.hc1217517, hpExp := Block19200.hpExp217517, ht := by decide },
  { original := ⟨19419, by norm_num⟩, p := 217577, hp := Block19200.hp217577, r := 181724, t := 106960, hrt := by decide, hc1 := Block19200.hc1217577, hpExp := Block19200.hpExp217577, ht := by decide },
  { original := ⟨19420, by norm_num⟩, p := 217579, hp := Block19200.hp217579, r := 37179, t := 154039, hrt := by decide, hc1 := Block19200.hc1217579, hpExp := Block19200.hpExp217579, ht := by decide },
  { original := ⟨19421, by norm_num⟩, p := 217579, hp := Block19200.hp217579, r := 85936, t := 85437, hrt := by decide, hc1 := Block19200.hc1217579, hpExp := Block19200.hpExp217579, ht := by decide },
  { original := ⟨19422, by norm_num⟩, p := 217579, hp := Block19200.hp217579, r := 87599, t := 195682, hrt := by decide, hc1 := Block19200.hc1217579, hpExp := Block19200.hpExp217579, ht := by decide },
  { original := ⟨19423, by norm_num⟩, p := 217681, hp := Block19200.hp217681, r := 171668, t := 86263, hrt := by decide, hc1 := Block19200.hc1217681, hpExp := Block19200.hpExp217681, ht := by decide },
  { original := ⟨19424, by norm_num⟩, p := 217697, hp := Block19200.hp217697, r := 176807, t := 158351, hrt := by decide, hc1 := Block19200.hc1217697, hpExp := Block19200.hpExp217697, ht := by decide },
  { original := ⟨19425, by norm_num⟩, p := 217717, hp := Block19200.hp217717, r := 5718, t := 153568, hrt := by decide, hc1 := Block19200.hc1217717, hpExp := Block19200.hpExp217717, ht := by decide },
  { original := ⟨19426, by norm_num⟩, p := 217717, hp := Block19200.hp217717, r := 29303, t := 87741, hrt := by decide, hc1 := Block19200.hc1217717, hpExp := Block19200.hpExp217717, ht := by decide },
  { original := ⟨19427, by norm_num⟩, p := 217717, hp := Block19200.hp217717, r := 146374, t := 194125, hrt := by decide, hc1 := Block19200.hc1217717, hpExp := Block19200.hpExp217717, ht := by decide },
  { original := ⟨19428, by norm_num⟩, p := 217727, hp := Block19200.hp217727, r := 31221, t := 21219, hrt := by decide, hc1 := Block19200.hc1217727, hpExp := Block19200.hpExp217727, ht := by decide },
  { original := ⟨19429, by norm_num⟩, p := 217727, hp := Block19200.hp217727, r := 201537, t := 154438, hrt := by decide, hc1 := Block19200.hc1217727, hpExp := Block19200.hpExp217727, ht := by decide },
  { original := ⟨19430, by norm_num⟩, p := 217727, hp := Block19200.hp217727, r := 215448, t := 42070, hrt := by decide, hc1 := Block19200.hc1217727, hpExp := Block19200.hpExp217727, ht := by decide },
  { original := ⟨19431, by norm_num⟩, p := 217733, hp := Block19200.hp217733, r := 166109, t := 217384, hrt := by decide, hc1 := Block19200.hc1217733, hpExp := Block19200.hpExp217733, ht := by decide },
  { original := ⟨19432, by norm_num⟩, p := 217747, hp := Block19200.hp217747, r := 3186, t := 62717, hrt := by decide, hc1 := Block19200.hc1217747, hpExp := Block19200.hpExp217747, ht := by decide },
  { original := ⟨19433, by norm_num⟩, p := 217771, hp := Block19200.hp217771, r := 59152, t := 123044, hrt := by decide, hc1 := Block19200.hc1217771, hpExp := Block19200.hpExp217771, ht := by decide },
  { original := ⟨19434, by norm_num⟩, p := 217781, hp := Block19200.hp217781, r := 66373, t := 179742, hrt := by decide, hc1 := Block19200.hc1217781, hpExp := Block19200.hpExp217781, ht := by decide },
  { original := ⟨19435, by norm_num⟩, p := 217781, hp := Block19200.hp217781, r := 167617, t := 115341, hrt := by decide, hc1 := Block19200.hc1217781, hpExp := Block19200.hpExp217781, ht := by decide },
  { original := ⟨19436, by norm_num⟩, p := 217781, hp := Block19200.hp217781, r := 184250, t := 140479, hrt := by decide, hc1 := Block19200.hc1217781, hpExp := Block19200.hpExp217781, ht := by decide },
  { original := ⟨19437, by norm_num⟩, p := 217793, hp := Block19200.hp217793, r := 29141, t := 116003, hrt := by decide, hc1 := Block19200.hc1217793, hpExp := Block19200.hpExp217793, ht := by decide },
  { original := ⟨19438, by norm_num⟩, p := 217823, hp := Block19200.hp217823, r := 25375, t := 159433, hrt := by decide, hc1 := Block19200.hc1217823, hpExp := Block19200.hpExp217823, ht := by decide },
  { original := ⟨19439, by norm_num⟩, p := 217829, hp := Block19200.hp217829, r := 58909, t := 66323, hrt := by decide, hc1 := Block19200.hc1217829, hpExp := Block19200.hpExp217829, ht := by decide },
  { original := ⟨19440, by norm_num⟩, p := 217849, hp := Block19200.hp217849, r := 124676, t := 140335, hrt := by decide, hc1 := Block19200.hc1217849, hpExp := Block19200.hpExp217849, ht := by decide },
  { original := ⟨19441, by norm_num⟩, p := 217859, hp := Block19200.hp217859, r := 27888, t := 53335, hrt := by decide, hc1 := Block19200.hc1217859, hpExp := Block19200.hpExp217859, ht := by decide },
  { original := ⟨19442, by norm_num⟩, p := 217859, hp := Block19200.hp217859, r := 117897, t := 15279, hrt := by decide, hc1 := Block19200.hc1217859, hpExp := Block19200.hpExp217859, ht := by decide },
  { original := ⟨19443, by norm_num⟩, p := 217859, hp := Block19200.hp217859, r := 164780, t := 149245, hrt := by decide, hc1 := Block19200.hc1217859, hpExp := Block19200.hpExp217859, ht := by decide },
  { original := ⟨19444, by norm_num⟩, p := 217901, hp := Block19200.hp217901, r := 157312, t := 34088, hrt := by decide, hc1 := Block19200.hc1217901, hpExp := Block19200.hpExp217901, ht := by decide },
  { original := ⟨19445, by norm_num⟩, p := 217907, hp := Block19200.hp217907, r := 180879, t := 77878, hrt := by decide, hc1 := Block19200.hc1217907, hpExp := Block19200.hpExp217907, ht := by decide },
  { original := ⟨19446, by norm_num⟩, p := 217933, hp := Block19200.hp217933, r := 635, t := 93925, hrt := by decide, hc1 := Block19200.hc1217933, hpExp := Block19200.hpExp217933, ht := by decide },
  { original := ⟨19447, by norm_num⟩, p := 217933, hp := Block19200.hp217933, r := 117669, t := 182996, hrt := by decide, hc1 := Block19200.hc1217933, hpExp := Block19200.hpExp217933, ht := by decide },
  { original := ⟨19448, by norm_num⟩, p := 217933, hp := Block19200.hp217933, r := 152369, t := 158945, hrt := by decide, hc1 := Block19200.hc1217933, hpExp := Block19200.hpExp217933, ht := by decide },
  { original := ⟨19449, by norm_num⟩, p := 217969, hp := Block19200.hp217969, r := 101448, t := 176946, hrt := by decide, hc1 := Block19200.hc1217969, hpExp := Block19200.hpExp217969, ht := by decide },
  { original := ⟨19450, by norm_num⟩, p := 217969, hp := Block19200.hp217969, r := 107309, t := 161412, hrt := by decide, hc1 := Block19200.hc1217969, hpExp := Block19200.hpExp217969, ht := by decide },
  { original := ⟨19451, by norm_num⟩, p := 217969, hp := Block19200.hp217969, r := 177417, t := 97580, hrt := by decide, hc1 := Block19200.hc1217969, hpExp := Block19200.hpExp217969, ht := by decide },
  { original := ⟨19452, by norm_num⟩, p := 217979, hp := Block19200.hp217979, r := 2700, t := 94890, hrt := by decide, hc1 := Block19200.hc1217979, hpExp := Block19200.hpExp217979, ht := by decide },
  { original := ⟨19453, by norm_num⟩, p := 217979, hp := Block19200.hp217979, r := 191748, t := 12137, hrt := by decide, hc1 := Block19200.hc1217979, hpExp := Block19200.hpExp217979, ht := by decide },
  { original := ⟨19454, by norm_num⟩, p := 217979, hp := Block19200.hp217979, r := 198805, t := 110952, hrt := by decide, hc1 := Block19200.hc1217979, hpExp := Block19200.hpExp217979, ht := by decide },
  { original := ⟨19455, by norm_num⟩, p := 218003, hp := Block19200.hp218003, r := 30535, t := 211261, hrt := by decide, hc1 := Block19200.hc1218003, hpExp := Block19200.hpExp218003, ht := by decide },
  { original := ⟨19456, by norm_num⟩, p := 218003, hp := Block19200.hp218003, r := 91394, t := 95445, hrt := by decide, hc1 := Block19200.hc1218003, hpExp := Block19200.hpExp218003, ht := by decide },
  { original := ⟨19457, by norm_num⟩, p := 218003, hp := Block19200.hp218003, r := 94428, t := 129300, hrt := by decide, hc1 := Block19200.hc1218003, hpExp := Block19200.hpExp218003, ht := by decide },
  { original := ⟨19458, by norm_num⟩, p := 218021, hp := Block19200.hp218021, r := 155432, t := 100382, hrt := by decide, hc1 := Block19200.hc1218021, hpExp := Block19200.hpExp218021, ht := by decide },
  { original := ⟨19459, by norm_num⟩, p := 218069, hp := Block19200.hp218069, r := 18540, t := 88223, hrt := by decide, hc1 := Block19200.hc1218069, hpExp := Block19200.hpExp218069, ht := by decide },
  { original := ⟨19460, by norm_num⟩, p := 218077, hp := Block19200.hp218077, r := 1874, t := 4131, hrt := by decide, hc1 := Block19200.hc1218077, hpExp := Block19200.hpExp218077, ht := by decide },
  { original := ⟨19461, by norm_num⟩, p := 218077, hp := Block19200.hp218077, r := 11753, t := 173466, hrt := by decide, hc1 := Block19200.hc1218077, hpExp := Block19200.hpExp218077, ht := by decide },
  { original := ⟨19462, by norm_num⟩, p := 218077, hp := Block19200.hp218077, r := 79233, t := 40480, hrt := by decide, hc1 := Block19200.hc1218077, hpExp := Block19200.hpExp218077, ht := by decide },
  { original := ⟨19463, by norm_num⟩, p := 218081, hp := Block19200.hp218081, r := 116777, t := 67543, hrt := by decide, hc1 := Block19200.hc1218081, hpExp := Block19200.hpExp218081, ht := by decide },
  { original := ⟨19464, by norm_num⟩, p := 218087, hp := Block19200.hp218087, r := 60179, t := 154334, hrt := by decide, hc1 := Block19200.hc1218087, hpExp := Block19200.hpExp218087, ht := by decide },
  { original := ⟨19465, by norm_num⟩, p := 218117, hp := Block19200.hp218117, r := 131278, t := 98378, hrt := by decide, hc1 := Block19200.hc1218117, hpExp := Block19200.hpExp218117, ht := by decide },
  { original := ⟨19466, by norm_num⟩, p := 218131, hp := Block19200.hp218131, r := 18628, t := 102867, hrt := by decide, hc1 := Block19200.hc1218131, hpExp := Block19200.hpExp218131, ht := by decide },
  { original := ⟨19467, by norm_num⟩, p := 218131, hp := Block19200.hp218131, r := 123034, t := 35531, hrt := by decide, hc1 := Block19200.hc1218131, hpExp := Block19200.hpExp218131, ht := by decide },
  { original := ⟨19468, by norm_num⟩, p := 218131, hp := Block19200.hp218131, r := 134201, t := 79733, hrt := by decide, hc1 := Block19200.hc1218131, hpExp := Block19200.hpExp218131, ht := by decide },
  { original := ⟨19469, by norm_num⟩, p := 218137, hp := Block19200.hp218137, r := 102591, t := 137576, hrt := by decide, hc1 := Block19200.hc1218137, hpExp := Block19200.hpExp218137, ht := by decide },
  { original := ⟨19470, by norm_num⟩, p := 218143, hp := Block19200.hp218143, r := 120166, t := 102904, hrt := by decide, hc1 := Block19200.hc1218143, hpExp := Block19200.hpExp218143, ht := by decide },
  { original := ⟨19471, by norm_num⟩, p := 218149, hp := Block19200.hp218149, r := 50328, t := 52598, hrt := by decide, hc1 := Block19200.hc1218149, hpExp := Block19200.hpExp218149, ht := by decide },
  { original := ⟨19472, by norm_num⟩, p := 218149, hp := Block19200.hp218149, r := 186745, t := 27486, hrt := by decide, hc1 := Block19200.hc1218149, hpExp := Block19200.hpExp218149, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime19200 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert19200 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert19200_original : CertSeq 19200 cert19200 := by intro i; fin_cases i <;> rfl

theorem cert19200_rawRoot (i : Fin 256) : rawEval (cert19200 i).p (cert19200 i).r = 0 := by
  exact cert_rawRoot (cert19200 i)

@[simp] theorem prime19200_absNorm (i : Fin 256) :
    (prime19200 i).asIdeal.absNorm = (cert19200 i).p := by
  simp [prime19200]

@[simp] theorem prime19200_inertiaDeg (i : Fin 256) :
    (prime19200 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime19200]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert19200_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert19200_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime19200_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime19200_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
