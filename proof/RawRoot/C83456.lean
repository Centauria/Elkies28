import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block83456
theorem hp1069363 : Nat.Prime 1069363 := by norm_num
theorem hc11069363 : (K28Cubic.c1 : ZMod 1069363) ≠ 0 := by decide
theorem hpExp1069363 : ¬ 1069363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1069363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1069379 : Nat.Prime 1069379 := by norm_num
theorem hc11069379 : (K28Cubic.c1 : ZMod 1069379) ≠ 0 := by decide
theorem hpExp1069379 : ¬ 1069379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1069379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1069421 : Nat.Prime 1069421 := by norm_num
theorem hc11069421 : (K28Cubic.c1 : ZMod 1069421) ≠ 0 := by decide
theorem hpExp1069421 : ¬ 1069421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1069421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1069429 : Nat.Prime 1069429 := by norm_num
theorem hc11069429 : (K28Cubic.c1 : ZMod 1069429) ≠ 0 := by decide
theorem hpExp1069429 : ¬ 1069429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1069429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1069441 : Nat.Prime 1069441 := by norm_num
theorem hc11069441 : (K28Cubic.c1 : ZMod 1069441) ≠ 0 := by decide
theorem hpExp1069441 : ¬ 1069441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1069441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1069451 : Nat.Prime 1069451 := by norm_num
theorem hc11069451 : (K28Cubic.c1 : ZMod 1069451) ≠ 0 := by decide
theorem hpExp1069451 : ¬ 1069451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1069451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1069459 : Nat.Prime 1069459 := by norm_num
theorem hc11069459 : (K28Cubic.c1 : ZMod 1069459) ≠ 0 := by decide
theorem hpExp1069459 : ¬ 1069459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1069459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1069463 : Nat.Prime 1069463 := by norm_num
theorem hc11069463 : (K28Cubic.c1 : ZMod 1069463) ≠ 0 := by decide
theorem hpExp1069463 : ¬ 1069463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1069463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1069499 : Nat.Prime 1069499 := by norm_num
theorem hc11069499 : (K28Cubic.c1 : ZMod 1069499) ≠ 0 := by decide
theorem hpExp1069499 : ¬ 1069499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1069499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1069501 : Nat.Prime 1069501 := by norm_num
theorem hc11069501 : (K28Cubic.c1 : ZMod 1069501) ≠ 0 := by decide
theorem hpExp1069501 : ¬ 1069501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1069501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1069507 : Nat.Prime 1069507 := by norm_num
theorem hc11069507 : (K28Cubic.c1 : ZMod 1069507) ≠ 0 := by decide
theorem hpExp1069507 : ¬ 1069507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1069507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1069517 : Nat.Prime 1069517 := by norm_num
theorem hc11069517 : (K28Cubic.c1 : ZMod 1069517) ≠ 0 := by decide
theorem hpExp1069517 : ¬ 1069517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1069517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1069547 : Nat.Prime 1069547 := by norm_num
theorem hc11069547 : (K28Cubic.c1 : ZMod 1069547) ≠ 0 := by decide
theorem hpExp1069547 : ¬ 1069547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1069547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1069553 : Nat.Prime 1069553 := by norm_num
theorem hc11069553 : (K28Cubic.c1 : ZMod 1069553) ≠ 0 := by decide
theorem hpExp1069553 : ¬ 1069553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1069553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1069561 : Nat.Prime 1069561 := by norm_num
theorem hc11069561 : (K28Cubic.c1 : ZMod 1069561) ≠ 0 := by decide
theorem hpExp1069561 : ¬ 1069561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1069561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1069571 : Nat.Prime 1069571 := by norm_num
theorem hc11069571 : (K28Cubic.c1 : ZMod 1069571) ≠ 0 := by decide
theorem hpExp1069571 : ¬ 1069571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1069571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1069573 : Nat.Prime 1069573 := by norm_num
theorem hc11069573 : (K28Cubic.c1 : ZMod 1069573) ≠ 0 := by decide
theorem hpExp1069573 : ¬ 1069573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1069573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1069577 : Nat.Prime 1069577 := by norm_num
theorem hc11069577 : (K28Cubic.c1 : ZMod 1069577) ≠ 0 := by decide
theorem hpExp1069577 : ¬ 1069577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1069577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1069583 : Nat.Prime 1069583 := by norm_num
theorem hc11069583 : (K28Cubic.c1 : ZMod 1069583) ≠ 0 := by decide
theorem hpExp1069583 : ¬ 1069583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1069583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1069591 : Nat.Prime 1069591 := by norm_num
theorem hc11069591 : (K28Cubic.c1 : ZMod 1069591) ≠ 0 := by decide
theorem hpExp1069591 : ¬ 1069591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1069591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1069597 : Nat.Prime 1069597 := by norm_num
theorem hc11069597 : (K28Cubic.c1 : ZMod 1069597) ≠ 0 := by decide
theorem hpExp1069597 : ¬ 1069597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1069597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1069609 : Nat.Prime 1069609 := by norm_num
theorem hc11069609 : (K28Cubic.c1 : ZMod 1069609) ≠ 0 := by decide
theorem hpExp1069609 : ¬ 1069609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1069609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1069639 : Nat.Prime 1069639 := by norm_num
theorem hc11069639 : (K28Cubic.c1 : ZMod 1069639) ≠ 0 := by decide
theorem hpExp1069639 : ¬ 1069639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1069639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1069667 : Nat.Prime 1069667 := by norm_num
theorem hc11069667 : (K28Cubic.c1 : ZMod 1069667) ≠ 0 := by decide
theorem hpExp1069667 : ¬ 1069667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1069667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1069687 : Nat.Prime 1069687 := by norm_num
theorem hc11069687 : (K28Cubic.c1 : ZMod 1069687) ≠ 0 := by decide
theorem hpExp1069687 : ¬ 1069687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1069687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1069697 : Nat.Prime 1069697 := by norm_num
theorem hc11069697 : (K28Cubic.c1 : ZMod 1069697) ≠ 0 := by decide
theorem hpExp1069697 : ¬ 1069697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1069697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1069777 : Nat.Prime 1069777 := by norm_num
theorem hc11069777 : (K28Cubic.c1 : ZMod 1069777) ≠ 0 := by decide
theorem hpExp1069777 : ¬ 1069777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1069777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1069807 : Nat.Prime 1069807 := by norm_num
theorem hc11069807 : (K28Cubic.c1 : ZMod 1069807) ≠ 0 := by decide
theorem hpExp1069807 : ¬ 1069807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1069807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1069811 : Nat.Prime 1069811 := by norm_num
theorem hc11069811 : (K28Cubic.c1 : ZMod 1069811) ≠ 0 := by decide
theorem hpExp1069811 : ¬ 1069811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1069811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1069819 : Nat.Prime 1069819 := by norm_num
theorem hc11069819 : (K28Cubic.c1 : ZMod 1069819) ≠ 0 := by decide
theorem hpExp1069819 : ¬ 1069819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1069819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1069853 : Nat.Prime 1069853 := by norm_num
theorem hc11069853 : (K28Cubic.c1 : ZMod 1069853) ≠ 0 := by decide
theorem hpExp1069853 : ¬ 1069853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1069853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1069921 : Nat.Prime 1069921 := by norm_num
theorem hc11069921 : (K28Cubic.c1 : ZMod 1069921) ≠ 0 := by decide
theorem hpExp1069921 : ¬ 1069921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1069921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1069927 : Nat.Prime 1069927 := by norm_num
theorem hc11069927 : (K28Cubic.c1 : ZMod 1069927) ≠ 0 := by decide
theorem hpExp1069927 : ¬ 1069927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1069927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1069933 : Nat.Prime 1069933 := by norm_num
theorem hc11069933 : (K28Cubic.c1 : ZMod 1069933) ≠ 0 := by decide
theorem hpExp1069933 : ¬ 1069933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1069933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1069949 : Nat.Prime 1069949 := by norm_num
theorem hc11069949 : (K28Cubic.c1 : ZMod 1069949) ≠ 0 := by decide
theorem hpExp1069949 : ¬ 1069949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1069949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1069951 : Nat.Prime 1069951 := by norm_num
theorem hc11069951 : (K28Cubic.c1 : ZMod 1069951) ≠ 0 := by decide
theorem hpExp1069951 : ¬ 1069951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1069951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1069979 : Nat.Prime 1069979 := by norm_num
theorem hc11069979 : (K28Cubic.c1 : ZMod 1069979) ≠ 0 := by decide
theorem hpExp1069979 : ¬ 1069979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1069979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1069987 : Nat.Prime 1069987 := by norm_num
theorem hc11069987 : (K28Cubic.c1 : ZMod 1069987) ≠ 0 := by decide
theorem hpExp1069987 : ¬ 1069987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1069987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1070009 : Nat.Prime 1070009 := by norm_num
theorem hc11070009 : (K28Cubic.c1 : ZMod 1070009) ≠ 0 := by decide
theorem hpExp1070009 : ¬ 1070009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1070009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1070011 : Nat.Prime 1070011 := by norm_num
theorem hc11070011 : (K28Cubic.c1 : ZMod 1070011) ≠ 0 := by decide
theorem hpExp1070011 : ¬ 1070011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1070011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1070021 : Nat.Prime 1070021 := by norm_num
theorem hc11070021 : (K28Cubic.c1 : ZMod 1070021) ≠ 0 := by decide
theorem hpExp1070021 : ¬ 1070021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1070021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1070039 : Nat.Prime 1070039 := by norm_num
theorem hc11070039 : (K28Cubic.c1 : ZMod 1070039) ≠ 0 := by decide
theorem hpExp1070039 : ¬ 1070039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1070039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1070081 : Nat.Prime 1070081 := by norm_num
theorem hc11070081 : (K28Cubic.c1 : ZMod 1070081) ≠ 0 := by decide
theorem hpExp1070081 : ¬ 1070081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1070081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1070093 : Nat.Prime 1070093 := by norm_num
theorem hc11070093 : (K28Cubic.c1 : ZMod 1070093) ≠ 0 := by decide
theorem hpExp1070093 : ¬ 1070093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1070093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1070131 : Nat.Prime 1070131 := by norm_num
theorem hc11070131 : (K28Cubic.c1 : ZMod 1070131) ≠ 0 := by decide
theorem hpExp1070131 : ¬ 1070131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1070131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1070149 : Nat.Prime 1070149 := by norm_num
theorem hc11070149 : (K28Cubic.c1 : ZMod 1070149) ≠ 0 := by decide
theorem hpExp1070149 : ¬ 1070149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1070149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1070189 : Nat.Prime 1070189 := by norm_num
theorem hc11070189 : (K28Cubic.c1 : ZMod 1070189) ≠ 0 := by decide
theorem hpExp1070189 : ¬ 1070189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1070189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1070203 : Nat.Prime 1070203 := by norm_num
theorem hc11070203 : (K28Cubic.c1 : ZMod 1070203) ≠ 0 := by decide
theorem hpExp1070203 : ¬ 1070203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1070203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1070231 : Nat.Prime 1070231 := by norm_num
theorem hc11070231 : (K28Cubic.c1 : ZMod 1070231) ≠ 0 := by decide
theorem hpExp1070231 : ¬ 1070231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1070231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1070233 : Nat.Prime 1070233 := by norm_num
theorem hc11070233 : (K28Cubic.c1 : ZMod 1070233) ≠ 0 := by decide
theorem hpExp1070233 : ¬ 1070233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1070233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1070243 : Nat.Prime 1070243 := by norm_num
theorem hc11070243 : (K28Cubic.c1 : ZMod 1070243) ≠ 0 := by decide
theorem hpExp1070243 : ¬ 1070243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1070243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1070257 : Nat.Prime 1070257 := by norm_num
theorem hc11070257 : (K28Cubic.c1 : ZMod 1070257) ≠ 0 := by decide
theorem hpExp1070257 : ¬ 1070257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1070257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1070287 : Nat.Prime 1070287 := by norm_num
theorem hc11070287 : (K28Cubic.c1 : ZMod 1070287) ≠ 0 := by decide
theorem hpExp1070287 : ¬ 1070287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1070287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1070309 : Nat.Prime 1070309 := by norm_num
theorem hc11070309 : (K28Cubic.c1 : ZMod 1070309) ≠ 0 := by decide
theorem hpExp1070309 : ¬ 1070309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1070309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1070323 : Nat.Prime 1070323 := by norm_num
theorem hc11070323 : (K28Cubic.c1 : ZMod 1070323) ≠ 0 := by decide
theorem hpExp1070323 : ¬ 1070323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1070323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1070339 : Nat.Prime 1070339 := by norm_num
theorem hc11070339 : (K28Cubic.c1 : ZMod 1070339) ≠ 0 := by decide
theorem hpExp1070339 : ¬ 1070339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1070339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1070341 : Nat.Prime 1070341 := by norm_num
theorem hc11070341 : (K28Cubic.c1 : ZMod 1070341) ≠ 0 := by decide
theorem hpExp1070341 : ¬ 1070341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1070341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1070357 : Nat.Prime 1070357 := by norm_num
theorem hc11070357 : (K28Cubic.c1 : ZMod 1070357) ≠ 0 := by decide
theorem hpExp1070357 : ¬ 1070357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1070357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1070369 : Nat.Prime 1070369 := by norm_num
theorem hc11070369 : (K28Cubic.c1 : ZMod 1070369) ≠ 0 := by decide
theorem hpExp1070369 : ¬ 1070369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1070369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1070411 : Nat.Prime 1070411 := by norm_num
theorem hc11070411 : (K28Cubic.c1 : ZMod 1070411) ≠ 0 := by decide
theorem hpExp1070411 : ¬ 1070411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1070411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1070417 : Nat.Prime 1070417 := by norm_num
theorem hc11070417 : (K28Cubic.c1 : ZMod 1070417) ≠ 0 := by decide
theorem hpExp1070417 : ¬ 1070417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1070417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1070423 : Nat.Prime 1070423 := by norm_num
theorem hc11070423 : (K28Cubic.c1 : ZMod 1070423) ≠ 0 := by decide
theorem hpExp1070423 : ¬ 1070423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1070423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1070431 : Nat.Prime 1070431 := by norm_num
theorem hc11070431 : (K28Cubic.c1 : ZMod 1070431) ≠ 0 := by decide
theorem hpExp1070431 : ¬ 1070431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1070431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1070471 : Nat.Prime 1070471 := by norm_num
theorem hc11070471 : (K28Cubic.c1 : ZMod 1070471) ≠ 0 := by decide
theorem hpExp1070471 : ¬ 1070471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1070471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1070491 : Nat.Prime 1070491 := by norm_num
theorem hc11070491 : (K28Cubic.c1 : ZMod 1070491) ≠ 0 := by decide
theorem hpExp1070491 : ¬ 1070491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1070491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1070497 : Nat.Prime 1070497 := by norm_num
theorem hc11070497 : (K28Cubic.c1 : ZMod 1070497) ≠ 0 := by decide
theorem hpExp1070497 : ¬ 1070497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1070497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1070501 : Nat.Prime 1070501 := by norm_num
theorem hc11070501 : (K28Cubic.c1 : ZMod 1070501) ≠ 0 := by decide
theorem hpExp1070501 : ¬ 1070501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1070501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1070513 : Nat.Prime 1070513 := by norm_num
theorem hc11070513 : (K28Cubic.c1 : ZMod 1070513) ≠ 0 := by decide
theorem hpExp1070513 : ¬ 1070513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1070513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1070533 : Nat.Prime 1070533 := by norm_num
theorem hc11070533 : (K28Cubic.c1 : ZMod 1070533) ≠ 0 := by decide
theorem hpExp1070533 : ¬ 1070533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1070533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1070543 : Nat.Prime 1070543 := by norm_num
theorem hc11070543 : (K28Cubic.c1 : ZMod 1070543) ≠ 0 := by decide
theorem hpExp1070543 : ¬ 1070543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1070543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1070557 : Nat.Prime 1070557 := by norm_num
theorem hc11070557 : (K28Cubic.c1 : ZMod 1070557) ≠ 0 := by decide
theorem hpExp1070557 : ¬ 1070557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1070557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1070561 : Nat.Prime 1070561 := by norm_num
theorem hc11070561 : (K28Cubic.c1 : ZMod 1070561) ≠ 0 := by decide
theorem hpExp1070561 : ¬ 1070561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1070561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1070579 : Nat.Prime 1070579 := by norm_num
theorem hc11070579 : (K28Cubic.c1 : ZMod 1070579) ≠ 0 := by decide
theorem hpExp1070579 : ¬ 1070579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1070579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1070621 : Nat.Prime 1070621 := by norm_num
theorem hc11070621 : (K28Cubic.c1 : ZMod 1070621) ≠ 0 := by decide
theorem hpExp1070621 : ¬ 1070621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1070621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1070659 : Nat.Prime 1070659 := by norm_num
theorem hc11070659 : (K28Cubic.c1 : ZMod 1070659) ≠ 0 := by decide
theorem hpExp1070659 : ¬ 1070659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1070659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1070683 : Nat.Prime 1070683 := by norm_num
theorem hc11070683 : (K28Cubic.c1 : ZMod 1070683) ≠ 0 := by decide
theorem hpExp1070683 : ¬ 1070683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1070683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1070689 : Nat.Prime 1070689 := by norm_num
theorem hc11070689 : (K28Cubic.c1 : ZMod 1070689) ≠ 0 := by decide
theorem hpExp1070689 : ¬ 1070689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1070689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1070753 : Nat.Prime 1070753 := by norm_num
theorem hc11070753 : (K28Cubic.c1 : ZMod 1070753) ≠ 0 := by decide
theorem hpExp1070753 : ¬ 1070753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1070753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1070761 : Nat.Prime 1070761 := by norm_num
theorem hc11070761 : (K28Cubic.c1 : ZMod 1070761) ≠ 0 := by decide
theorem hpExp1070761 : ¬ 1070761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1070761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1070777 : Nat.Prime 1070777 := by norm_num
theorem hc11070777 : (K28Cubic.c1 : ZMod 1070777) ≠ 0 := by decide
theorem hpExp1070777 : ¬ 1070777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1070777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1070789 : Nat.Prime 1070789 := by norm_num
theorem hc11070789 : (K28Cubic.c1 : ZMod 1070789) ≠ 0 := by decide
theorem hpExp1070789 : ¬ 1070789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1070789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1070827 : Nat.Prime 1070827 := by norm_num
theorem hc11070827 : (K28Cubic.c1 : ZMod 1070827) ≠ 0 := by decide
theorem hpExp1070827 : ¬ 1070827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1070827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1070843 : Nat.Prime 1070843 := by norm_num
theorem hc11070843 : (K28Cubic.c1 : ZMod 1070843) ≠ 0 := by decide
theorem hpExp1070843 : ¬ 1070843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1070843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1070851 : Nat.Prime 1070851 := by norm_num
theorem hc11070851 : (K28Cubic.c1 : ZMod 1070851) ≠ 0 := by decide
theorem hpExp1070851 : ¬ 1070851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1070851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1070869 : Nat.Prime 1070869 := by norm_num
theorem hc11070869 : (K28Cubic.c1 : ZMod 1070869) ≠ 0 := by decide
theorem hpExp1070869 : ¬ 1070869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1070869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1070873 : Nat.Prime 1070873 := by norm_num
theorem hc11070873 : (K28Cubic.c1 : ZMod 1070873) ≠ 0 := by decide
theorem hpExp1070873 : ¬ 1070873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1070873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1070933 : Nat.Prime 1070933 := by norm_num
theorem hc11070933 : (K28Cubic.c1 : ZMod 1070933) ≠ 0 := by decide
theorem hpExp1070933 : ¬ 1070933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1070933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1070947 : Nat.Prime 1070947 := by norm_num
theorem hc11070947 : (K28Cubic.c1 : ZMod 1070947) ≠ 0 := by decide
theorem hpExp1070947 : ¬ 1070947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1070947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1071023 : Nat.Prime 1071023 := by norm_num
theorem hc11071023 : (K28Cubic.c1 : ZMod 1071023) ≠ 0 := by decide
theorem hpExp1071023 : ¬ 1071023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1071023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1071053 : Nat.Prime 1071053 := by norm_num
theorem hc11071053 : (K28Cubic.c1 : ZMod 1071053) ≠ 0 := by decide
theorem hpExp1071053 : ¬ 1071053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1071053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1071061 : Nat.Prime 1071061 := by norm_num
theorem hc11071061 : (K28Cubic.c1 : ZMod 1071061) ≠ 0 := by decide
theorem hpExp1071061 : ¬ 1071061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1071061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1071067 : Nat.Prime 1071067 := by norm_num
theorem hc11071067 : (K28Cubic.c1 : ZMod 1071067) ≠ 0 := by decide
theorem hpExp1071067 : ¬ 1071067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1071067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1071121 : Nat.Prime 1071121 := by norm_num
theorem hc11071121 : (K28Cubic.c1 : ZMod 1071121) ≠ 0 := by decide
theorem hpExp1071121 : ¬ 1071121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1071121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1071139 : Nat.Prime 1071139 := by norm_num
theorem hc11071139 : (K28Cubic.c1 : ZMod 1071139) ≠ 0 := by decide
theorem hpExp1071139 : ¬ 1071139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1071139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1071149 : Nat.Prime 1071149 := by norm_num
theorem hc11071149 : (K28Cubic.c1 : ZMod 1071149) ≠ 0 := by decide
theorem hpExp1071149 : ¬ 1071149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1071149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1071151 : Nat.Prime 1071151 := by norm_num
theorem hc11071151 : (K28Cubic.c1 : ZMod 1071151) ≠ 0 := by decide
theorem hpExp1071151 : ¬ 1071151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1071151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1071157 : Nat.Prime 1071157 := by norm_num
theorem hc11071157 : (K28Cubic.c1 : ZMod 1071157) ≠ 0 := by decide
theorem hpExp1071157 : ¬ 1071157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1071157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1071181 : Nat.Prime 1071181 := by norm_num
theorem hc11071181 : (K28Cubic.c1 : ZMod 1071181) ≠ 0 := by decide
theorem hpExp1071181 : ¬ 1071181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1071181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1071193 : Nat.Prime 1071193 := by norm_num
theorem hc11071193 : (K28Cubic.c1 : ZMod 1071193) ≠ 0 := by decide
theorem hpExp1071193 : ¬ 1071193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1071193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1071197 : Nat.Prime 1071197 := by norm_num
theorem hc11071197 : (K28Cubic.c1 : ZMod 1071197) ≠ 0 := by decide
theorem hpExp1071197 : ¬ 1071197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1071197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1071229 : Nat.Prime 1071229 := by norm_num
theorem hc11071229 : (K28Cubic.c1 : ZMod 1071229) ≠ 0 := by decide
theorem hpExp1071229 : ¬ 1071229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1071229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1071283 : Nat.Prime 1071283 := by norm_num
theorem hc11071283 : (K28Cubic.c1 : ZMod 1071283) ≠ 0 := by decide
theorem hpExp1071283 : ¬ 1071283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1071283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1071311 : Nat.Prime 1071311 := by norm_num
theorem hc11071311 : (K28Cubic.c1 : ZMod 1071311) ≠ 0 := by decide
theorem hpExp1071311 : ¬ 1071311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1071311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1071313 : Nat.Prime 1071313 := by norm_num
theorem hc11071313 : (K28Cubic.c1 : ZMod 1071313) ≠ 0 := by decide
theorem hpExp1071313 : ¬ 1071313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1071313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1071337 : Nat.Prime 1071337 := by norm_num
theorem hc11071337 : (K28Cubic.c1 : ZMod 1071337) ≠ 0 := by decide
theorem hpExp1071337 : ¬ 1071337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1071337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1071349 : Nat.Prime 1071349 := by norm_num
theorem hc11071349 : (K28Cubic.c1 : ZMod 1071349) ≠ 0 := by decide
theorem hpExp1071349 : ¬ 1071349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1071349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1071359 : Nat.Prime 1071359 := by norm_num
theorem hc11071359 : (K28Cubic.c1 : ZMod 1071359) ≠ 0 := by decide
theorem hpExp1071359 : ¬ 1071359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1071359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1071373 : Nat.Prime 1071373 := by norm_num
theorem hc11071373 : (K28Cubic.c1 : ZMod 1071373) ≠ 0 := by decide
theorem hpExp1071373 : ¬ 1071373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1071373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1071377 : Nat.Prime 1071377 := by norm_num
theorem hc11071377 : (K28Cubic.c1 : ZMod 1071377) ≠ 0 := by decide
theorem hpExp1071377 : ¬ 1071377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1071377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1071401 : Nat.Prime 1071401 := by norm_num
theorem hc11071401 : (K28Cubic.c1 : ZMod 1071401) ≠ 0 := by decide
theorem hpExp1071401 : ¬ 1071401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1071401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1071407 : Nat.Prime 1071407 := by norm_num
theorem hc11071407 : (K28Cubic.c1 : ZMod 1071407) ≠ 0 := by decide
theorem hpExp1071407 : ¬ 1071407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1071407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1071419 : Nat.Prime 1071419 := by norm_num
theorem hc11071419 : (K28Cubic.c1 : ZMod 1071419) ≠ 0 := by decide
theorem hpExp1071419 : ¬ 1071419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1071419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1071443 : Nat.Prime 1071443 := by norm_num
theorem hc11071443 : (K28Cubic.c1 : ZMod 1071443) ≠ 0 := by decide
theorem hpExp1071443 : ¬ 1071443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1071443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1071451 : Nat.Prime 1071451 := by norm_num
theorem hc11071451 : (K28Cubic.c1 : ZMod 1071451) ≠ 0 := by decide
theorem hpExp1071451 : ¬ 1071451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1071451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1071479 : Nat.Prime 1071479 := by norm_num
theorem hc11071479 : (K28Cubic.c1 : ZMod 1071479) ≠ 0 := by decide
theorem hpExp1071479 : ¬ 1071479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1071479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1071487 : Nat.Prime 1071487 := by norm_num
theorem hc11071487 : (K28Cubic.c1 : ZMod 1071487) ≠ 0 := by decide
theorem hpExp1071487 : ¬ 1071487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1071487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1071529 : Nat.Prime 1071529 := by norm_num
theorem hc11071529 : (K28Cubic.c1 : ZMod 1071529) ≠ 0 := by decide
theorem hpExp1071529 : ¬ 1071529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1071529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1071533 : Nat.Prime 1071533 := by norm_num
theorem hc11071533 : (K28Cubic.c1 : ZMod 1071533) ≠ 0 := by decide
theorem hpExp1071533 : ¬ 1071533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1071533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1071571 : Nat.Prime 1071571 := by norm_num
theorem hc11071571 : (K28Cubic.c1 : ZMod 1071571) ≠ 0 := by decide
theorem hpExp1071571 : ¬ 1071571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1071571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1071589 : Nat.Prime 1071589 := by norm_num
theorem hc11071589 : (K28Cubic.c1 : ZMod 1071589) ≠ 0 := by decide
theorem hpExp1071589 : ¬ 1071589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1071589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1071601 : Nat.Prime 1071601 := by norm_num
theorem hc11071601 : (K28Cubic.c1 : ZMod 1071601) ≠ 0 := by decide
theorem hpExp1071601 : ¬ 1071601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1071601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1071643 : Nat.Prime 1071643 := by norm_num
theorem hc11071643 : (K28Cubic.c1 : ZMod 1071643) ≠ 0 := by decide
theorem hpExp1071643 : ¬ 1071643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1071643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1071659 : Nat.Prime 1071659 := by norm_num
theorem hc11071659 : (K28Cubic.c1 : ZMod 1071659) ≠ 0 := by decide
theorem hpExp1071659 : ¬ 1071659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1071659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1071661 : Nat.Prime 1071661 := by norm_num
theorem hc11071661 : (K28Cubic.c1 : ZMod 1071661) ≠ 0 := by decide
theorem hpExp1071661 : ¬ 1071661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1071661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1071671 : Nat.Prime 1071671 := by norm_num
theorem hc11071671 : (K28Cubic.c1 : ZMod 1071671) ≠ 0 := by decide
theorem hpExp1071671 : ¬ 1071671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1071671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1071739 : Nat.Prime 1071739 := by norm_num
theorem hc11071739 : (K28Cubic.c1 : ZMod 1071739) ≠ 0 := by decide
theorem hpExp1071739 : ¬ 1071739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1071739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1071743 : Nat.Prime 1071743 := by norm_num
theorem hc11071743 : (K28Cubic.c1 : ZMod 1071743) ≠ 0 := by decide
theorem hpExp1071743 : ¬ 1071743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1071743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1071761 : Nat.Prime 1071761 := by norm_num
theorem hc11071761 : (K28Cubic.c1 : ZMod 1071761) ≠ 0 := by decide
theorem hpExp1071761 : ¬ 1071761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1071761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1071773 : Nat.Prime 1071773 := by norm_num
theorem hc11071773 : (K28Cubic.c1 : ZMod 1071773) ≠ 0 := by decide
theorem hpExp1071773 : ¬ 1071773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1071773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1071817 : Nat.Prime 1071817 := by norm_num
theorem hc11071817 : (K28Cubic.c1 : ZMod 1071817) ≠ 0 := by decide
theorem hpExp1071817 : ¬ 1071817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1071817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1071821 : Nat.Prime 1071821 := by norm_num
theorem hc11071821 : (K28Cubic.c1 : ZMod 1071821) ≠ 0 := by decide
theorem hpExp1071821 : ¬ 1071821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1071821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1071841 : Nat.Prime 1071841 := by norm_num
theorem hc11071841 : (K28Cubic.c1 : ZMod 1071841) ≠ 0 := by decide
theorem hpExp1071841 : ¬ 1071841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1071841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1071871 : Nat.Prime 1071871 := by norm_num
theorem hc11071871 : (K28Cubic.c1 : ZMod 1071871) ≠ 0 := by decide
theorem hpExp1071871 : ¬ 1071871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1071871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1071899 : Nat.Prime 1071899 := by norm_num
theorem hc11071899 : (K28Cubic.c1 : ZMod 1071899) ≠ 0 := by decide
theorem hpExp1071899 : ¬ 1071899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1071899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1071907 : Nat.Prime 1071907 := by norm_num
theorem hc11071907 : (K28Cubic.c1 : ZMod 1071907) ≠ 0 := by decide
theorem hpExp1071907 : ¬ 1071907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1071907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1071911 : Nat.Prime 1071911 := by norm_num
theorem hc11071911 : (K28Cubic.c1 : ZMod 1071911) ≠ 0 := by decide
theorem hpExp1071911 : ¬ 1071911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1071911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1071943 : Nat.Prime 1071943 := by norm_num
theorem hc11071943 : (K28Cubic.c1 : ZMod 1071943) ≠ 0 := by decide
theorem hpExp1071943 : ¬ 1071943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1071943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1071977 : Nat.Prime 1071977 := by norm_num
theorem hc11071977 : (K28Cubic.c1 : ZMod 1071977) ≠ 0 := by decide
theorem hpExp1071977 : ¬ 1071977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1071977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1071979 : Nat.Prime 1071979 := by norm_num
theorem hc11071979 : (K28Cubic.c1 : ZMod 1071979) ≠ 0 := by decide
theorem hpExp1071979 : ¬ 1071979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1071979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1071991 : Nat.Prime 1071991 := by norm_num
theorem hc11071991 : (K28Cubic.c1 : ZMod 1071991) ≠ 0 := by decide
theorem hpExp1071991 : ¬ 1071991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1071991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1072009 : Nat.Prime 1072009 := by norm_num
theorem hc11072009 : (K28Cubic.c1 : ZMod 1072009) ≠ 0 := by decide
theorem hpExp1072009 : ¬ 1072009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1072009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1072039 : Nat.Prime 1072039 := by norm_num
theorem hc11072039 : (K28Cubic.c1 : ZMod 1072039) ≠ 0 := by decide
theorem hpExp1072039 : ¬ 1072039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1072039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1072103 : Nat.Prime 1072103 := by norm_num
theorem hc11072103 : (K28Cubic.c1 : ZMod 1072103) ≠ 0 := by decide
theorem hpExp1072103 : ¬ 1072103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1072103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1072133 : Nat.Prime 1072133 := by norm_num
theorem hc11072133 : (K28Cubic.c1 : ZMod 1072133) ≠ 0 := by decide
theorem hpExp1072133 : ¬ 1072133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1072133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1072163 : Nat.Prime 1072163 := by norm_num
theorem hc11072163 : (K28Cubic.c1 : ZMod 1072163) ≠ 0 := by decide
theorem hpExp1072163 : ¬ 1072163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1072163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1072187 : Nat.Prime 1072187 := by norm_num
theorem hc11072187 : (K28Cubic.c1 : ZMod 1072187) ≠ 0 := by decide
theorem hpExp1072187 : ¬ 1072187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1072187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1072199 : Nat.Prime 1072199 := by norm_num
theorem hc11072199 : (K28Cubic.c1 : ZMod 1072199) ≠ 0 := by decide
theorem hpExp1072199 : ¬ 1072199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1072199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1072213 : Nat.Prime 1072213 := by norm_num
theorem hc11072213 : (K28Cubic.c1 : ZMod 1072213) ≠ 0 := by decide
theorem hpExp1072213 : ¬ 1072213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1072213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1072229 : Nat.Prime 1072229 := by norm_num
theorem hc11072229 : (K28Cubic.c1 : ZMod 1072229) ≠ 0 := by decide
theorem hpExp1072229 : ¬ 1072229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1072229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1072327 : Nat.Prime 1072327 := by norm_num
theorem hc11072327 : (K28Cubic.c1 : ZMod 1072327) ≠ 0 := by decide
theorem hpExp1072327 : ¬ 1072327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1072327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1072339 : Nat.Prime 1072339 := by norm_num
theorem hc11072339 : (K28Cubic.c1 : ZMod 1072339) ≠ 0 := by decide
theorem hpExp1072339 : ¬ 1072339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1072339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1072363 : Nat.Prime 1072363 := by norm_num
theorem hc11072363 : (K28Cubic.c1 : ZMod 1072363) ≠ 0 := by decide
theorem hpExp1072363 : ¬ 1072363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1072363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1072367 : Nat.Prime 1072367 := by norm_num
theorem hc11072367 : (K28Cubic.c1 : ZMod 1072367) ≠ 0 := by decide
theorem hpExp1072367 : ¬ 1072367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1072367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1072373 : Nat.Prime 1072373 := by norm_num
theorem hc11072373 : (K28Cubic.c1 : ZMod 1072373) ≠ 0 := by decide
theorem hpExp1072373 : ¬ 1072373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1072373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1072429 : Nat.Prime 1072429 := by norm_num
theorem hc11072429 : (K28Cubic.c1 : ZMod 1072429) ≠ 0 := by decide
theorem hpExp1072429 : ¬ 1072429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1072429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1072457 : Nat.Prime 1072457 := by norm_num
theorem hc11072457 : (K28Cubic.c1 : ZMod 1072457) ≠ 0 := by decide
theorem hpExp1072457 : ¬ 1072457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1072457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1072459 : Nat.Prime 1072459 := by norm_num
theorem hc11072459 : (K28Cubic.c1 : ZMod 1072459) ≠ 0 := by decide
theorem hpExp1072459 : ¬ 1072459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1072459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1072471 : Nat.Prime 1072471 := by norm_num
theorem hc11072471 : (K28Cubic.c1 : ZMod 1072471) ≠ 0 := by decide
theorem hpExp1072471 : ¬ 1072471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1072471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1072517 : Nat.Prime 1072517 := by norm_num
theorem hc11072517 : (K28Cubic.c1 : ZMod 1072517) ≠ 0 := by decide
theorem hpExp1072517 : ¬ 1072517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1072517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1072613 : Nat.Prime 1072613 := by norm_num
theorem hc11072613 : (K28Cubic.c1 : ZMod 1072613) ≠ 0 := by decide
theorem hpExp1072613 : ¬ 1072613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1072613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1072627 : Nat.Prime 1072627 := by norm_num
theorem hc11072627 : (K28Cubic.c1 : ZMod 1072627) ≠ 0 := by decide
theorem hpExp1072627 : ¬ 1072627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1072627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1072633 : Nat.Prime 1072633 := by norm_num
theorem hc11072633 : (K28Cubic.c1 : ZMod 1072633) ≠ 0 := by decide
theorem hpExp1072633 : ¬ 1072633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1072633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1072637 : Nat.Prime 1072637 := by norm_num
theorem hc11072637 : (K28Cubic.c1 : ZMod 1072637) ≠ 0 := by decide
theorem hpExp1072637 : ¬ 1072637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1072637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1072657 : Nat.Prime 1072657 := by norm_num
theorem hc11072657 : (K28Cubic.c1 : ZMod 1072657) ≠ 0 := by decide
theorem hpExp1072657 : ¬ 1072657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1072657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1072711 : Nat.Prime 1072711 := by norm_num
theorem hc11072711 : (K28Cubic.c1 : ZMod 1072711) ≠ 0 := by decide
theorem hpExp1072711 : ¬ 1072711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1072711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1072733 : Nat.Prime 1072733 := by norm_num
theorem hc11072733 : (K28Cubic.c1 : ZMod 1072733) ≠ 0 := by decide
theorem hpExp1072733 : ¬ 1072733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1072733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1072763 : Nat.Prime 1072763 := by norm_num
theorem hc11072763 : (K28Cubic.c1 : ZMod 1072763) ≠ 0 := by decide
theorem hpExp1072763 : ¬ 1072763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1072763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1072793 : Nat.Prime 1072793 := by norm_num
theorem hc11072793 : (K28Cubic.c1 : ZMod 1072793) ≠ 0 := by decide
theorem hpExp1072793 : ¬ 1072793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1072793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1072811 : Nat.Prime 1072811 := by norm_num
theorem hc11072811 : (K28Cubic.c1 : ZMod 1072811) ≠ 0 := by decide
theorem hpExp1072811 : ¬ 1072811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1072811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1072823 : Nat.Prime 1072823 := by norm_num
theorem hc11072823 : (K28Cubic.c1 : ZMod 1072823) ≠ 0 := by decide
theorem hpExp1072823 : ¬ 1072823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1072823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1072829 : Nat.Prime 1072829 := by norm_num
theorem hc11072829 : (K28Cubic.c1 : ZMod 1072829) ≠ 0 := by decide
theorem hpExp1072829 : ¬ 1072829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1072829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1072831 : Nat.Prime 1072831 := by norm_num
theorem hc11072831 : (K28Cubic.c1 : ZMod 1072831) ≠ 0 := by decide
theorem hpExp1072831 : ¬ 1072831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1072831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1072849 : Nat.Prime 1072849 := by norm_num
theorem hc11072849 : (K28Cubic.c1 : ZMod 1072849) ≠ 0 := by decide
theorem hpExp1072849 : ¬ 1072849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1072849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1072859 : Nat.Prime 1072859 := by norm_num
theorem hc11072859 : (K28Cubic.c1 : ZMod 1072859) ≠ 0 := by decide
theorem hpExp1072859 : ¬ 1072859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1072859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1072867 : Nat.Prime 1072867 := by norm_num
theorem hc11072867 : (K28Cubic.c1 : ZMod 1072867) ≠ 0 := by decide
theorem hpExp1072867 : ¬ 1072867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1072867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1072937 : Nat.Prime 1072937 := by norm_num
theorem hc11072937 : (K28Cubic.c1 : ZMod 1072937) ≠ 0 := by decide
theorem hpExp1072937 : ¬ 1072937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1072937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1072957 : Nat.Prime 1072957 := by norm_num
theorem hc11072957 : (K28Cubic.c1 : ZMod 1072957) ≠ 0 := by decide
theorem hpExp1072957 : ¬ 1072957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1072957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1072961 : Nat.Prime 1072961 := by norm_num
theorem hc11072961 : (K28Cubic.c1 : ZMod 1072961) ≠ 0 := by decide
theorem hpExp1072961 : ¬ 1072961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1072961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1072969 : Nat.Prime 1072969 := by norm_num
theorem hc11072969 : (K28Cubic.c1 : ZMod 1072969) ≠ 0 := by decide
theorem hpExp1072969 : ¬ 1072969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1072969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1072991 : Nat.Prime 1072991 := by norm_num
theorem hc11072991 : (K28Cubic.c1 : ZMod 1072991) ≠ 0 := by decide
theorem hpExp1072991 : ¬ 1072991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1072991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1072997 : Nat.Prime 1072997 := by norm_num
theorem hc11072997 : (K28Cubic.c1 : ZMod 1072997) ≠ 0 := by decide
theorem hpExp1072997 : ¬ 1072997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1072997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1073077 : Nat.Prime 1073077 := by norm_num
theorem hc11073077 : (K28Cubic.c1 : ZMod 1073077) ≠ 0 := by decide
theorem hpExp1073077 : ¬ 1073077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1073077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1073089 : Nat.Prime 1073089 := by norm_num
theorem hc11073089 : (K28Cubic.c1 : ZMod 1073089) ≠ 0 := by decide
theorem hpExp1073089 : ¬ 1073089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1073089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1073131 : Nat.Prime 1073131 := by norm_num
theorem hc11073131 : (K28Cubic.c1 : ZMod 1073131) ≠ 0 := by decide
theorem hpExp1073131 : ¬ 1073131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1073131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block83456

/-- Raw-root certificates 83456 through 83711; original columns are stored explicitly. -/
def cert83456 : Fin 256 → RootCert := ![
  { original := ⟨83473, by norm_num⟩, p := 1069363, hp := Block83456.hp1069363, r := 340247, t := 854924, hrt := by decide, hc1 := Block83456.hc11069363, hpExp := Block83456.hpExp1069363, ht := by decide },
  { original := ⟨83474, by norm_num⟩, p := 1069379, hp := Block83456.hp1069379, r := 99644, t := 763390, hrt := by decide, hc1 := Block83456.hc11069379, hpExp := Block83456.hpExp1069379, ht := by decide },
  { original := ⟨83475, by norm_num⟩, p := 1069379, hp := Block83456.hp1069379, r := 377668, t := 260440, hrt := by decide, hc1 := Block83456.hc11069379, hpExp := Block83456.hpExp1069379, ht := by decide },
  { original := ⟨83476, by norm_num⟩, p := 1069379, hp := Block83456.hp1069379, r := 843676, t := 45549, hrt := by decide, hc1 := Block83456.hc11069379, hpExp := Block83456.hpExp1069379, ht := by decide },
  { original := ⟨83477, by norm_num⟩, p := 1069421, hp := Block83456.hp1069421, r := 778078, t := 938226, hrt := by decide, hc1 := Block83456.hc11069421, hpExp := Block83456.hpExp1069421, ht := by decide },
  { original := ⟨83478, by norm_num⟩, p := 1069429, hp := Block83456.hp1069429, r := 451716, t := 399787, hrt := by decide, hc1 := Block83456.hc11069429, hpExp := Block83456.hpExp1069429, ht := by decide },
  { original := ⟨83479, by norm_num⟩, p := 1069441, hp := Block83456.hp1069441, r := 677446, t := 747102, hrt := by decide, hc1 := Block83456.hc11069441, hpExp := Block83456.hpExp1069441, ht := by decide },
  { original := ⟨83480, by norm_num⟩, p := 1069451, hp := Block83456.hp1069451, r := 182916, t := 93057, hrt := by decide, hc1 := Block83456.hc11069451, hpExp := Block83456.hpExp1069451, ht := by decide },
  { original := ⟨83481, by norm_num⟩, p := 1069459, hp := Block83456.hp1069459, r := 580696, t := 903499, hrt := by decide, hc1 := Block83456.hc11069459, hpExp := Block83456.hpExp1069459, ht := by decide },
  { original := ⟨83482, by norm_num⟩, p := 1069463, hp := Block83456.hp1069463, r := 197075, t := 667274, hrt := by decide, hc1 := Block83456.hc11069463, hpExp := Block83456.hpExp1069463, ht := by decide },
  { original := ⟨83483, by norm_num⟩, p := 1069499, hp := Block83456.hp1069499, r := 27821, t := 203358, hrt := by decide, hc1 := Block83456.hc11069499, hpExp := Block83456.hpExp1069499, ht := by decide },
  { original := ⟨83484, by norm_num⟩, p := 1069501, hp := Block83456.hp1069501, r := 336065, t := 793702, hrt := by decide, hc1 := Block83456.hc11069501, hpExp := Block83456.hpExp1069501, ht := by decide },
  { original := ⟨83485, by norm_num⟩, p := 1069507, hp := Block83456.hp1069507, r := 529724, t := 745283, hrt := by decide, hc1 := Block83456.hc11069507, hpExp := Block83456.hpExp1069507, ht := by decide },
  { original := ⟨83486, by norm_num⟩, p := 1069517, hp := Block83456.hp1069517, r := 468485, t := 795518, hrt := by decide, hc1 := Block83456.hc11069517, hpExp := Block83456.hpExp1069517, ht := by decide },
  { original := ⟨83487, by norm_num⟩, p := 1069547, hp := Block83456.hp1069547, r := 1021829, t := 965029, hrt := by decide, hc1 := Block83456.hc11069547, hpExp := Block83456.hpExp1069547, ht := by decide },
  { original := ⟨83488, by norm_num⟩, p := 1069553, hp := Block83456.hp1069553, r := 228391, t := 802268, hrt := by decide, hc1 := Block83456.hc11069553, hpExp := Block83456.hpExp1069553, ht := by decide },
  { original := ⟨83489, by norm_num⟩, p := 1069561, hp := Block83456.hp1069561, r := 28002, t := 410377, hrt := by decide, hc1 := Block83456.hc11069561, hpExp := Block83456.hpExp1069561, ht := by decide },
  { original := ⟨83490, by norm_num⟩, p := 1069561, hp := Block83456.hp1069561, r := 39364, t := 30333, hrt := by decide, hc1 := Block83456.hc11069561, hpExp := Block83456.hpExp1069561, ht := by decide },
  { original := ⟨83491, by norm_num⟩, p := 1069561, hp := Block83456.hp1069561, r := 137206, t := 628851, hrt := by decide, hc1 := Block83456.hc11069561, hpExp := Block83456.hpExp1069561, ht := by decide },
  { original := ⟨83492, by norm_num⟩, p := 1069571, hp := Block83456.hp1069571, r := 455437, t := 1068676, hrt := by decide, hc1 := Block83456.hc11069571, hpExp := Block83456.hpExp1069571, ht := by decide },
  { original := ⟨83493, by norm_num⟩, p := 1069573, hp := Block83456.hp1069573, r := 408377, t := 486409, hrt := by decide, hc1 := Block83456.hc11069573, hpExp := Block83456.hpExp1069573, ht := by decide },
  { original := ⟨83494, by norm_num⟩, p := 1069573, hp := Block83456.hp1069573, r := 489980, t := 129846, hrt := by decide, hc1 := Block83456.hc11069573, hpExp := Block83456.hpExp1069573, ht := by decide },
  { original := ⟨83495, by norm_num⟩, p := 1069573, hp := Block83456.hp1069573, r := 1063277, t := 453318, hrt := by decide, hc1 := Block83456.hc11069573, hpExp := Block83456.hpExp1069573, ht := by decide },
  { original := ⟨83496, by norm_num⟩, p := 1069577, hp := Block83456.hp1069577, r := 709177, t := 54595, hrt := by decide, hc1 := Block83456.hc11069577, hpExp := Block83456.hpExp1069577, ht := by decide },
  { original := ⟨83497, by norm_num⟩, p := 1069583, hp := Block83456.hp1069583, r := 643631, t := 588158, hrt := by decide, hc1 := Block83456.hc11069583, hpExp := Block83456.hpExp1069583, ht := by decide },
  { original := ⟨83498, by norm_num⟩, p := 1069591, hp := Block83456.hp1069591, r := 101209, t := 812109, hrt := by decide, hc1 := Block83456.hc11069591, hpExp := Block83456.hpExp1069591, ht := by decide },
  { original := ⟨83499, by norm_num⟩, p := 1069597, hp := Block83456.hp1069597, r := 232077, t := 305357, hrt := by decide, hc1 := Block83456.hc11069597, hpExp := Block83456.hpExp1069597, ht := by decide },
  { original := ⟨83500, by norm_num⟩, p := 1069609, hp := Block83456.hp1069609, r := 1055343, t := 897627, hrt := by decide, hc1 := Block83456.hc11069609, hpExp := Block83456.hpExp1069609, ht := by decide },
  { original := ⟨83501, by norm_num⟩, p := 1069639, hp := Block83456.hp1069639, r := 585420, t := 888910, hrt := by decide, hc1 := Block83456.hc11069639, hpExp := Block83456.hpExp1069639, ht := by decide },
  { original := ⟨83502, by norm_num⟩, p := 1069639, hp := Block83456.hp1069639, r := 637445, t := 864358, hrt := by decide, hc1 := Block83456.hc11069639, hpExp := Block83456.hpExp1069639, ht := by decide },
  { original := ⟨83503, by norm_num⟩, p := 1069639, hp := Block83456.hp1069639, r := 873306, t := 386010, hrt := by decide, hc1 := Block83456.hc11069639, hpExp := Block83456.hpExp1069639, ht := by decide },
  { original := ⟨83504, by norm_num⟩, p := 1069667, hp := Block83456.hp1069667, r := 228631, t := 65692, hrt := by decide, hc1 := Block83456.hc11069667, hpExp := Block83456.hpExp1069667, ht := by decide },
  { original := ⟨83505, by norm_num⟩, p := 1069687, hp := Block83456.hp1069687, r := 188255, t := 471003, hrt := by decide, hc1 := Block83456.hc11069687, hpExp := Block83456.hpExp1069687, ht := by decide },
  { original := ⟨83506, by norm_num⟩, p := 1069697, hp := Block83456.hp1069697, r := 507255, t := 179866, hrt := by decide, hc1 := Block83456.hc11069697, hpExp := Block83456.hpExp1069697, ht := by decide },
  { original := ⟨83507, by norm_num⟩, p := 1069697, hp := Block83456.hp1069697, r := 697461, t := 240239, hrt := by decide, hc1 := Block83456.hc11069697, hpExp := Block83456.hpExp1069697, ht := by decide },
  { original := ⟨83508, by norm_num⟩, p := 1069697, hp := Block83456.hp1069697, r := 1032250, t := 649592, hrt := by decide, hc1 := Block83456.hc11069697, hpExp := Block83456.hpExp1069697, ht := by decide },
  { original := ⟨83509, by norm_num⟩, p := 1069777, hp := Block83456.hp1069777, r := 125175, t := 718688, hrt := by decide, hc1 := Block83456.hc11069777, hpExp := Block83456.hpExp1069777, ht := by decide },
  { original := ⟨83510, by norm_num⟩, p := 1069807, hp := Block83456.hp1069807, r := 55579, t := 87075, hrt := by decide, hc1 := Block83456.hc11069807, hpExp := Block83456.hpExp1069807, ht := by decide },
  { original := ⟨83511, by norm_num⟩, p := 1069811, hp := Block83456.hp1069811, r := 195537, t := 506454, hrt := by decide, hc1 := Block83456.hc11069811, hpExp := Block83456.hpExp1069811, ht := by decide },
  { original := ⟨83512, by norm_num⟩, p := 1069811, hp := Block83456.hp1069811, r := 642617, t := 850161, hrt := by decide, hc1 := Block83456.hc11069811, hpExp := Block83456.hpExp1069811, ht := by decide },
  { original := ⟨83513, by norm_num⟩, p := 1069811, hp := Block83456.hp1069811, r := 972826, t := 783007, hrt := by decide, hc1 := Block83456.hc11069811, hpExp := Block83456.hpExp1069811, ht := by decide },
  { original := ⟨83514, by norm_num⟩, p := 1069819, hp := Block83456.hp1069819, r := 57910, t := 426762, hrt := by decide, hc1 := Block83456.hc11069819, hpExp := Block83456.hpExp1069819, ht := by decide },
  { original := ⟨83515, by norm_num⟩, p := 1069853, hp := Block83456.hp1069853, r := 654966, t := 825498, hrt := by decide, hc1 := Block83456.hc11069853, hpExp := Block83456.hpExp1069853, ht := by decide },
  { original := ⟨83516, by norm_num⟩, p := 1069921, hp := Block83456.hp1069921, r := 725256, t := 172943, hrt := by decide, hc1 := Block83456.hc11069921, hpExp := Block83456.hpExp1069921, ht := by decide },
  { original := ⟨83517, by norm_num⟩, p := 1069927, hp := Block83456.hp1069927, r := 514776, t := 320105, hrt := by decide, hc1 := Block83456.hc11069927, hpExp := Block83456.hpExp1069927, ht := by decide },
  { original := ⟨83518, by norm_num⟩, p := 1069927, hp := Block83456.hp1069927, r := 625466, t := 467690, hrt := by decide, hc1 := Block83456.hc11069927, hpExp := Block83456.hpExp1069927, ht := by decide },
  { original := ⟨83519, by norm_num⟩, p := 1069927, hp := Block83456.hp1069927, r := 684934, t := 282132, hrt := by decide, hc1 := Block83456.hc11069927, hpExp := Block83456.hpExp1069927, ht := by decide },
  { original := ⟨83520, by norm_num⟩, p := 1069933, hp := Block83456.hp1069933, r := 79976, t := 845147, hrt := by decide, hc1 := Block83456.hc11069933, hpExp := Block83456.hpExp1069933, ht := by decide },
  { original := ⟨83521, by norm_num⟩, p := 1069949, hp := Block83456.hp1069949, r := 252019, t := 910757, hrt := by decide, hc1 := Block83456.hc11069949, hpExp := Block83456.hpExp1069949, ht := by decide },
  { original := ⟨83522, by norm_num⟩, p := 1069951, hp := Block83456.hp1069951, r := 1008593, t := 437271, hrt := by decide, hc1 := Block83456.hc11069951, hpExp := Block83456.hpExp1069951, ht := by decide },
  { original := ⟨83523, by norm_num⟩, p := 1069979, hp := Block83456.hp1069979, r := 177516, t := 174833, hrt := by decide, hc1 := Block83456.hc11069979, hpExp := Block83456.hpExp1069979, ht := by decide },
  { original := ⟨83524, by norm_num⟩, p := 1069987, hp := Block83456.hp1069987, r := 636965, t := 447802, hrt := by decide, hc1 := Block83456.hc11069987, hpExp := Block83456.hpExp1069987, ht := by decide },
  { original := ⟨83525, by norm_num⟩, p := 1070009, hp := Block83456.hp1070009, r := 98099, t := 249896, hrt := by decide, hc1 := Block83456.hc11070009, hpExp := Block83456.hpExp1070009, ht := by decide },
  { original := ⟨83526, by norm_num⟩, p := 1070011, hp := Block83456.hp1070011, r := 256312, t := 126549, hrt := by decide, hc1 := Block83456.hc11070011, hpExp := Block83456.hpExp1070011, ht := by decide },
  { original := ⟨83527, by norm_num⟩, p := 1070021, hp := Block83456.hp1070021, r := 701593, t := 206378, hrt := by decide, hc1 := Block83456.hc11070021, hpExp := Block83456.hpExp1070021, ht := by decide },
  { original := ⟨83528, by norm_num⟩, p := 1070039, hp := Block83456.hp1070039, r := 993776, t := 555669, hrt := by decide, hc1 := Block83456.hc11070039, hpExp := Block83456.hpExp1070039, ht := by decide },
  { original := ⟨83529, by norm_num⟩, p := 1070081, hp := Block83456.hp1070081, r := 34340, t := 997383, hrt := by decide, hc1 := Block83456.hc11070081, hpExp := Block83456.hpExp1070081, ht := by decide },
  { original := ⟨83530, by norm_num⟩, p := 1070081, hp := Block83456.hp1070081, r := 263142, t := 635326, hrt := by decide, hc1 := Block83456.hc11070081, hpExp := Block83456.hpExp1070081, ht := by decide },
  { original := ⟨83531, by norm_num⟩, p := 1070081, hp := Block83456.hp1070081, r := 416534, t := 507453, hrt := by decide, hc1 := Block83456.hc11070081, hpExp := Block83456.hpExp1070081, ht := by decide },
  { original := ⟨83532, by norm_num⟩, p := 1070093, hp := Block83456.hp1070093, r := 88881, t := 119517, hrt := by decide, hc1 := Block83456.hc11070093, hpExp := Block83456.hpExp1070093, ht := by decide },
  { original := ⟨83533, by norm_num⟩, p := 1070093, hp := Block83456.hp1070093, r := 234865, t := 377924, hrt := by decide, hc1 := Block83456.hc11070093, hpExp := Block83456.hpExp1070093, ht := by decide },
  { original := ⟨83534, by norm_num⟩, p := 1070093, hp := Block83456.hp1070093, r := 839547, t := 572652, hrt := by decide, hc1 := Block83456.hc11070093, hpExp := Block83456.hpExp1070093, ht := by decide },
  { original := ⟨83535, by norm_num⟩, p := 1070131, hp := Block83456.hp1070131, r := 135154, t := 1050924, hrt := by decide, hc1 := Block83456.hc11070131, hpExp := Block83456.hpExp1070131, ht := by decide },
  { original := ⟨83536, by norm_num⟩, p := 1070131, hp := Block83456.hp1070131, r := 361912, t := 946622, hrt := by decide, hc1 := Block83456.hc11070131, hpExp := Block83456.hpExp1070131, ht := by decide },
  { original := ⟨83537, by norm_num⟩, p := 1070131, hp := Block83456.hp1070131, r := 946334, t := 142716, hrt := by decide, hc1 := Block83456.hc11070131, hpExp := Block83456.hpExp1070131, ht := by decide },
  { original := ⟨83538, by norm_num⟩, p := 1070149, hp := Block83456.hp1070149, r := 669988, t := 567382, hrt := by decide, hc1 := Block83456.hc11070149, hpExp := Block83456.hpExp1070149, ht := by decide },
  { original := ⟨83539, by norm_num⟩, p := 1070189, hp := Block83456.hp1070189, r := 681753, t := 452405, hrt := by decide, hc1 := Block83456.hc11070189, hpExp := Block83456.hpExp1070189, ht := by decide },
  { original := ⟨83540, by norm_num⟩, p := 1070203, hp := Block83456.hp1070203, r := 931356, t := 316729, hrt := by decide, hc1 := Block83456.hc11070203, hpExp := Block83456.hpExp1070203, ht := by decide },
  { original := ⟨83541, by norm_num⟩, p := 1070231, hp := Block83456.hp1070231, r := 13209, t := 175850, hrt := by decide, hc1 := Block83456.hc11070231, hpExp := Block83456.hpExp1070231, ht := by decide },
  { original := ⟨83542, by norm_num⟩, p := 1070233, hp := Block83456.hp1070233, r := 253877, t := 832160, hrt := by decide, hc1 := Block83456.hc11070233, hpExp := Block83456.hpExp1070233, ht := by decide },
  { original := ⟨83543, by norm_num⟩, p := 1070243, hp := Block83456.hp1070243, r := 631107, t := 25197, hrt := by decide, hc1 := Block83456.hc11070243, hpExp := Block83456.hpExp1070243, ht := by decide },
  { original := ⟨83544, by norm_num⟩, p := 1070257, hp := Block83456.hp1070257, r := 156766, t := 829003, hrt := by decide, hc1 := Block83456.hc11070257, hpExp := Block83456.hpExp1070257, ht := by decide },
  { original := ⟨83545, by norm_num⟩, p := 1070287, hp := Block83456.hp1070287, r := 933312, t := 130418, hrt := by decide, hc1 := Block83456.hc11070287, hpExp := Block83456.hpExp1070287, ht := by decide },
  { original := ⟨83546, by norm_num⟩, p := 1070309, hp := Block83456.hp1070309, r := 1039038, t := 195527, hrt := by decide, hc1 := Block83456.hc11070309, hpExp := Block83456.hpExp1070309, ht := by decide },
  { original := ⟨83547, by norm_num⟩, p := 1070323, hp := Block83456.hp1070323, r := 151619, t := 882443, hrt := by decide, hc1 := Block83456.hc11070323, hpExp := Block83456.hpExp1070323, ht := by decide },
  { original := ⟨83548, by norm_num⟩, p := 1070323, hp := Block83456.hp1070323, r := 165477, t := 901370, hrt := by decide, hc1 := Block83456.hc11070323, hpExp := Block83456.hpExp1070323, ht := by decide },
  { original := ⟨83549, by norm_num⟩, p := 1070323, hp := Block83456.hp1070323, r := 1059568, t := 356833, hrt := by decide, hc1 := Block83456.hc11070323, hpExp := Block83456.hpExp1070323, ht := by decide },
  { original := ⟨83550, by norm_num⟩, p := 1070339, hp := Block83456.hp1070339, r := 961720, t := 536804, hrt := by decide, hc1 := Block83456.hc11070339, hpExp := Block83456.hpExp1070339, ht := by decide },
  { original := ⟨83551, by norm_num⟩, p := 1070341, hp := Block83456.hp1070341, r := 280435, t := 810813, hrt := by decide, hc1 := Block83456.hc11070341, hpExp := Block83456.hpExp1070341, ht := by decide },
  { original := ⟨83552, by norm_num⟩, p := 1070357, hp := Block83456.hp1070357, r := 1006949, t := 641493, hrt := by decide, hc1 := Block83456.hc11070357, hpExp := Block83456.hpExp1070357, ht := by decide },
  { original := ⟨83553, by norm_num⟩, p := 1070369, hp := Block83456.hp1070369, r := 113355, t := 9045, hrt := by decide, hc1 := Block83456.hc11070369, hpExp := Block83456.hpExp1070369, ht := by decide },
  { original := ⟨83554, by norm_num⟩, p := 1070411, hp := Block83456.hp1070411, r := 243324, t := 1030737, hrt := by decide, hc1 := Block83456.hc11070411, hpExp := Block83456.hpExp1070411, ht := by decide },
  { original := ⟨83555, by norm_num⟩, p := 1070417, hp := Block83456.hp1070417, r := 966512, t := 842662, hrt := by decide, hc1 := Block83456.hc11070417, hpExp := Block83456.hpExp1070417, ht := by decide },
  { original := ⟨83556, by norm_num⟩, p := 1070423, hp := Block83456.hp1070423, r := 552796, t := 576275, hrt := by decide, hc1 := Block83456.hc11070423, hpExp := Block83456.hpExp1070423, ht := by decide },
  { original := ⟨83557, by norm_num⟩, p := 1070431, hp := Block83456.hp1070431, r := 431671, t := 264944, hrt := by decide, hc1 := Block83456.hc11070431, hpExp := Block83456.hpExp1070431, ht := by decide },
  { original := ⟨83558, by norm_num⟩, p := 1070471, hp := Block83456.hp1070471, r := 841717, t := 526644, hrt := by decide, hc1 := Block83456.hc11070471, hpExp := Block83456.hpExp1070471, ht := by decide },
  { original := ⟨83559, by norm_num⟩, p := 1070491, hp := Block83456.hp1070491, r := 725793, t := 1064609, hrt := by decide, hc1 := Block83456.hc11070491, hpExp := Block83456.hpExp1070491, ht := by decide },
  { original := ⟨83560, by norm_num⟩, p := 1070497, hp := Block83456.hp1070497, r := 994343, t := 955755, hrt := by decide, hc1 := Block83456.hc11070497, hpExp := Block83456.hpExp1070497, ht := by decide },
  { original := ⟨83561, by norm_num⟩, p := 1070501, hp := Block83456.hp1070501, r := 694645, t := 335919, hrt := by decide, hc1 := Block83456.hc11070501, hpExp := Block83456.hpExp1070501, ht := by decide },
  { original := ⟨83562, by norm_num⟩, p := 1070513, hp := Block83456.hp1070513, r := 443477, t := 19332, hrt := by decide, hc1 := Block83456.hc11070513, hpExp := Block83456.hpExp1070513, ht := by decide },
  { original := ⟨83563, by norm_num⟩, p := 1070533, hp := Block83456.hp1070533, r := 723199, t := 685069, hrt := by decide, hc1 := Block83456.hc11070533, hpExp := Block83456.hpExp1070533, ht := by decide },
  { original := ⟨83564, by norm_num⟩, p := 1070543, hp := Block83456.hp1070543, r := 204417, t := 700646, hrt := by decide, hc1 := Block83456.hc11070543, hpExp := Block83456.hpExp1070543, ht := by decide },
  { original := ⟨83565, by norm_num⟩, p := 1070557, hp := Block83456.hp1070557, r := 218561, t := 519098, hrt := by decide, hc1 := Block83456.hc11070557, hpExp := Block83456.hpExp1070557, ht := by decide },
  { original := ⟨83566, by norm_num⟩, p := 1070561, hp := Block83456.hp1070561, r := 999538, t := 224567, hrt := by decide, hc1 := Block83456.hc11070561, hpExp := Block83456.hpExp1070561, ht := by decide },
  { original := ⟨83567, by norm_num⟩, p := 1070579, hp := Block83456.hp1070579, r := 119734, t := 252679, hrt := by decide, hc1 := Block83456.hc11070579, hpExp := Block83456.hpExp1070579, ht := by decide },
  { original := ⟨83568, by norm_num⟩, p := 1070621, hp := Block83456.hp1070621, r := 181959, t := 985421, hrt := by decide, hc1 := Block83456.hc11070621, hpExp := Block83456.hpExp1070621, ht := by decide },
  { original := ⟨83569, by norm_num⟩, p := 1070621, hp := Block83456.hp1070621, r := 658712, t := 655667, hrt := by decide, hc1 := Block83456.hc11070621, hpExp := Block83456.hpExp1070621, ht := by decide },
  { original := ⟨83570, by norm_num⟩, p := 1070621, hp := Block83456.hp1070621, r := 768931, t := 500154, hrt := by decide, hc1 := Block83456.hc11070621, hpExp := Block83456.hpExp1070621, ht := by decide },
  { original := ⟨83571, by norm_num⟩, p := 1070659, hp := Block83456.hp1070659, r := 160501, t := 88463, hrt := by decide, hc1 := Block83456.hc11070659, hpExp := Block83456.hpExp1070659, ht := by decide },
  { original := ⟨83572, by norm_num⟩, p := 1070683, hp := Block83456.hp1070683, r := 434027, t := 693294, hrt := by decide, hc1 := Block83456.hc11070683, hpExp := Block83456.hpExp1070683, ht := by decide },
  { original := ⟨83573, by norm_num⟩, p := 1070689, hp := Block83456.hp1070689, r := 274620, t := 930582, hrt := by decide, hc1 := Block83456.hc11070689, hpExp := Block83456.hpExp1070689, ht := by decide },
  { original := ⟨83574, by norm_num⟩, p := 1070753, hp := Block83456.hp1070753, r := 26523, t := 1047070, hrt := by decide, hc1 := Block83456.hc11070753, hpExp := Block83456.hpExp1070753, ht := by decide },
  { original := ⟨83575, by norm_num⟩, p := 1070753, hp := Block83456.hp1070753, r := 405950, t := 16706, hrt := by decide, hc1 := Block83456.hc11070753, hpExp := Block83456.hpExp1070753, ht := by decide },
  { original := ⟨83576, by norm_num⟩, p := 1070753, hp := Block83456.hp1070753, r := 742838, t := 6977, hrt := by decide, hc1 := Block83456.hc11070753, hpExp := Block83456.hpExp1070753, ht := by decide },
  { original := ⟨83577, by norm_num⟩, p := 1070761, hp := Block83456.hp1070761, r := 658431, t := 326638, hrt := by decide, hc1 := Block83456.hc11070761, hpExp := Block83456.hpExp1070761, ht := by decide },
  { original := ⟨83578, by norm_num⟩, p := 1070777, hp := Block83456.hp1070777, r := 600747, t := 318411, hrt := by decide, hc1 := Block83456.hc11070777, hpExp := Block83456.hpExp1070777, ht := by decide },
  { original := ⟨83579, by norm_num⟩, p := 1070789, hp := Block83456.hp1070789, r := 728307, t := 221219, hrt := by decide, hc1 := Block83456.hc11070789, hpExp := Block83456.hpExp1070789, ht := by decide },
  { original := ⟨83580, by norm_num⟩, p := 1070827, hp := Block83456.hp1070827, r := 621608, t := 411394, hrt := by decide, hc1 := Block83456.hc11070827, hpExp := Block83456.hpExp1070827, ht := by decide },
  { original := ⟨83581, by norm_num⟩, p := 1070843, hp := Block83456.hp1070843, r := 320723, t := 677220, hrt := by decide, hc1 := Block83456.hc11070843, hpExp := Block83456.hpExp1070843, ht := by decide },
  { original := ⟨83582, by norm_num⟩, p := 1070843, hp := Block83456.hp1070843, r := 895174, t := 186631, hrt := by decide, hc1 := Block83456.hc11070843, hpExp := Block83456.hpExp1070843, ht := by decide },
  { original := ⟨83583, by norm_num⟩, p := 1070843, hp := Block83456.hp1070843, r := 911550, t := 206992, hrt := by decide, hc1 := Block83456.hc11070843, hpExp := Block83456.hpExp1070843, ht := by decide },
  { original := ⟨83584, by norm_num⟩, p := 1070851, hp := Block83456.hp1070851, r := 657356, t := 812228, hrt := by decide, hc1 := Block83456.hc11070851, hpExp := Block83456.hpExp1070851, ht := by decide },
  { original := ⟨83585, by norm_num⟩, p := 1070869, hp := Block83456.hp1070869, r := 684004, t := 896997, hrt := by decide, hc1 := Block83456.hc11070869, hpExp := Block83456.hpExp1070869, ht := by decide },
  { original := ⟨83586, by norm_num⟩, p := 1070873, hp := Block83456.hp1070873, r := 638754, t := 656148, hrt := by decide, hc1 := Block83456.hc11070873, hpExp := Block83456.hpExp1070873, ht := by decide },
  { original := ⟨83587, by norm_num⟩, p := 1070933, hp := Block83456.hp1070933, r := 44183, t := 270750, hrt := by decide, hc1 := Block83456.hc11070933, hpExp := Block83456.hpExp1070933, ht := by decide },
  { original := ⟨83588, by norm_num⟩, p := 1070933, hp := Block83456.hp1070933, r := 227868, t := 254490, hrt := by decide, hc1 := Block83456.hc11070933, hpExp := Block83456.hpExp1070933, ht := by decide },
  { original := ⟨83589, by norm_num⟩, p := 1070933, hp := Block83456.hp1070933, r := 858062, t := 545693, hrt := by decide, hc1 := Block83456.hc11070933, hpExp := Block83456.hpExp1070933, ht := by decide },
  { original := ⟨83590, by norm_num⟩, p := 1070947, hp := Block83456.hp1070947, r := 820, t := 319672, hrt := by decide, hc1 := Block83456.hc11070947, hpExp := Block83456.hpExp1070947, ht := by decide },
  { original := ⟨83591, by norm_num⟩, p := 1070947, hp := Block83456.hp1070947, r := 895756, t := 308459, hrt := by decide, hc1 := Block83456.hc11070947, hpExp := Block83456.hpExp1070947, ht := by decide },
  { original := ⟨83592, by norm_num⟩, p := 1070947, hp := Block83456.hp1070947, r := 1022371, t := 442816, hrt := by decide, hc1 := Block83456.hc11070947, hpExp := Block83456.hpExp1070947, ht := by decide },
  { original := ⟨83593, by norm_num⟩, p := 1071023, hp := Block83456.hp1071023, r := 282774, t := 314496, hrt := by decide, hc1 := Block83456.hc11071023, hpExp := Block83456.hpExp1071023, ht := by decide },
  { original := ⟨83594, by norm_num⟩, p := 1071053, hp := Block83456.hp1071053, r := 611809, t := 912219, hrt := by decide, hc1 := Block83456.hc11071053, hpExp := Block83456.hpExp1071053, ht := by decide },
  { original := ⟨83595, by norm_num⟩, p := 1071061, hp := Block83456.hp1071061, r := 311821, t := 215004, hrt := by decide, hc1 := Block83456.hc11071061, hpExp := Block83456.hpExp1071061, ht := by decide },
  { original := ⟨83596, by norm_num⟩, p := 1071067, hp := Block83456.hp1071067, r := 286454, t := 1065212, hrt := by decide, hc1 := Block83456.hc11071067, hpExp := Block83456.hpExp1071067, ht := by decide },
  { original := ⟨83597, by norm_num⟩, p := 1071067, hp := Block83456.hp1071067, r := 461914, t := 113128, hrt := by decide, hc1 := Block83456.hc11071067, hpExp := Block83456.hpExp1071067, ht := by decide },
  { original := ⟨83598, by norm_num⟩, p := 1071067, hp := Block83456.hp1071067, r := 709036, t := 963794, hrt := by decide, hc1 := Block83456.hc11071067, hpExp := Block83456.hpExp1071067, ht := by decide },
  { original := ⟨83599, by norm_num⟩, p := 1071121, hp := Block83456.hp1071121, r := 910837, t := 500222, hrt := by decide, hc1 := Block83456.hc11071121, hpExp := Block83456.hpExp1071121, ht := by decide },
  { original := ⟨83600, by norm_num⟩, p := 1071139, hp := Block83456.hp1071139, r := 293664, t := 161303, hrt := by decide, hc1 := Block83456.hc11071139, hpExp := Block83456.hpExp1071139, ht := by decide },
  { original := ⟨83601, by norm_num⟩, p := 1071139, hp := Block83456.hp1071139, r := 297492, t := 1056692, hrt := by decide, hc1 := Block83456.hc11071139, hpExp := Block83456.hpExp1071139, ht := by decide },
  { original := ⟨83602, by norm_num⟩, p := 1071139, hp := Block83456.hp1071139, r := 979213, t := 924283, hrt := by decide, hc1 := Block83456.hc11071139, hpExp := Block83456.hpExp1071139, ht := by decide },
  { original := ⟨83603, by norm_num⟩, p := 1071149, hp := Block83456.hp1071149, r := 775921, t := 733613, hrt := by decide, hc1 := Block83456.hc11071149, hpExp := Block83456.hpExp1071149, ht := by decide },
  { original := ⟨83604, by norm_num⟩, p := 1071151, hp := Block83456.hp1071151, r := 779725, t := 352900, hrt := by decide, hc1 := Block83456.hc11071151, hpExp := Block83456.hpExp1071151, ht := by decide },
  { original := ⟨83605, by norm_num⟩, p := 1071157, hp := Block83456.hp1071157, r := 554239, t := 796693, hrt := by decide, hc1 := Block83456.hc11071157, hpExp := Block83456.hpExp1071157, ht := by decide },
  { original := ⟨83606, by norm_num⟩, p := 1071181, hp := Block83456.hp1071181, r := 5490, t := 576736, hrt := by decide, hc1 := Block83456.hc11071181, hpExp := Block83456.hpExp1071181, ht := by decide },
  { original := ⟨83607, by norm_num⟩, p := 1071181, hp := Block83456.hp1071181, r := 380065, t := 720434, hrt := by decide, hc1 := Block83456.hc11071181, hpExp := Block83456.hpExp1071181, ht := by decide },
  { original := ⟨83608, by norm_num⟩, p := 1071181, hp := Block83456.hp1071181, r := 700275, t := 845192, hrt := by decide, hc1 := Block83456.hc11071181, hpExp := Block83456.hpExp1071181, ht := by decide },
  { original := ⟨83609, by norm_num⟩, p := 1071193, hp := Block83456.hp1071193, r := 98366, t := 518315, hrt := by decide, hc1 := Block83456.hc11071193, hpExp := Block83456.hpExp1071193, ht := by decide },
  { original := ⟨83610, by norm_num⟩, p := 1071197, hp := Block83456.hp1071197, r := 661790, t := 1046988, hrt := by decide, hc1 := Block83456.hc11071197, hpExp := Block83456.hpExp1071197, ht := by decide },
  { original := ⟨83611, by norm_num⟩, p := 1071229, hp := Block83456.hp1071229, r := 326426, t := 87216, hrt := by decide, hc1 := Block83456.hc11071229, hpExp := Block83456.hpExp1071229, ht := by decide },
  { original := ⟨83612, by norm_num⟩, p := 1071283, hp := Block83456.hp1071283, r := 469049, t := 72669, hrt := by decide, hc1 := Block83456.hc11071283, hpExp := Block83456.hpExp1071283, ht := by decide },
  { original := ⟨83613, by norm_num⟩, p := 1071311, hp := Block83456.hp1071311, r := 471497, t := 404976, hrt := by decide, hc1 := Block83456.hc11071311, hpExp := Block83456.hpExp1071311, ht := by decide },
  { original := ⟨83614, by norm_num⟩, p := 1071313, hp := Block83456.hp1071313, r := 661602, t := 446280, hrt := by decide, hc1 := Block83456.hc11071313, hpExp := Block83456.hpExp1071313, ht := by decide },
  { original := ⟨83615, by norm_num⟩, p := 1071337, hp := Block83456.hp1071337, r := 97563, t := 1054499, hrt := by decide, hc1 := Block83456.hc11071337, hpExp := Block83456.hpExp1071337, ht := by decide },
  { original := ⟨83616, by norm_num⟩, p := 1071349, hp := Block83456.hp1071349, r := 876261, t := 447444, hrt := by decide, hc1 := Block83456.hc11071349, hpExp := Block83456.hpExp1071349, ht := by decide },
  { original := ⟨83617, by norm_num⟩, p := 1071359, hp := Block83456.hp1071359, r := 405034, t := 601140, hrt := by decide, hc1 := Block83456.hc11071359, hpExp := Block83456.hpExp1071359, ht := by decide },
  { original := ⟨83618, by norm_num⟩, p := 1071373, hp := Block83456.hp1071373, r := 368560, t := 541154, hrt := by decide, hc1 := Block83456.hc11071373, hpExp := Block83456.hpExp1071373, ht := by decide },
  { original := ⟨83619, by norm_num⟩, p := 1071377, hp := Block83456.hp1071377, r := 454464, t := 697270, hrt := by decide, hc1 := Block83456.hc11071377, hpExp := Block83456.hpExp1071377, ht := by decide },
  { original := ⟨83620, by norm_num⟩, p := 1071401, hp := Block83456.hp1071401, r := 324383, t := 982367, hrt := by decide, hc1 := Block83456.hc11071401, hpExp := Block83456.hpExp1071401, ht := by decide },
  { original := ⟨83621, by norm_num⟩, p := 1071407, hp := Block83456.hp1071407, r := 41800, t := 853171, hrt := by decide, hc1 := Block83456.hc11071407, hpExp := Block83456.hpExp1071407, ht := by decide },
  { original := ⟨83622, by norm_num⟩, p := 1071419, hp := Block83456.hp1071419, r := 607874, t := 404915, hrt := by decide, hc1 := Block83456.hc11071419, hpExp := Block83456.hpExp1071419, ht := by decide },
  { original := ⟨83623, by norm_num⟩, p := 1071443, hp := Block83456.hp1071443, r := 691015, t := 372760, hrt := by decide, hc1 := Block83456.hc11071443, hpExp := Block83456.hpExp1071443, ht := by decide },
  { original := ⟨83624, by norm_num⟩, p := 1071451, hp := Block83456.hp1071451, r := 786225, t := 1042873, hrt := by decide, hc1 := Block83456.hc11071451, hpExp := Block83456.hpExp1071451, ht := by decide },
  { original := ⟨83625, by norm_num⟩, p := 1071479, hp := Block83456.hp1071479, r := 702001, t := 179956, hrt := by decide, hc1 := Block83456.hc11071479, hpExp := Block83456.hpExp1071479, ht := by decide },
  { original := ⟨83626, by norm_num⟩, p := 1071487, hp := Block83456.hp1071487, r := 310291, t := 808419, hrt := by decide, hc1 := Block83456.hc11071487, hpExp := Block83456.hpExp1071487, ht := by decide },
  { original := ⟨83627, by norm_num⟩, p := 1071529, hp := Block83456.hp1071529, r := 30246, t := 88070, hrt := by decide, hc1 := Block83456.hc11071529, hpExp := Block83456.hpExp1071529, ht := by decide },
  { original := ⟨83628, by norm_num⟩, p := 1071533, hp := Block83456.hp1071533, r := 709221, t := 450456, hrt := by decide, hc1 := Block83456.hc11071533, hpExp := Block83456.hpExp1071533, ht := by decide },
  { original := ⟨83629, by norm_num⟩, p := 1071571, hp := Block83456.hp1071571, r := 675533, t := 1015826, hrt := by decide, hc1 := Block83456.hc11071571, hpExp := Block83456.hpExp1071571, ht := by decide },
  { original := ⟨83630, by norm_num⟩, p := 1071589, hp := Block83456.hp1071589, r := 22306, t := 296901, hrt := by decide, hc1 := Block83456.hc11071589, hpExp := Block83456.hpExp1071589, ht := by decide },
  { original := ⟨83631, by norm_num⟩, p := 1071601, hp := Block83456.hp1071601, r := 491170, t := 778287, hrt := by decide, hc1 := Block83456.hc11071601, hpExp := Block83456.hpExp1071601, ht := by decide },
  { original := ⟨83632, by norm_num⟩, p := 1071601, hp := Block83456.hp1071601, r := 507799, t := 312369, hrt := by decide, hc1 := Block83456.hc11071601, hpExp := Block83456.hpExp1071601, ht := by decide },
  { original := ⟨83633, by norm_num⟩, p := 1071601, hp := Block83456.hp1071601, r := 601806, t := 1052546, hrt := by decide, hc1 := Block83456.hc11071601, hpExp := Block83456.hpExp1071601, ht := by decide },
  { original := ⟨83634, by norm_num⟩, p := 1071643, hp := Block83456.hp1071643, r := 606920, t := 23814, hrt := by decide, hc1 := Block83456.hc11071643, hpExp := Block83456.hpExp1071643, ht := by decide },
  { original := ⟨83635, by norm_num⟩, p := 1071659, hp := Block83456.hp1071659, r := 18194, t := 139846, hrt := by decide, hc1 := Block83456.hc11071659, hpExp := Block83456.hpExp1071659, ht := by decide },
  { original := ⟨83636, by norm_num⟩, p := 1071659, hp := Block83456.hp1071659, r := 129659, t := 673311, hrt := by decide, hc1 := Block83456.hc11071659, hpExp := Block83456.hpExp1071659, ht := by decide },
  { original := ⟨83637, by norm_num⟩, p := 1071659, hp := Block83456.hp1071659, r := 610290, t := 258502, hrt := by decide, hc1 := Block83456.hc11071659, hpExp := Block83456.hpExp1071659, ht := by decide },
  { original := ⟨83638, by norm_num⟩, p := 1071661, hp := Block83456.hp1071661, r := 136772, t := 61692, hrt := by decide, hc1 := Block83456.hc11071661, hpExp := Block83456.hpExp1071661, ht := by decide },
  { original := ⟨83639, by norm_num⟩, p := 1071671, hp := Block83456.hp1071671, r := 350799, t := 839930, hrt := by decide, hc1 := Block83456.hc11071671, hpExp := Block83456.hpExp1071671, ht := by decide },
  { original := ⟨83640, by norm_num⟩, p := 1071739, hp := Block83456.hp1071739, r := 406663, t := 30503, hrt := by decide, hc1 := Block83456.hc11071739, hpExp := Block83456.hpExp1071739, ht := by decide },
  { original := ⟨83641, by norm_num⟩, p := 1071743, hp := Block83456.hp1071743, r := 531677, t := 220592, hrt := by decide, hc1 := Block83456.hc11071743, hpExp := Block83456.hpExp1071743, ht := by decide },
  { original := ⟨83642, by norm_num⟩, p := 1071761, hp := Block83456.hp1071761, r := 134520, t := 853619, hrt := by decide, hc1 := Block83456.hc11071761, hpExp := Block83456.hpExp1071761, ht := by decide },
  { original := ⟨83643, by norm_num⟩, p := 1071761, hp := Block83456.hp1071761, r := 598194, t := 610374, hrt := by decide, hc1 := Block83456.hc11071761, hpExp := Block83456.hpExp1071761, ht := by decide },
  { original := ⟨83644, by norm_num⟩, p := 1071761, hp := Block83456.hp1071761, r := 1032510, t := 679529, hrt := by decide, hc1 := Block83456.hc11071761, hpExp := Block83456.hpExp1071761, ht := by decide },
  { original := ⟨83645, by norm_num⟩, p := 1071773, hp := Block83456.hp1071773, r := 642382, t := 952499, hrt := by decide, hc1 := Block83456.hc11071773, hpExp := Block83456.hpExp1071773, ht := by decide },
  { original := ⟨83646, by norm_num⟩, p := 1071817, hp := Block83456.hp1071817, r := 390578, t := 191437, hrt := by decide, hc1 := Block83456.hc11071817, hpExp := Block83456.hpExp1071817, ht := by decide },
  { original := ⟨83647, by norm_num⟩, p := 1071821, hp := Block83456.hp1071821, r := 478299, t := 158769, hrt := by decide, hc1 := Block83456.hc11071821, hpExp := Block83456.hpExp1071821, ht := by decide },
  { original := ⟨83648, by norm_num⟩, p := 1071841, hp := Block83456.hp1071841, r := 128255, t := 372009, hrt := by decide, hc1 := Block83456.hc11071841, hpExp := Block83456.hpExp1071841, ht := by decide },
  { original := ⟨83649, by norm_num⟩, p := 1071871, hp := Block83456.hp1071871, r := 280881, t := 837756, hrt := by decide, hc1 := Block83456.hc11071871, hpExp := Block83456.hpExp1071871, ht := by decide },
  { original := ⟨83650, by norm_num⟩, p := 1071899, hp := Block83456.hp1071899, r := 679236, t := 1059617, hrt := by decide, hc1 := Block83456.hc11071899, hpExp := Block83456.hpExp1071899, ht := by decide },
  { original := ⟨83651, by norm_num⟩, p := 1071907, hp := Block83456.hp1071907, r := 270389, t := 692947, hrt := by decide, hc1 := Block83456.hc11071907, hpExp := Block83456.hpExp1071907, ht := by decide },
  { original := ⟨83652, by norm_num⟩, p := 1071911, hp := Block83456.hp1071911, r := 433447, t := 505967, hrt := by decide, hc1 := Block83456.hc11071911, hpExp := Block83456.hpExp1071911, ht := by decide },
  { original := ⟨83653, by norm_num⟩, p := 1071943, hp := Block83456.hp1071943, r := 386066, t := 426447, hrt := by decide, hc1 := Block83456.hc11071943, hpExp := Block83456.hpExp1071943, ht := by decide },
  { original := ⟨83654, by norm_num⟩, p := 1071943, hp := Block83456.hp1071943, r := 534511, t := 450654, hrt := by decide, hc1 := Block83456.hc11071943, hpExp := Block83456.hpExp1071943, ht := by decide },
  { original := ⟨83655, by norm_num⟩, p := 1071943, hp := Block83456.hp1071943, r := 900354, t := 194842, hrt := by decide, hc1 := Block83456.hc11071943, hpExp := Block83456.hpExp1071943, ht := by decide },
  { original := ⟨83656, by norm_num⟩, p := 1071977, hp := Block83456.hp1071977, r := 144023, t := 875225, hrt := by decide, hc1 := Block83456.hc11071977, hpExp := Block83456.hpExp1071977, ht := by decide },
  { original := ⟨83657, by norm_num⟩, p := 1071979, hp := Block83456.hp1071979, r := 20804, t := 123695, hrt := by decide, hc1 := Block83456.hc11071979, hpExp := Block83456.hpExp1071979, ht := by decide },
  { original := ⟨83658, by norm_num⟩, p := 1071991, hp := Block83456.hp1071991, r := 320378, t := 350399, hrt := by decide, hc1 := Block83456.hc11071991, hpExp := Block83456.hpExp1071991, ht := by decide },
  { original := ⟨83659, by norm_num⟩, p := 1072009, hp := Block83456.hp1072009, r := 495779, t := 830383, hrt := by decide, hc1 := Block83456.hc11072009, hpExp := Block83456.hpExp1072009, ht := by decide },
  { original := ⟨83660, by norm_num⟩, p := 1072009, hp := Block83456.hp1072009, r := 719740, t := 309700, hrt := by decide, hc1 := Block83456.hc11072009, hpExp := Block83456.hpExp1072009, ht := by decide },
  { original := ⟨83661, by norm_num⟩, p := 1072009, hp := Block83456.hp1072009, r := 1002623, t := 1003935, hrt := by decide, hc1 := Block83456.hc11072009, hpExp := Block83456.hpExp1072009, ht := by decide },
  { original := ⟨83662, by norm_num⟩, p := 1072039, hp := Block83456.hp1072039, r := 214730, t := 65991, hrt := by decide, hc1 := Block83456.hc11072039, hpExp := Block83456.hpExp1072039, ht := by decide },
  { original := ⟨83663, by norm_num⟩, p := 1072039, hp := Block83456.hp1072039, r := 936825, t := 910985, hrt := by decide, hc1 := Block83456.hc11072039, hpExp := Block83456.hpExp1072039, ht := by decide },
  { original := ⟨83664, by norm_num⟩, p := 1072039, hp := Block83456.hp1072039, r := 964503, t := 95063, hrt := by decide, hc1 := Block83456.hc11072039, hpExp := Block83456.hpExp1072039, ht := by decide },
  { original := ⟨83665, by norm_num⟩, p := 1072103, hp := Block83456.hp1072103, r := 745145, t := 306228, hrt := by decide, hc1 := Block83456.hc11072103, hpExp := Block83456.hpExp1072103, ht := by decide },
  { original := ⟨83666, by norm_num⟩, p := 1072133, hp := Block83456.hp1072133, r := 620173, t := 311949, hrt := by decide, hc1 := Block83456.hc11072133, hpExp := Block83456.hpExp1072133, ht := by decide },
  { original := ⟨83667, by norm_num⟩, p := 1072163, hp := Block83456.hp1072163, r := 205776, t := 188230, hrt := by decide, hc1 := Block83456.hc11072163, hpExp := Block83456.hpExp1072163, ht := by decide },
  { original := ⟨83668, by norm_num⟩, p := 1072163, hp := Block83456.hp1072163, r := 406215, t := 693264, hrt := by decide, hc1 := Block83456.hc11072163, hpExp := Block83456.hpExp1072163, ht := by decide },
  { original := ⟨83669, by norm_num⟩, p := 1072163, hp := Block83456.hp1072163, r := 441672, t := 190669, hrt := by decide, hc1 := Block83456.hc11072163, hpExp := Block83456.hpExp1072163, ht := by decide },
  { original := ⟨83670, by norm_num⟩, p := 1072187, hp := Block83456.hp1072187, r := 738968, t := 875815, hrt := by decide, hc1 := Block83456.hc11072187, hpExp := Block83456.hpExp1072187, ht := by decide },
  { original := ⟨83671, by norm_num⟩, p := 1072187, hp := Block83456.hp1072187, r := 957057, t := 962658, hrt := by decide, hc1 := Block83456.hc11072187, hpExp := Block83456.hpExp1072187, ht := by decide },
  { original := ⟨83672, by norm_num⟩, p := 1072187, hp := Block83456.hp1072187, r := 1023404, t := 305901, hrt := by decide, hc1 := Block83456.hc11072187, hpExp := Block83456.hpExp1072187, ht := by decide },
  { original := ⟨83673, by norm_num⟩, p := 1072199, hp := Block83456.hp1072199, r := 349539, t := 119584, hrt := by decide, hc1 := Block83456.hc11072199, hpExp := Block83456.hpExp1072199, ht := by decide },
  { original := ⟨83674, by norm_num⟩, p := 1072213, hp := Block83456.hp1072213, r := 274379, t := 437264, hrt := by decide, hc1 := Block83456.hc11072213, hpExp := Block83456.hpExp1072213, ht := by decide },
  { original := ⟨83675, by norm_num⟩, p := 1072213, hp := Block83456.hp1072213, r := 651130, t := 553243, hrt := by decide, hc1 := Block83456.hc11072213, hpExp := Block83456.hpExp1072213, ht := by decide },
  { original := ⟨83676, by norm_num⟩, p := 1072213, hp := Block83456.hp1072213, r := 1022088, t := 81706, hrt := by decide, hc1 := Block83456.hc11072213, hpExp := Block83456.hpExp1072213, ht := by decide },
  { original := ⟨83677, by norm_num⟩, p := 1072229, hp := Block83456.hp1072229, r := 37505, t := 782980, hrt := by decide, hc1 := Block83456.hc11072229, hpExp := Block83456.hpExp1072229, ht := by decide },
  { original := ⟨83678, by norm_num⟩, p := 1072327, hp := Block83456.hp1072327, r := 805009, t := 154323, hrt := by decide, hc1 := Block83456.hc11072327, hpExp := Block83456.hpExp1072327, ht := by decide },
  { original := ⟨83679, by norm_num⟩, p := 1072339, hp := Block83456.hp1072339, r := 122274, t := 844393, hrt := by decide, hc1 := Block83456.hc11072339, hpExp := Block83456.hpExp1072339, ht := by decide },
  { original := ⟨83680, by norm_num⟩, p := 1072339, hp := Block83456.hp1072339, r := 491509, t := 811195, hrt := by decide, hc1 := Block83456.hc11072339, hpExp := Block83456.hpExp1072339, ht := by decide },
  { original := ⟨83681, by norm_num⟩, p := 1072339, hp := Block83456.hp1072339, r := 1026366, t := 489090, hrt := by decide, hc1 := Block83456.hc11072339, hpExp := Block83456.hpExp1072339, ht := by decide },
  { original := ⟨83682, by norm_num⟩, p := 1072363, hp := Block83456.hp1072363, r := 576032, t := 437563, hrt := by decide, hc1 := Block83456.hc11072363, hpExp := Block83456.hpExp1072363, ht := by decide },
  { original := ⟨83683, by norm_num⟩, p := 1072367, hp := Block83456.hp1072367, r := 988168, t := 765531, hrt := by decide, hc1 := Block83456.hc11072367, hpExp := Block83456.hpExp1072367, ht := by decide },
  { original := ⟨83684, by norm_num⟩, p := 1072373, hp := Block83456.hp1072373, r := 153230, t := 44568, hrt := by decide, hc1 := Block83456.hc11072373, hpExp := Block83456.hpExp1072373, ht := by decide },
  { original := ⟨83685, by norm_num⟩, p := 1072373, hp := Block83456.hp1072373, r := 163032, t := 265337, hrt := by decide, hc1 := Block83456.hc11072373, hpExp := Block83456.hpExp1072373, ht := by decide },
  { original := ⟨83686, by norm_num⟩, p := 1072373, hp := Block83456.hp1072373, r := 404073, t := 762468, hrt := by decide, hc1 := Block83456.hc11072373, hpExp := Block83456.hpExp1072373, ht := by decide },
  { original := ⟨83687, by norm_num⟩, p := 1072429, hp := Block83456.hp1072429, r := 65374, t := 794882, hrt := by decide, hc1 := Block83456.hc11072429, hpExp := Block83456.hpExp1072429, ht := by decide },
  { original := ⟨83688, by norm_num⟩, p := 1072429, hp := Block83456.hp1072429, r := 77717, t := 821389, hrt := by decide, hc1 := Block83456.hc11072429, hpExp := Block83456.hpExp1072429, ht := by decide },
  { original := ⟨83689, by norm_num⟩, p := 1072429, hp := Block83456.hp1072429, r := 877458, t := 528587, hrt := by decide, hc1 := Block83456.hc11072429, hpExp := Block83456.hpExp1072429, ht := by decide },
  { original := ⟨83690, by norm_num⟩, p := 1072457, hp := Block83456.hp1072457, r := 104141, t := 802159, hrt := by decide, hc1 := Block83456.hc11072457, hpExp := Block83456.hpExp1072457, ht := by decide },
  { original := ⟨83691, by norm_num⟩, p := 1072459, hp := Block83456.hp1072459, r := 749345, t := 184590, hrt := by decide, hc1 := Block83456.hc11072459, hpExp := Block83456.hpExp1072459, ht := by decide },
  { original := ⟨83692, by norm_num⟩, p := 1072471, hp := Block83456.hp1072471, r := 34773, t := 804776, hrt := by decide, hc1 := Block83456.hc11072471, hpExp := Block83456.hpExp1072471, ht := by decide },
  { original := ⟨83693, by norm_num⟩, p := 1072471, hp := Block83456.hp1072471, r := 407085, t := 69595, hrt := by decide, hc1 := Block83456.hc11072471, hpExp := Block83456.hpExp1072471, ht := by decide },
  { original := ⟨83694, by norm_num⟩, p := 1072471, hp := Block83456.hp1072471, r := 1051639, t := 198100, hrt := by decide, hc1 := Block83456.hc11072471, hpExp := Block83456.hpExp1072471, ht := by decide },
  { original := ⟨83695, by norm_num⟩, p := 1072517, hp := Block83456.hp1072517, r := 461379, t := 554879, hrt := by decide, hc1 := Block83456.hc11072517, hpExp := Block83456.hpExp1072517, ht := by decide },
  { original := ⟨83696, by norm_num⟩, p := 1072517, hp := Block83456.hp1072517, r := 974266, t := 418723, hrt := by decide, hc1 := Block83456.hc11072517, hpExp := Block83456.hpExp1072517, ht := by decide },
  { original := ⟨83697, by norm_num⟩, p := 1072517, hp := Block83456.hp1072517, r := 1056180, t := 98915, hrt := by decide, hc1 := Block83456.hc11072517, hpExp := Block83456.hpExp1072517, ht := by decide },
  { original := ⟨83698, by norm_num⟩, p := 1072613, hp := Block83456.hp1072613, r := 466689, t := 266744, hrt := by decide, hc1 := Block83456.hc11072613, hpExp := Block83456.hpExp1072613, ht := by decide },
  { original := ⟨83699, by norm_num⟩, p := 1072627, hp := Block83456.hp1072627, r := 190493, t := 442998, hrt := by decide, hc1 := Block83456.hc11072627, hpExp := Block83456.hpExp1072627, ht := by decide },
  { original := ⟨83700, by norm_num⟩, p := 1072633, hp := Block83456.hp1072633, r := 239395, t := 401013, hrt := by decide, hc1 := Block83456.hc11072633, hpExp := Block83456.hpExp1072633, ht := by decide },
  { original := ⟨83701, by norm_num⟩, p := 1072637, hp := Block83456.hp1072637, r := 278508, t := 858313, hrt := by decide, hc1 := Block83456.hc11072637, hpExp := Block83456.hpExp1072637, ht := by decide },
  { original := ⟨83702, by norm_num⟩, p := 1072657, hp := Block83456.hp1072657, r := 195416, t := 179677, hrt := by decide, hc1 := Block83456.hc11072657, hpExp := Block83456.hpExp1072657, ht := by decide },
  { original := ⟨83703, by norm_num⟩, p := 1072711, hp := Block83456.hp1072711, r := 417254, t := 502328, hrt := by decide, hc1 := Block83456.hc11072711, hpExp := Block83456.hpExp1072711, ht := by decide },
  { original := ⟨83704, by norm_num⟩, p := 1072733, hp := Block83456.hp1072733, r := 141610, t := 99090, hrt := by decide, hc1 := Block83456.hc11072733, hpExp := Block83456.hpExp1072733, ht := by decide },
  { original := ⟨83705, by norm_num⟩, p := 1072763, hp := Block83456.hp1072763, r := 1016850, t := 1065859, hrt := by decide, hc1 := Block83456.hc11072763, hpExp := Block83456.hpExp1072763, ht := by decide },
  { original := ⟨83706, by norm_num⟩, p := 1072793, hp := Block83456.hp1072793, r := 593893, t := 282882, hrt := by decide, hc1 := Block83456.hc11072793, hpExp := Block83456.hpExp1072793, ht := by decide },
  { original := ⟨83707, by norm_num⟩, p := 1072811, hp := Block83456.hp1072811, r := 1038678, t := 82099, hrt := by decide, hc1 := Block83456.hc11072811, hpExp := Block83456.hpExp1072811, ht := by decide },
  { original := ⟨83708, by norm_num⟩, p := 1072823, hp := Block83456.hp1072823, r := 284250, t := 456054, hrt := by decide, hc1 := Block83456.hc11072823, hpExp := Block83456.hpExp1072823, ht := by decide },
  { original := ⟨83709, by norm_num⟩, p := 1072829, hp := Block83456.hp1072829, r := 96627, t := 249914, hrt := by decide, hc1 := Block83456.hc11072829, hpExp := Block83456.hpExp1072829, ht := by decide },
  { original := ⟨83710, by norm_num⟩, p := 1072831, hp := Block83456.hp1072831, r := 798373, t := 162796, hrt := by decide, hc1 := Block83456.hc11072831, hpExp := Block83456.hpExp1072831, ht := by decide },
  { original := ⟨83711, by norm_num⟩, p := 1072849, hp := Block83456.hp1072849, r := 209304, t := 227514, hrt := by decide, hc1 := Block83456.hc11072849, hpExp := Block83456.hpExp1072849, ht := by decide },
  { original := ⟨83712, by norm_num⟩, p := 1072859, hp := Block83456.hp1072859, r := 519772, t := 806512, hrt := by decide, hc1 := Block83456.hc11072859, hpExp := Block83456.hpExp1072859, ht := by decide },
  { original := ⟨83713, by norm_num⟩, p := 1072867, hp := Block83456.hp1072867, r := 1066912, t := 490425, hrt := by decide, hc1 := Block83456.hc11072867, hpExp := Block83456.hpExp1072867, ht := by decide },
  { original := ⟨83714, by norm_num⟩, p := 1072937, hp := Block83456.hp1072937, r := 645910, t := 630542, hrt := by decide, hc1 := Block83456.hc11072937, hpExp := Block83456.hpExp1072937, ht := by decide },
  { original := ⟨83715, by norm_num⟩, p := 1072957, hp := Block83456.hp1072957, r := 113060, t := 646972, hrt := by decide, hc1 := Block83456.hc11072957, hpExp := Block83456.hpExp1072957, ht := by decide },
  { original := ⟨83716, by norm_num⟩, p := 1072957, hp := Block83456.hp1072957, r := 732295, t := 274125, hrt := by decide, hc1 := Block83456.hc11072957, hpExp := Block83456.hpExp1072957, ht := by decide },
  { original := ⟨83717, by norm_num⟩, p := 1072957, hp := Block83456.hp1072957, r := 897324, t := 151860, hrt := by decide, hc1 := Block83456.hc11072957, hpExp := Block83456.hpExp1072957, ht := by decide },
  { original := ⟨83718, by norm_num⟩, p := 1072961, hp := Block83456.hp1072961, r := 762653, t := 956596, hrt := by decide, hc1 := Block83456.hc11072961, hpExp := Block83456.hpExp1072961, ht := by decide },
  { original := ⟨83719, by norm_num⟩, p := 1072969, hp := Block83456.hp1072969, r := 2699, t := 851196, hrt := by decide, hc1 := Block83456.hc11072969, hpExp := Block83456.hpExp1072969, ht := by decide },
  { original := ⟨83720, by norm_num⟩, p := 1072969, hp := Block83456.hp1072969, r := 415577, t := 680484, hrt := by decide, hc1 := Block83456.hc11072969, hpExp := Block83456.hpExp1072969, ht := by decide },
  { original := ⟨83721, by norm_num⟩, p := 1072969, hp := Block83456.hp1072969, r := 664371, t := 614258, hrt := by decide, hc1 := Block83456.hc11072969, hpExp := Block83456.hpExp1072969, ht := by decide },
  { original := ⟨83722, by norm_num⟩, p := 1072991, hp := Block83456.hp1072991, r := 404992, t := 493820, hrt := by decide, hc1 := Block83456.hc11072991, hpExp := Block83456.hpExp1072991, ht := by decide },
  { original := ⟨83723, by norm_num⟩, p := 1072997, hp := Block83456.hp1072997, r := 1052146, t := 1009574, hrt := by decide, hc1 := Block83456.hc11072997, hpExp := Block83456.hpExp1072997, ht := by decide },
  { original := ⟨83724, by norm_num⟩, p := 1073077, hp := Block83456.hp1073077, r := 1007194, t := 480050, hrt := by decide, hc1 := Block83456.hc11073077, hpExp := Block83456.hpExp1073077, ht := by decide },
  { original := ⟨83725, by norm_num⟩, p := 1073089, hp := Block83456.hp1073089, r := 484340, t := 343990, hrt := by decide, hc1 := Block83456.hc11073089, hpExp := Block83456.hpExp1073089, ht := by decide },
  { original := ⟨83726, by norm_num⟩, p := 1073089, hp := Block83456.hp1073089, r := 500341, t := 839513, hrt := by decide, hc1 := Block83456.hc11073089, hpExp := Block83456.hpExp1073089, ht := by decide },
  { original := ⟨83727, by norm_num⟩, p := 1073089, hp := Block83456.hp1073089, r := 932648, t := 962675, hrt := by decide, hc1 := Block83456.hc11073089, hpExp := Block83456.hpExp1073089, ht := by decide },
  { original := ⟨83728, by norm_num⟩, p := 1073131, hp := Block83456.hp1073131, r := 446813, t := 761046, hrt := by decide, hc1 := Block83456.hc11073131, hpExp := Block83456.hpExp1073131, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime83456 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert83456 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert83456_original : CertSeq 83456 cert83456 := by intro i; fin_cases i <;> rfl

theorem cert83456_rawRoot (i : Fin 256) : rawEval (cert83456 i).p (cert83456 i).r = 0 := by
  exact cert_rawRoot (cert83456 i)

@[simp] theorem prime83456_absNorm (i : Fin 256) :
    (prime83456 i).asIdeal.absNorm = (cert83456 i).p := by
  simp [prime83456]

@[simp] theorem prime83456_inertiaDeg (i : Fin 256) :
    (prime83456 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime83456]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert83456_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert83456_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime83456_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime83456_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
