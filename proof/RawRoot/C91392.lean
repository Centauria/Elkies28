import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block91392
theorem hp1180819 : Nat.Prime 1180819 := by norm_num
theorem hc11180819 : (K28Cubic.c1 : ZMod 1180819) ≠ 0 := by decide
theorem hpExp1180819 : ¬ 1180819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1180819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1180847 : Nat.Prime 1180847 := by norm_num
theorem hc11180847 : (K28Cubic.c1 : ZMod 1180847) ≠ 0 := by decide
theorem hpExp1180847 : ¬ 1180847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1180847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1180849 : Nat.Prime 1180849 := by norm_num
theorem hc11180849 : (K28Cubic.c1 : ZMod 1180849) ≠ 0 := by decide
theorem hpExp1180849 : ¬ 1180849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1180849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1180859 : Nat.Prime 1180859 := by norm_num
theorem hc11180859 : (K28Cubic.c1 : ZMod 1180859) ≠ 0 := by decide
theorem hpExp1180859 : ¬ 1180859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1180859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1180873 : Nat.Prime 1180873 := by norm_num
theorem hc11180873 : (K28Cubic.c1 : ZMod 1180873) ≠ 0 := by decide
theorem hpExp1180873 : ¬ 1180873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1180873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1180877 : Nat.Prime 1180877 := by norm_num
theorem hc11180877 : (K28Cubic.c1 : ZMod 1180877) ≠ 0 := by decide
theorem hpExp1180877 : ¬ 1180877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1180877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1180901 : Nat.Prime 1180901 := by norm_num
theorem hc11180901 : (K28Cubic.c1 : ZMod 1180901) ≠ 0 := by decide
theorem hpExp1180901 : ¬ 1180901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1180901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1180903 : Nat.Prime 1180903 := by norm_num
theorem hc11180903 : (K28Cubic.c1 : ZMod 1180903) ≠ 0 := by decide
theorem hpExp1180903 : ¬ 1180903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1180903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1180913 : Nat.Prime 1180913 := by norm_num
theorem hc11180913 : (K28Cubic.c1 : ZMod 1180913) ≠ 0 := by decide
theorem hpExp1180913 : ¬ 1180913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1180913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1180931 : Nat.Prime 1180931 := by norm_num
theorem hc11180931 : (K28Cubic.c1 : ZMod 1180931) ≠ 0 := by decide
theorem hpExp1180931 : ¬ 1180931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1180931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1180937 : Nat.Prime 1180937 := by norm_num
theorem hc11180937 : (K28Cubic.c1 : ZMod 1180937) ≠ 0 := by decide
theorem hpExp1180937 : ¬ 1180937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1180937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1180951 : Nat.Prime 1180951 := by norm_num
theorem hc11180951 : (K28Cubic.c1 : ZMod 1180951) ≠ 0 := by decide
theorem hpExp1180951 : ¬ 1180951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1180951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1180987 : Nat.Prime 1180987 := by norm_num
theorem hc11180987 : (K28Cubic.c1 : ZMod 1180987) ≠ 0 := by decide
theorem hpExp1180987 : ¬ 1180987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1180987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1180997 : Nat.Prime 1180997 := by norm_num
theorem hc11180997 : (K28Cubic.c1 : ZMod 1180997) ≠ 0 := by decide
theorem hpExp1180997 : ¬ 1180997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1180997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1181023 : Nat.Prime 1181023 := by norm_num
theorem hc11181023 : (K28Cubic.c1 : ZMod 1181023) ≠ 0 := by decide
theorem hpExp1181023 : ¬ 1181023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1181023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1181039 : Nat.Prime 1181039 := by norm_num
theorem hc11181039 : (K28Cubic.c1 : ZMod 1181039) ≠ 0 := by decide
theorem hpExp1181039 : ¬ 1181039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1181039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1181051 : Nat.Prime 1181051 := by norm_num
theorem hc11181051 : (K28Cubic.c1 : ZMod 1181051) ≠ 0 := by decide
theorem hpExp1181051 : ¬ 1181051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1181051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1181053 : Nat.Prime 1181053 := by norm_num
theorem hc11181053 : (K28Cubic.c1 : ZMod 1181053) ≠ 0 := by decide
theorem hpExp1181053 : ¬ 1181053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1181053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1181057 : Nat.Prime 1181057 := by norm_num
theorem hc11181057 : (K28Cubic.c1 : ZMod 1181057) ≠ 0 := by decide
theorem hpExp1181057 : ¬ 1181057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1181057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1181099 : Nat.Prime 1181099 := by norm_num
theorem hc11181099 : (K28Cubic.c1 : ZMod 1181099) ≠ 0 := by decide
theorem hpExp1181099 : ¬ 1181099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1181099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1181137 : Nat.Prime 1181137 := by norm_num
theorem hc11181137 : (K28Cubic.c1 : ZMod 1181137) ≠ 0 := by decide
theorem hpExp1181137 : ¬ 1181137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1181137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1181149 : Nat.Prime 1181149 := by norm_num
theorem hc11181149 : (K28Cubic.c1 : ZMod 1181149) ≠ 0 := by decide
theorem hpExp1181149 : ¬ 1181149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1181149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1181171 : Nat.Prime 1181171 := by norm_num
theorem hc11181171 : (K28Cubic.c1 : ZMod 1181171) ≠ 0 := by decide
theorem hpExp1181171 : ¬ 1181171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1181171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1181183 : Nat.Prime 1181183 := by norm_num
theorem hc11181183 : (K28Cubic.c1 : ZMod 1181183) ≠ 0 := by decide
theorem hpExp1181183 : ¬ 1181183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1181183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1181203 : Nat.Prime 1181203 := by norm_num
theorem hc11181203 : (K28Cubic.c1 : ZMod 1181203) ≠ 0 := by decide
theorem hpExp1181203 : ¬ 1181203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1181203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1181237 : Nat.Prime 1181237 := by norm_num
theorem hc11181237 : (K28Cubic.c1 : ZMod 1181237) ≠ 0 := by decide
theorem hpExp1181237 : ¬ 1181237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1181237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1181263 : Nat.Prime 1181263 := by norm_num
theorem hc11181263 : (K28Cubic.c1 : ZMod 1181263) ≠ 0 := by decide
theorem hpExp1181263 : ¬ 1181263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1181263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1181267 : Nat.Prime 1181267 := by norm_num
theorem hc11181267 : (K28Cubic.c1 : ZMod 1181267) ≠ 0 := by decide
theorem hpExp1181267 : ¬ 1181267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1181267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1181269 : Nat.Prime 1181269 := by norm_num
theorem hc11181269 : (K28Cubic.c1 : ZMod 1181269) ≠ 0 := by decide
theorem hpExp1181269 : ¬ 1181269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1181269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1181309 : Nat.Prime 1181309 := by norm_num
theorem hc11181309 : (K28Cubic.c1 : ZMod 1181309) ≠ 0 := by decide
theorem hpExp1181309 : ¬ 1181309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1181309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1181311 : Nat.Prime 1181311 := by norm_num
theorem hc11181311 : (K28Cubic.c1 : ZMod 1181311) ≠ 0 := by decide
theorem hpExp1181311 : ¬ 1181311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1181311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1181437 : Nat.Prime 1181437 := by norm_num
theorem hc11181437 : (K28Cubic.c1 : ZMod 1181437) ≠ 0 := by decide
theorem hpExp1181437 : ¬ 1181437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1181437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1181443 : Nat.Prime 1181443 := by norm_num
theorem hc11181443 : (K28Cubic.c1 : ZMod 1181443) ≠ 0 := by decide
theorem hpExp1181443 : ¬ 1181443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1181443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1181461 : Nat.Prime 1181461 := by norm_num
theorem hc11181461 : (K28Cubic.c1 : ZMod 1181461) ≠ 0 := by decide
theorem hpExp1181461 : ¬ 1181461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1181461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1181471 : Nat.Prime 1181471 := by norm_num
theorem hc11181471 : (K28Cubic.c1 : ZMod 1181471) ≠ 0 := by decide
theorem hpExp1181471 : ¬ 1181471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1181471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1181519 : Nat.Prime 1181519 := by norm_num
theorem hc11181519 : (K28Cubic.c1 : ZMod 1181519) ≠ 0 := by decide
theorem hpExp1181519 : ¬ 1181519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1181519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1181527 : Nat.Prime 1181527 := by norm_num
theorem hc11181527 : (K28Cubic.c1 : ZMod 1181527) ≠ 0 := by decide
theorem hpExp1181527 : ¬ 1181527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1181527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1181549 : Nat.Prime 1181549 := by norm_num
theorem hc11181549 : (K28Cubic.c1 : ZMod 1181549) ≠ 0 := by decide
theorem hpExp1181549 : ¬ 1181549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1181549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1181561 : Nat.Prime 1181561 := by norm_num
theorem hc11181561 : (K28Cubic.c1 : ZMod 1181561) ≠ 0 := by decide
theorem hpExp1181561 : ¬ 1181561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1181561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1181581 : Nat.Prime 1181581 := by norm_num
theorem hc11181581 : (K28Cubic.c1 : ZMod 1181581) ≠ 0 := by decide
theorem hpExp1181581 : ¬ 1181581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1181581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1181681 : Nat.Prime 1181681 := by norm_num
theorem hc11181681 : (K28Cubic.c1 : ZMod 1181681) ≠ 0 := by decide
theorem hpExp1181681 : ¬ 1181681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1181681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1181699 : Nat.Prime 1181699 := by norm_num
theorem hc11181699 : (K28Cubic.c1 : ZMod 1181699) ≠ 0 := by decide
theorem hpExp1181699 : ¬ 1181699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1181699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1181701 : Nat.Prime 1181701 := by norm_num
theorem hc11181701 : (K28Cubic.c1 : ZMod 1181701) ≠ 0 := by decide
theorem hpExp1181701 : ¬ 1181701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1181701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1181723 : Nat.Prime 1181723 := by norm_num
theorem hc11181723 : (K28Cubic.c1 : ZMod 1181723) ≠ 0 := by decide
theorem hpExp1181723 : ¬ 1181723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1181723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1181729 : Nat.Prime 1181729 := by norm_num
theorem hc11181729 : (K28Cubic.c1 : ZMod 1181729) ≠ 0 := by decide
theorem hpExp1181729 : ¬ 1181729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1181729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1181731 : Nat.Prime 1181731 := by norm_num
theorem hc11181731 : (K28Cubic.c1 : ZMod 1181731) ≠ 0 := by decide
theorem hpExp1181731 : ¬ 1181731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1181731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1181759 : Nat.Prime 1181759 := by norm_num
theorem hc11181759 : (K28Cubic.c1 : ZMod 1181759) ≠ 0 := by decide
theorem hpExp1181759 : ¬ 1181759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1181759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1181771 : Nat.Prime 1181771 := by norm_num
theorem hc11181771 : (K28Cubic.c1 : ZMod 1181771) ≠ 0 := by decide
theorem hpExp1181771 : ¬ 1181771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1181771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1181773 : Nat.Prime 1181773 := by norm_num
theorem hc11181773 : (K28Cubic.c1 : ZMod 1181773) ≠ 0 := by decide
theorem hpExp1181773 : ¬ 1181773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1181773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1181839 : Nat.Prime 1181839 := by norm_num
theorem hc11181839 : (K28Cubic.c1 : ZMod 1181839) ≠ 0 := by decide
theorem hpExp1181839 : ¬ 1181839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1181839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1181893 : Nat.Prime 1181893 := by norm_num
theorem hc11181893 : (K28Cubic.c1 : ZMod 1181893) ≠ 0 := by decide
theorem hpExp1181893 : ¬ 1181893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1181893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1181897 : Nat.Prime 1181897 := by norm_num
theorem hc11181897 : (K28Cubic.c1 : ZMod 1181897) ≠ 0 := by decide
theorem hpExp1181897 : ¬ 1181897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1181897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1181911 : Nat.Prime 1181911 := by norm_num
theorem hc11181911 : (K28Cubic.c1 : ZMod 1181911) ≠ 0 := by decide
theorem hpExp1181911 : ¬ 1181911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1181911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1181923 : Nat.Prime 1181923 := by norm_num
theorem hc11181923 : (K28Cubic.c1 : ZMod 1181923) ≠ 0 := by decide
theorem hpExp1181923 : ¬ 1181923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1181923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1181969 : Nat.Prime 1181969 := by norm_num
theorem hc11181969 : (K28Cubic.c1 : ZMod 1181969) ≠ 0 := by decide
theorem hpExp1181969 : ¬ 1181969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1181969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1181981 : Nat.Prime 1181981 := by norm_num
theorem hc11181981 : (K28Cubic.c1 : ZMod 1181981) ≠ 0 := by decide
theorem hpExp1181981 : ¬ 1181981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1181981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1181987 : Nat.Prime 1181987 := by norm_num
theorem hc11181987 : (K28Cubic.c1 : ZMod 1181987) ≠ 0 := by decide
theorem hpExp1181987 : ¬ 1181987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1181987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1182007 : Nat.Prime 1182007 := by norm_num
theorem hc11182007 : (K28Cubic.c1 : ZMod 1182007) ≠ 0 := by decide
theorem hpExp1182007 : ¬ 1182007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1182007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1182023 : Nat.Prime 1182023 := by norm_num
theorem hc11182023 : (K28Cubic.c1 : ZMod 1182023) ≠ 0 := by decide
theorem hpExp1182023 : ¬ 1182023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1182023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1182031 : Nat.Prime 1182031 := by norm_num
theorem hc11182031 : (K28Cubic.c1 : ZMod 1182031) ≠ 0 := by decide
theorem hpExp1182031 : ¬ 1182031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1182031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1182043 : Nat.Prime 1182043 := by norm_num
theorem hc11182043 : (K28Cubic.c1 : ZMod 1182043) ≠ 0 := by decide
theorem hpExp1182043 : ¬ 1182043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1182043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1182133 : Nat.Prime 1182133 := by norm_num
theorem hc11182133 : (K28Cubic.c1 : ZMod 1182133) ≠ 0 := by decide
theorem hpExp1182133 : ¬ 1182133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1182133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1182143 : Nat.Prime 1182143 := by norm_num
theorem hc11182143 : (K28Cubic.c1 : ZMod 1182143) ≠ 0 := by decide
theorem hpExp1182143 : ¬ 1182143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1182143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1182157 : Nat.Prime 1182157 := by norm_num
theorem hc11182157 : (K28Cubic.c1 : ZMod 1182157) ≠ 0 := by decide
theorem hpExp1182157 : ¬ 1182157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1182157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1182211 : Nat.Prime 1182211 := by norm_num
theorem hc11182211 : (K28Cubic.c1 : ZMod 1182211) ≠ 0 := by decide
theorem hpExp1182211 : ¬ 1182211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1182211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1182253 : Nat.Prime 1182253 := by norm_num
theorem hc11182253 : (K28Cubic.c1 : ZMod 1182253) ≠ 0 := by decide
theorem hpExp1182253 : ¬ 1182253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1182253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1182287 : Nat.Prime 1182287 := by norm_num
theorem hc11182287 : (K28Cubic.c1 : ZMod 1182287) ≠ 0 := by decide
theorem hpExp1182287 : ¬ 1182287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1182287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1182289 : Nat.Prime 1182289 := by norm_num
theorem hc11182289 : (K28Cubic.c1 : ZMod 1182289) ≠ 0 := by decide
theorem hpExp1182289 : ¬ 1182289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1182289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1182341 : Nat.Prime 1182341 := by norm_num
theorem hc11182341 : (K28Cubic.c1 : ZMod 1182341) ≠ 0 := by decide
theorem hpExp1182341 : ¬ 1182341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1182341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1182347 : Nat.Prime 1182347 := by norm_num
theorem hc11182347 : (K28Cubic.c1 : ZMod 1182347) ≠ 0 := by decide
theorem hpExp1182347 : ¬ 1182347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1182347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1182353 : Nat.Prime 1182353 := by norm_num
theorem hc11182353 : (K28Cubic.c1 : ZMod 1182353) ≠ 0 := by decide
theorem hpExp1182353 : ¬ 1182353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1182353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1182397 : Nat.Prime 1182397 := by norm_num
theorem hc11182397 : (K28Cubic.c1 : ZMod 1182397) ≠ 0 := by decide
theorem hpExp1182397 : ¬ 1182397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1182397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1182403 : Nat.Prime 1182403 := by norm_num
theorem hc11182403 : (K28Cubic.c1 : ZMod 1182403) ≠ 0 := by decide
theorem hpExp1182403 : ¬ 1182403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1182403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1182413 : Nat.Prime 1182413 := by norm_num
theorem hc11182413 : (K28Cubic.c1 : ZMod 1182413) ≠ 0 := by decide
theorem hpExp1182413 : ¬ 1182413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1182413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1182421 : Nat.Prime 1182421 := by norm_num
theorem hc11182421 : (K28Cubic.c1 : ZMod 1182421) ≠ 0 := by decide
theorem hpExp1182421 : ¬ 1182421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1182421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1182431 : Nat.Prime 1182431 := by norm_num
theorem hc11182431 : (K28Cubic.c1 : ZMod 1182431) ≠ 0 := by decide
theorem hpExp1182431 : ¬ 1182431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1182431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1182463 : Nat.Prime 1182463 := by norm_num
theorem hc11182463 : (K28Cubic.c1 : ZMod 1182463) ≠ 0 := by decide
theorem hpExp1182463 : ¬ 1182463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1182463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1182479 : Nat.Prime 1182479 := by norm_num
theorem hc11182479 : (K28Cubic.c1 : ZMod 1182479) ≠ 0 := by decide
theorem hpExp1182479 : ¬ 1182479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1182479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1182487 : Nat.Prime 1182487 := by norm_num
theorem hc11182487 : (K28Cubic.c1 : ZMod 1182487) ≠ 0 := by decide
theorem hpExp1182487 : ¬ 1182487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1182487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1182491 : Nat.Prime 1182491 := by norm_num
theorem hc11182491 : (K28Cubic.c1 : ZMod 1182491) ≠ 0 := by decide
theorem hpExp1182491 : ¬ 1182491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1182491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1182509 : Nat.Prime 1182509 := by norm_num
theorem hc11182509 : (K28Cubic.c1 : ZMod 1182509) ≠ 0 := by decide
theorem hpExp1182509 : ¬ 1182509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1182509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1182521 : Nat.Prime 1182521 := by norm_num
theorem hc11182521 : (K28Cubic.c1 : ZMod 1182521) ≠ 0 := by decide
theorem hpExp1182521 : ¬ 1182521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1182521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1182539 : Nat.Prime 1182539 := by norm_num
theorem hc11182539 : (K28Cubic.c1 : ZMod 1182539) ≠ 0 := by decide
theorem hpExp1182539 : ¬ 1182539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1182539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1182547 : Nat.Prime 1182547 := by norm_num
theorem hc11182547 : (K28Cubic.c1 : ZMod 1182547) ≠ 0 := by decide
theorem hpExp1182547 : ¬ 1182547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1182547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1182581 : Nat.Prime 1182581 := by norm_num
theorem hc11182581 : (K28Cubic.c1 : ZMod 1182581) ≠ 0 := by decide
theorem hpExp1182581 : ¬ 1182581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1182581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1182593 : Nat.Prime 1182593 := by norm_num
theorem hc11182593 : (K28Cubic.c1 : ZMod 1182593) ≠ 0 := by decide
theorem hpExp1182593 : ¬ 1182593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1182593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1182611 : Nat.Prime 1182611 := by norm_num
theorem hc11182611 : (K28Cubic.c1 : ZMod 1182611) ≠ 0 := by decide
theorem hpExp1182611 : ¬ 1182611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1182611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1182677 : Nat.Prime 1182677 := by norm_num
theorem hc11182677 : (K28Cubic.c1 : ZMod 1182677) ≠ 0 := by decide
theorem hpExp1182677 : ¬ 1182677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1182677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1182697 : Nat.Prime 1182697 := by norm_num
theorem hc11182697 : (K28Cubic.c1 : ZMod 1182697) ≠ 0 := by decide
theorem hpExp1182697 : ¬ 1182697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1182697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1182703 : Nat.Prime 1182703 := by norm_num
theorem hc11182703 : (K28Cubic.c1 : ZMod 1182703) ≠ 0 := by decide
theorem hpExp1182703 : ¬ 1182703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1182703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1182739 : Nat.Prime 1182739 := by norm_num
theorem hc11182739 : (K28Cubic.c1 : ZMod 1182739) ≠ 0 := by decide
theorem hpExp1182739 : ¬ 1182739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1182739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1182757 : Nat.Prime 1182757 := by norm_num
theorem hc11182757 : (K28Cubic.c1 : ZMod 1182757) ≠ 0 := by decide
theorem hpExp1182757 : ¬ 1182757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1182757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1182763 : Nat.Prime 1182763 := by norm_num
theorem hc11182763 : (K28Cubic.c1 : ZMod 1182763) ≠ 0 := by decide
theorem hpExp1182763 : ¬ 1182763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1182763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1182781 : Nat.Prime 1182781 := by norm_num
theorem hc11182781 : (K28Cubic.c1 : ZMod 1182781) ≠ 0 := by decide
theorem hpExp1182781 : ¬ 1182781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1182781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1182787 : Nat.Prime 1182787 := by norm_num
theorem hc11182787 : (K28Cubic.c1 : ZMod 1182787) ≠ 0 := by decide
theorem hpExp1182787 : ¬ 1182787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1182787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1182817 : Nat.Prime 1182817 := by norm_num
theorem hc11182817 : (K28Cubic.c1 : ZMod 1182817) ≠ 0 := by decide
theorem hpExp1182817 : ¬ 1182817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1182817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1182847 : Nat.Prime 1182847 := by norm_num
theorem hc11182847 : (K28Cubic.c1 : ZMod 1182847) ≠ 0 := by decide
theorem hpExp1182847 : ¬ 1182847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1182847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1182869 : Nat.Prime 1182869 := by norm_num
theorem hc11182869 : (K28Cubic.c1 : ZMod 1182869) ≠ 0 := by decide
theorem hpExp1182869 : ¬ 1182869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1182869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1182901 : Nat.Prime 1182901 := by norm_num
theorem hc11182901 : (K28Cubic.c1 : ZMod 1182901) ≠ 0 := by decide
theorem hpExp1182901 : ¬ 1182901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1182901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1182917 : Nat.Prime 1182917 := by norm_num
theorem hc11182917 : (K28Cubic.c1 : ZMod 1182917) ≠ 0 := by decide
theorem hpExp1182917 : ¬ 1182917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1182917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1182919 : Nat.Prime 1182919 := by norm_num
theorem hc11182919 : (K28Cubic.c1 : ZMod 1182919) ≠ 0 := by decide
theorem hpExp1182919 : ¬ 1182919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1182919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1182947 : Nat.Prime 1182947 := by norm_num
theorem hc11182947 : (K28Cubic.c1 : ZMod 1182947) ≠ 0 := by decide
theorem hpExp1182947 : ¬ 1182947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1182947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1182989 : Nat.Prime 1182989 := by norm_num
theorem hc11182989 : (K28Cubic.c1 : ZMod 1182989) ≠ 0 := by decide
theorem hpExp1182989 : ¬ 1182989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1182989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1183003 : Nat.Prime 1183003 := by norm_num
theorem hc11183003 : (K28Cubic.c1 : ZMod 1183003) ≠ 0 := by decide
theorem hpExp1183003 : ¬ 1183003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1183003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1183027 : Nat.Prime 1183027 := by norm_num
theorem hc11183027 : (K28Cubic.c1 : ZMod 1183027) ≠ 0 := by decide
theorem hpExp1183027 : ¬ 1183027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1183027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1183031 : Nat.Prime 1183031 := by norm_num
theorem hc11183031 : (K28Cubic.c1 : ZMod 1183031) ≠ 0 := by decide
theorem hpExp1183031 : ¬ 1183031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1183031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1183057 : Nat.Prime 1183057 := by norm_num
theorem hc11183057 : (K28Cubic.c1 : ZMod 1183057) ≠ 0 := by decide
theorem hpExp1183057 : ¬ 1183057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1183057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1183079 : Nat.Prime 1183079 := by norm_num
theorem hc11183079 : (K28Cubic.c1 : ZMod 1183079) ≠ 0 := by decide
theorem hpExp1183079 : ¬ 1183079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1183079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1183093 : Nat.Prime 1183093 := by norm_num
theorem hc11183093 : (K28Cubic.c1 : ZMod 1183093) ≠ 0 := by decide
theorem hpExp1183093 : ¬ 1183093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1183093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1183123 : Nat.Prime 1183123 := by norm_num
theorem hc11183123 : (K28Cubic.c1 : ZMod 1183123) ≠ 0 := by decide
theorem hpExp1183123 : ¬ 1183123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1183123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1183141 : Nat.Prime 1183141 := by norm_num
theorem hc11183141 : (K28Cubic.c1 : ZMod 1183141) ≠ 0 := by decide
theorem hpExp1183141 : ¬ 1183141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1183141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1183157 : Nat.Prime 1183157 := by norm_num
theorem hc11183157 : (K28Cubic.c1 : ZMod 1183157) ≠ 0 := by decide
theorem hpExp1183157 : ¬ 1183157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1183157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1183201 : Nat.Prime 1183201 := by norm_num
theorem hc11183201 : (K28Cubic.c1 : ZMod 1183201) ≠ 0 := by decide
theorem hpExp1183201 : ¬ 1183201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1183201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1183213 : Nat.Prime 1183213 := by norm_num
theorem hc11183213 : (K28Cubic.c1 : ZMod 1183213) ≠ 0 := by decide
theorem hpExp1183213 : ¬ 1183213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1183213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1183241 : Nat.Prime 1183241 := by norm_num
theorem hc11183241 : (K28Cubic.c1 : ZMod 1183241) ≠ 0 := by decide
theorem hpExp1183241 : ¬ 1183241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1183241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1183261 : Nat.Prime 1183261 := by norm_num
theorem hc11183261 : (K28Cubic.c1 : ZMod 1183261) ≠ 0 := by decide
theorem hpExp1183261 : ¬ 1183261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1183261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1183267 : Nat.Prime 1183267 := by norm_num
theorem hc11183267 : (K28Cubic.c1 : ZMod 1183267) ≠ 0 := by decide
theorem hpExp1183267 : ¬ 1183267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1183267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1183279 : Nat.Prime 1183279 := by norm_num
theorem hc11183279 : (K28Cubic.c1 : ZMod 1183279) ≠ 0 := by decide
theorem hpExp1183279 : ¬ 1183279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1183279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1183333 : Nat.Prime 1183333 := by norm_num
theorem hc11183333 : (K28Cubic.c1 : ZMod 1183333) ≠ 0 := by decide
theorem hpExp1183333 : ¬ 1183333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1183333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1183337 : Nat.Prime 1183337 := by norm_num
theorem hc11183337 : (K28Cubic.c1 : ZMod 1183337) ≠ 0 := by decide
theorem hpExp1183337 : ¬ 1183337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1183337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1183349 : Nat.Prime 1183349 := by norm_num
theorem hc11183349 : (K28Cubic.c1 : ZMod 1183349) ≠ 0 := by decide
theorem hpExp1183349 : ¬ 1183349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1183349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1183393 : Nat.Prime 1183393 := by norm_num
theorem hc11183393 : (K28Cubic.c1 : ZMod 1183393) ≠ 0 := by decide
theorem hpExp1183393 : ¬ 1183393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1183393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1183397 : Nat.Prime 1183397 := by norm_num
theorem hc11183397 : (K28Cubic.c1 : ZMod 1183397) ≠ 0 := by decide
theorem hpExp1183397 : ¬ 1183397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1183397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1183409 : Nat.Prime 1183409 := by norm_num
theorem hc11183409 : (K28Cubic.c1 : ZMod 1183409) ≠ 0 := by decide
theorem hpExp1183409 : ¬ 1183409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1183409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1183423 : Nat.Prime 1183423 := by norm_num
theorem hc11183423 : (K28Cubic.c1 : ZMod 1183423) ≠ 0 := by decide
theorem hpExp1183423 : ¬ 1183423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1183423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1183447 : Nat.Prime 1183447 := by norm_num
theorem hc11183447 : (K28Cubic.c1 : ZMod 1183447) ≠ 0 := by decide
theorem hpExp1183447 : ¬ 1183447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1183447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1183451 : Nat.Prime 1183451 := by norm_num
theorem hc11183451 : (K28Cubic.c1 : ZMod 1183451) ≠ 0 := by decide
theorem hpExp1183451 : ¬ 1183451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1183451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1183471 : Nat.Prime 1183471 := by norm_num
theorem hc11183471 : (K28Cubic.c1 : ZMod 1183471) ≠ 0 := by decide
theorem hpExp1183471 : ¬ 1183471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1183471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1183537 : Nat.Prime 1183537 := by norm_num
theorem hc11183537 : (K28Cubic.c1 : ZMod 1183537) ≠ 0 := by decide
theorem hpExp1183537 : ¬ 1183537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1183537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1183541 : Nat.Prime 1183541 := by norm_num
theorem hc11183541 : (K28Cubic.c1 : ZMod 1183541) ≠ 0 := by decide
theorem hpExp1183541 : ¬ 1183541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1183541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1183571 : Nat.Prime 1183571 := by norm_num
theorem hc11183571 : (K28Cubic.c1 : ZMod 1183571) ≠ 0 := by decide
theorem hpExp1183571 : ¬ 1183571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1183571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1183579 : Nat.Prime 1183579 := by norm_num
theorem hc11183579 : (K28Cubic.c1 : ZMod 1183579) ≠ 0 := by decide
theorem hpExp1183579 : ¬ 1183579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1183579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1183697 : Nat.Prime 1183697 := by norm_num
theorem hc11183697 : (K28Cubic.c1 : ZMod 1183697) ≠ 0 := by decide
theorem hpExp1183697 : ¬ 1183697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1183697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1183709 : Nat.Prime 1183709 := by norm_num
theorem hc11183709 : (K28Cubic.c1 : ZMod 1183709) ≠ 0 := by decide
theorem hpExp1183709 : ¬ 1183709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1183709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1183733 : Nat.Prime 1183733 := by norm_num
theorem hc11183733 : (K28Cubic.c1 : ZMod 1183733) ≠ 0 := by decide
theorem hpExp1183733 : ¬ 1183733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1183733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1183739 : Nat.Prime 1183739 := by norm_num
theorem hc11183739 : (K28Cubic.c1 : ZMod 1183739) ≠ 0 := by decide
theorem hpExp1183739 : ¬ 1183739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1183739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1183759 : Nat.Prime 1183759 := by norm_num
theorem hc11183759 : (K28Cubic.c1 : ZMod 1183759) ≠ 0 := by decide
theorem hpExp1183759 : ¬ 1183759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1183759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1183769 : Nat.Prime 1183769 := by norm_num
theorem hc11183769 : (K28Cubic.c1 : ZMod 1183769) ≠ 0 := by decide
theorem hpExp1183769 : ¬ 1183769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1183769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1183771 : Nat.Prime 1183771 := by norm_num
theorem hc11183771 : (K28Cubic.c1 : ZMod 1183771) ≠ 0 := by decide
theorem hpExp1183771 : ¬ 1183771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1183771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1183811 : Nat.Prime 1183811 := by norm_num
theorem hc11183811 : (K28Cubic.c1 : ZMod 1183811) ≠ 0 := by decide
theorem hpExp1183811 : ¬ 1183811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1183811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1183813 : Nat.Prime 1183813 := by norm_num
theorem hc11183813 : (K28Cubic.c1 : ZMod 1183813) ≠ 0 := by decide
theorem hpExp1183813 : ¬ 1183813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1183813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1183837 : Nat.Prime 1183837 := by norm_num
theorem hc11183837 : (K28Cubic.c1 : ZMod 1183837) ≠ 0 := by decide
theorem hpExp1183837 : ¬ 1183837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1183837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1183843 : Nat.Prime 1183843 := by norm_num
theorem hc11183843 : (K28Cubic.c1 : ZMod 1183843) ≠ 0 := by decide
theorem hpExp1183843 : ¬ 1183843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1183843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1183877 : Nat.Prime 1183877 := by norm_num
theorem hc11183877 : (K28Cubic.c1 : ZMod 1183877) ≠ 0 := by decide
theorem hpExp1183877 : ¬ 1183877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1183877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1183913 : Nat.Prime 1183913 := by norm_num
theorem hc11183913 : (K28Cubic.c1 : ZMod 1183913) ≠ 0 := by decide
theorem hpExp1183913 : ¬ 1183913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1183913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1183933 : Nat.Prime 1183933 := by norm_num
theorem hc11183933 : (K28Cubic.c1 : ZMod 1183933) ≠ 0 := by decide
theorem hpExp1183933 : ¬ 1183933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1183933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1183939 : Nat.Prime 1183939 := by norm_num
theorem hc11183939 : (K28Cubic.c1 : ZMod 1183939) ≠ 0 := by decide
theorem hpExp1183939 : ¬ 1183939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1183939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1183943 : Nat.Prime 1183943 := by norm_num
theorem hc11183943 : (K28Cubic.c1 : ZMod 1183943) ≠ 0 := by decide
theorem hpExp1183943 : ¬ 1183943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1183943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1183951 : Nat.Prime 1183951 := by norm_num
theorem hc11183951 : (K28Cubic.c1 : ZMod 1183951) ≠ 0 := by decide
theorem hpExp1183951 : ¬ 1183951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1183951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1183969 : Nat.Prime 1183969 := by norm_num
theorem hc11183969 : (K28Cubic.c1 : ZMod 1183969) ≠ 0 := by decide
theorem hpExp1183969 : ¬ 1183969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1183969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1183981 : Nat.Prime 1183981 := by norm_num
theorem hc11183981 : (K28Cubic.c1 : ZMod 1183981) ≠ 0 := by decide
theorem hpExp1183981 : ¬ 1183981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1183981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1184003 : Nat.Prime 1184003 := by norm_num
theorem hc11184003 : (K28Cubic.c1 : ZMod 1184003) ≠ 0 := by decide
theorem hpExp1184003 : ¬ 1184003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1184003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1184011 : Nat.Prime 1184011 := by norm_num
theorem hc11184011 : (K28Cubic.c1 : ZMod 1184011) ≠ 0 := by decide
theorem hpExp1184011 : ¬ 1184011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1184011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1184059 : Nat.Prime 1184059 := by norm_num
theorem hc11184059 : (K28Cubic.c1 : ZMod 1184059) ≠ 0 := by decide
theorem hpExp1184059 : ¬ 1184059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1184059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1184077 : Nat.Prime 1184077 := by norm_num
theorem hc11184077 : (K28Cubic.c1 : ZMod 1184077) ≠ 0 := by decide
theorem hpExp1184077 : ¬ 1184077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1184077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1184083 : Nat.Prime 1184083 := by norm_num
theorem hc11184083 : (K28Cubic.c1 : ZMod 1184083) ≠ 0 := by decide
theorem hpExp1184083 : ¬ 1184083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1184083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1184093 : Nat.Prime 1184093 := by norm_num
theorem hc11184093 : (K28Cubic.c1 : ZMod 1184093) ≠ 0 := by decide
theorem hpExp1184093 : ¬ 1184093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1184093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1184119 : Nat.Prime 1184119 := by norm_num
theorem hc11184119 : (K28Cubic.c1 : ZMod 1184119) ≠ 0 := by decide
theorem hpExp1184119 : ¬ 1184119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1184119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1184129 : Nat.Prime 1184129 := by norm_num
theorem hc11184129 : (K28Cubic.c1 : ZMod 1184129) ≠ 0 := by decide
theorem hpExp1184129 : ¬ 1184129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1184129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1184143 : Nat.Prime 1184143 := by norm_num
theorem hc11184143 : (K28Cubic.c1 : ZMod 1184143) ≠ 0 := by decide
theorem hpExp1184143 : ¬ 1184143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1184143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1184149 : Nat.Prime 1184149 := by norm_num
theorem hc11184149 : (K28Cubic.c1 : ZMod 1184149) ≠ 0 := by decide
theorem hpExp1184149 : ¬ 1184149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1184149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1184171 : Nat.Prime 1184171 := by norm_num
theorem hc11184171 : (K28Cubic.c1 : ZMod 1184171) ≠ 0 := by decide
theorem hpExp1184171 : ¬ 1184171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1184171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1184173 : Nat.Prime 1184173 := by norm_num
theorem hc11184173 : (K28Cubic.c1 : ZMod 1184173) ≠ 0 := by decide
theorem hpExp1184173 : ¬ 1184173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1184173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1184207 : Nat.Prime 1184207 := by norm_num
theorem hc11184207 : (K28Cubic.c1 : ZMod 1184207) ≠ 0 := by decide
theorem hpExp1184207 : ¬ 1184207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1184207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1184243 : Nat.Prime 1184243 := by norm_num
theorem hc11184243 : (K28Cubic.c1 : ZMod 1184243) ≠ 0 := by decide
theorem hpExp1184243 : ¬ 1184243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1184243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1184291 : Nat.Prime 1184291 := by norm_num
theorem hc11184291 : (K28Cubic.c1 : ZMod 1184291) ≠ 0 := by decide
theorem hpExp1184291 : ¬ 1184291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1184291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1184299 : Nat.Prime 1184299 := by norm_num
theorem hc11184299 : (K28Cubic.c1 : ZMod 1184299) ≠ 0 := by decide
theorem hpExp1184299 : ¬ 1184299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1184299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1184303 : Nat.Prime 1184303 := by norm_num
theorem hc11184303 : (K28Cubic.c1 : ZMod 1184303) ≠ 0 := by decide
theorem hpExp1184303 : ¬ 1184303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1184303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1184317 : Nat.Prime 1184317 := by norm_num
theorem hc11184317 : (K28Cubic.c1 : ZMod 1184317) ≠ 0 := by decide
theorem hpExp1184317 : ¬ 1184317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1184317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1184329 : Nat.Prime 1184329 := by norm_num
theorem hc11184329 : (K28Cubic.c1 : ZMod 1184329) ≠ 0 := by decide
theorem hpExp1184329 : ¬ 1184329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1184329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1184347 : Nat.Prime 1184347 := by norm_num
theorem hc11184347 : (K28Cubic.c1 : ZMod 1184347) ≠ 0 := by decide
theorem hpExp1184347 : ¬ 1184347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1184347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1184357 : Nat.Prime 1184357 := by norm_num
theorem hc11184357 : (K28Cubic.c1 : ZMod 1184357) ≠ 0 := by decide
theorem hpExp1184357 : ¬ 1184357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1184357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1184363 : Nat.Prime 1184363 := by norm_num
theorem hc11184363 : (K28Cubic.c1 : ZMod 1184363) ≠ 0 := by decide
theorem hpExp1184363 : ¬ 1184363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1184363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1184369 : Nat.Prime 1184369 := by norm_num
theorem hc11184369 : (K28Cubic.c1 : ZMod 1184369) ≠ 0 := by decide
theorem hpExp1184369 : ¬ 1184369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1184369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1184377 : Nat.Prime 1184377 := by norm_num
theorem hc11184377 : (K28Cubic.c1 : ZMod 1184377) ≠ 0 := by decide
theorem hpExp1184377 : ¬ 1184377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1184377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1184399 : Nat.Prime 1184399 := by norm_num
theorem hc11184399 : (K28Cubic.c1 : ZMod 1184399) ≠ 0 := by decide
theorem hpExp1184399 : ¬ 1184399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1184399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block91392

/-- Raw-root certificates 91392 through 91647; original columns are stored explicitly. -/
def cert91392 : Fin 256 → RootCert := ![
  { original := ⟨91409, by norm_num⟩, p := 1180819, hp := Block91392.hp1180819, r := 902502, t := 259095, hrt := by decide, hc1 := Block91392.hc11180819, hpExp := Block91392.hpExp1180819, ht := by decide },
  { original := ⟨91410, by norm_num⟩, p := 1180847, hp := Block91392.hp1180847, r := 553203, t := 576788, hrt := by decide, hc1 := Block91392.hc11180847, hpExp := Block91392.hpExp1180847, ht := by decide },
  { original := ⟨91411, by norm_num⟩, p := 1180847, hp := Block91392.hp1180847, r := 641104, t := 274373, hrt := by decide, hc1 := Block91392.hc11180847, hpExp := Block91392.hpExp1180847, ht := by decide },
  { original := ⟨91412, by norm_num⟩, p := 1180847, hp := Block91392.hp1180847, r := 1063035, t := 329686, hrt := by decide, hc1 := Block91392.hc11180847, hpExp := Block91392.hpExp1180847, ht := by decide },
  { original := ⟨91413, by norm_num⟩, p := 1180849, hp := Block91392.hp1180849, r := 118072, t := 18020, hrt := by decide, hc1 := Block91392.hc11180849, hpExp := Block91392.hpExp1180849, ht := by decide },
  { original := ⟨91414, by norm_num⟩, p := 1180859, hp := Block91392.hp1180859, r := 245627, t := 109676, hrt := by decide, hc1 := Block91392.hc11180859, hpExp := Block91392.hpExp1180859, ht := by decide },
  { original := ⟨91415, by norm_num⟩, p := 1180873, hp := Block91392.hp1180873, r := 564901, t := 1072082, hrt := by decide, hc1 := Block91392.hc11180873, hpExp := Block91392.hpExp1180873, ht := by decide },
  { original := ⟨91416, by norm_num⟩, p := 1180877, hp := Block91392.hp1180877, r := 203564, t := 805384, hrt := by decide, hc1 := Block91392.hc11180877, hpExp := Block91392.hpExp1180877, ht := by decide },
  { original := ⟨91417, by norm_num⟩, p := 1180901, hp := Block91392.hp1180901, r := 205066, t := 929639, hrt := by decide, hc1 := Block91392.hc11180901, hpExp := Block91392.hpExp1180901, ht := by decide },
  { original := ⟨91418, by norm_num⟩, p := 1180901, hp := Block91392.hp1180901, r := 570797, t := 52357, hrt := by decide, hc1 := Block91392.hc11180901, hpExp := Block91392.hpExp1180901, ht := by decide },
  { original := ⟨91419, by norm_num⟩, p := 1180901, hp := Block91392.hp1180901, r := 772847, t := 198905, hrt := by decide, hc1 := Block91392.hc11180901, hpExp := Block91392.hpExp1180901, ht := by decide },
  { original := ⟨91420, by norm_num⟩, p := 1180903, hp := Block91392.hp1180903, r := 404535, t := 1024763, hrt := by decide, hc1 := Block91392.hc11180903, hpExp := Block91392.hpExp1180903, ht := by decide },
  { original := ⟨91421, by norm_num⟩, p := 1180913, hp := Block91392.hp1180913, r := 592554, t := 667748, hrt := by decide, hc1 := Block91392.hc11180913, hpExp := Block91392.hpExp1180913, ht := by decide },
  { original := ⟨91422, by norm_num⟩, p := 1180931, hp := Block91392.hp1180931, r := 135572, t := 969639, hrt := by decide, hc1 := Block91392.hc11180931, hpExp := Block91392.hpExp1180931, ht := by decide },
  { original := ⟨91423, by norm_num⟩, p := 1180931, hp := Block91392.hp1180931, r := 502885, t := 1140832, hrt := by decide, hc1 := Block91392.hc11180931, hpExp := Block91392.hpExp1180931, ht := by decide },
  { original := ⟨91424, by norm_num⟩, p := 1180931, hp := Block91392.hp1180931, r := 893285, t := 251391, hrt := by decide, hc1 := Block91392.hc11180931, hpExp := Block91392.hpExp1180931, ht := by decide },
  { original := ⟨91425, by norm_num⟩, p := 1180937, hp := Block91392.hp1180937, r := 694496, t := 405887, hrt := by decide, hc1 := Block91392.hc11180937, hpExp := Block91392.hpExp1180937, ht := by decide },
  { original := ⟨91426, by norm_num⟩, p := 1180937, hp := Block91392.hp1180937, r := 758058, t := 849187, hrt := by decide, hc1 := Block91392.hc11180937, hpExp := Block91392.hpExp1180937, ht := by decide },
  { original := ⟨91427, by norm_num⟩, p := 1180937, hp := Block91392.hp1180937, r := 867887, t := 1106800, hrt := by decide, hc1 := Block91392.hc11180937, hpExp := Block91392.hpExp1180937, ht := by decide },
  { original := ⟨91428, by norm_num⟩, p := 1180951, hp := Block91392.hp1180951, r := 993735, t := 71672, hrt := by decide, hc1 := Block91392.hc11180951, hpExp := Block91392.hpExp1180951, ht := by decide },
  { original := ⟨91429, by norm_num⟩, p := 1180987, hp := Block91392.hp1180987, r := 179160, t := 59210, hrt := by decide, hc1 := Block91392.hc11180987, hpExp := Block91392.hpExp1180987, ht := by decide },
  { original := ⟨91430, by norm_num⟩, p := 1180987, hp := Block91392.hp1180987, r := 992363, t := 952003, hrt := by decide, hc1 := Block91392.hc11180987, hpExp := Block91392.hpExp1180987, ht := by decide },
  { original := ⟨91431, by norm_num⟩, p := 1180987, hp := Block91392.hp1180987, r := 1077794, t := 169774, hrt := by decide, hc1 := Block91392.hc11180987, hpExp := Block91392.hpExp1180987, ht := by decide },
  { original := ⟨91432, by norm_num⟩, p := 1180997, hp := Block91392.hp1180997, r := 28455, t := 503033, hrt := by decide, hc1 := Block91392.hc11180997, hpExp := Block91392.hpExp1180997, ht := by decide },
  { original := ⟨91433, by norm_num⟩, p := 1181023, hp := Block91392.hp1181023, r := 1123004, t := 57235, hrt := by decide, hc1 := Block91392.hc11181023, hpExp := Block91392.hpExp1181023, ht := by decide },
  { original := ⟨91434, by norm_num⟩, p := 1181039, hp := Block91392.hp1181039, r := 315521, t := 158088, hrt := by decide, hc1 := Block91392.hc11181039, hpExp := Block91392.hpExp1181039, ht := by decide },
  { original := ⟨91435, by norm_num⟩, p := 1181039, hp := Block91392.hp1181039, r := 1144769, t := 392399, hrt := by decide, hc1 := Block91392.hc11181039, hpExp := Block91392.hpExp1181039, ht := by decide },
  { original := ⟨91436, by norm_num⟩, p := 1181039, hp := Block91392.hp1181039, r := 1167065, t := 630552, hrt := by decide, hc1 := Block91392.hc11181039, hpExp := Block91392.hpExp1181039, ht := by decide },
  { original := ⟨91437, by norm_num⟩, p := 1181051, hp := Block91392.hp1181051, r := 980364, t := 340089, hrt := by decide, hc1 := Block91392.hc11181051, hpExp := Block91392.hpExp1181051, ht := by decide },
  { original := ⟨91438, by norm_num⟩, p := 1181053, hp := Block91392.hp1181053, r := 1058620, t := 170544, hrt := by decide, hc1 := Block91392.hc11181053, hpExp := Block91392.hpExp1181053, ht := by decide },
  { original := ⟨91439, by norm_num⟩, p := 1181057, hp := Block91392.hp1181057, r := 489799, t := 24390, hrt := by decide, hc1 := Block91392.hc11181057, hpExp := Block91392.hpExp1181057, ht := by decide },
  { original := ⟨91440, by norm_num⟩, p := 1181099, hp := Block91392.hp1181099, r := 335099, t := 1142327, hrt := by decide, hc1 := Block91392.hc11181099, hpExp := Block91392.hpExp1181099, ht := by decide },
  { original := ⟨91441, by norm_num⟩, p := 1181137, hp := Block91392.hp1181137, r := 1368, t := 920384, hrt := by decide, hc1 := Block91392.hc11181137, hpExp := Block91392.hpExp1181137, ht := by decide },
  { original := ⟨91442, by norm_num⟩, p := 1181149, hp := Block91392.hp1181149, r := 120044, t := 243178, hrt := by decide, hc1 := Block91392.hc11181149, hpExp := Block91392.hpExp1181149, ht := by decide },
  { original := ⟨91443, by norm_num⟩, p := 1181149, hp := Block91392.hp1181149, r := 240318, t := 381493, hrt := by decide, hc1 := Block91392.hc11181149, hpExp := Block91392.hpExp1181149, ht := by decide },
  { original := ⟨91444, by norm_num⟩, p := 1181149, hp := Block91392.hp1181149, r := 527404, t := 556478, hrt := by decide, hc1 := Block91392.hc11181149, hpExp := Block91392.hpExp1181149, ht := by decide },
  { original := ⟨91445, by norm_num⟩, p := 1181171, hp := Block91392.hp1181171, r := 933542, t := 1148353, hrt := by decide, hc1 := Block91392.hc11181171, hpExp := Block91392.hpExp1181171, ht := by decide },
  { original := ⟨91446, by norm_num⟩, p := 1181183, hp := Block91392.hp1181183, r := 389684, t := 808202, hrt := by decide, hc1 := Block91392.hc11181183, hpExp := Block91392.hpExp1181183, ht := by decide },
  { original := ⟨91447, by norm_num⟩, p := 1181203, hp := Block91392.hp1181203, r := 193923, t := 596834, hrt := by decide, hc1 := Block91392.hc11181203, hpExp := Block91392.hpExp1181203, ht := by decide },
  { original := ⟨91448, by norm_num⟩, p := 1181237, hp := Block91392.hp1181237, r := 211293, t := 551569, hrt := by decide, hc1 := Block91392.hc11181237, hpExp := Block91392.hpExp1181237, ht := by decide },
  { original := ⟨91449, by norm_num⟩, p := 1181237, hp := Block91392.hp1181237, r := 449234, t := 586464, hrt := by decide, hc1 := Block91392.hc11181237, hpExp := Block91392.hpExp1181237, ht := by decide },
  { original := ⟨91450, by norm_num⟩, p := 1181237, hp := Block91392.hp1181237, r := 677022, t := 43204, hrt := by decide, hc1 := Block91392.hc11181237, hpExp := Block91392.hpExp1181237, ht := by decide },
  { original := ⟨91451, by norm_num⟩, p := 1181263, hp := Block91392.hp1181263, r := 1039022, t := 578607, hrt := by decide, hc1 := Block91392.hc11181263, hpExp := Block91392.hpExp1181263, ht := by decide },
  { original := ⟨91452, by norm_num⟩, p := 1181267, hp := Block91392.hp1181267, r := 1028530, t := 1110614, hrt := by decide, hc1 := Block91392.hc11181267, hpExp := Block91392.hpExp1181267, ht := by decide },
  { original := ⟨91453, by norm_num⟩, p := 1181269, hp := Block91392.hp1181269, r := 180631, t := 1001793, hrt := by decide, hc1 := Block91392.hc11181269, hpExp := Block91392.hpExp1181269, ht := by decide },
  { original := ⟨91454, by norm_num⟩, p := 1181269, hp := Block91392.hp1181269, r := 1125578, t := 1099759, hrt := by decide, hc1 := Block91392.hc11181269, hpExp := Block91392.hpExp1181269, ht := by decide },
  { original := ⟨91455, by norm_num⟩, p := 1181269, hp := Block91392.hp1181269, r := 1131547, t := 260986, hrt := by decide, hc1 := Block91392.hc11181269, hpExp := Block91392.hpExp1181269, ht := by decide },
  { original := ⟨91456, by norm_num⟩, p := 1181309, hp := Block91392.hp1181309, r := 439403, t := 632019, hrt := by decide, hc1 := Block91392.hc11181309, hpExp := Block91392.hpExp1181309, ht := by decide },
  { original := ⟨91457, by norm_num⟩, p := 1181311, hp := Block91392.hp1181311, r := 123325, t := 595762, hrt := by decide, hc1 := Block91392.hc11181311, hpExp := Block91392.hpExp1181311, ht := by decide },
  { original := ⟨91458, by norm_num⟩, p := 1181437, hp := Block91392.hp1181437, r := 2948, t := 1112506, hrt := by decide, hc1 := Block91392.hc11181437, hpExp := Block91392.hpExp1181437, ht := by decide },
  { original := ⟨91459, by norm_num⟩, p := 1181437, hp := Block91392.hp1181437, r := 743137, t := 903973, hrt := by decide, hc1 := Block91392.hc11181437, hpExp := Block91392.hpExp1181437, ht := by decide },
  { original := ⟨91460, by norm_num⟩, p := 1181437, hp := Block91392.hp1181437, r := 920633, t := 346395, hrt := by decide, hc1 := Block91392.hc11181437, hpExp := Block91392.hpExp1181437, ht := by decide },
  { original := ⟨91461, by norm_num⟩, p := 1181443, hp := Block91392.hp1181443, r := 743228, t := 707993, hrt := by decide, hc1 := Block91392.hc11181443, hpExp := Block91392.hpExp1181443, ht := by decide },
  { original := ⟨91462, by norm_num⟩, p := 1181461, hp := Block91392.hp1181461, r := 886944, t := 271437, hrt := by decide, hc1 := Block91392.hc11181461, hpExp := Block91392.hpExp1181461, ht := by decide },
  { original := ⟨91463, by norm_num⟩, p := 1181471, hp := Block91392.hp1181471, r := 514013, t := 1109006, hrt := by decide, hc1 := Block91392.hc11181471, hpExp := Block91392.hpExp1181471, ht := by decide },
  { original := ⟨91464, by norm_num⟩, p := 1181519, hp := Block91392.hp1181519, r := 669467, t := 1156919, hrt := by decide, hc1 := Block91392.hc11181519, hpExp := Block91392.hpExp1181519, ht := by decide },
  { original := ⟨91465, by norm_num⟩, p := 1181527, hp := Block91392.hp1181527, r := 209814, t := 746435, hrt := by decide, hc1 := Block91392.hc11181527, hpExp := Block91392.hpExp1181527, ht := by decide },
  { original := ⟨91466, by norm_num⟩, p := 1181549, hp := Block91392.hp1181549, r := 27850, t := 796279, hrt := by decide, hc1 := Block91392.hc11181549, hpExp := Block91392.hpExp1181549, ht := by decide },
  { original := ⟨91467, by norm_num⟩, p := 1181561, hp := Block91392.hp1181561, r := 485868, t := 1076411, hrt := by decide, hc1 := Block91392.hc11181561, hpExp := Block91392.hpExp1181561, ht := by decide },
  { original := ⟨91468, by norm_num⟩, p := 1181581, hp := Block91392.hp1181581, r := 115627, t := 80079, hrt := by decide, hc1 := Block91392.hc11181581, hpExp := Block91392.hpExp1181581, ht := by decide },
  { original := ⟨91469, by norm_num⟩, p := 1181681, hp := Block91392.hp1181681, r := 635955, t := 1177781, hrt := by decide, hc1 := Block91392.hc11181681, hpExp := Block91392.hpExp1181681, ht := by decide },
  { original := ⟨91470, by norm_num⟩, p := 1181699, hp := Block91392.hp1181699, r := 444470, t := 95606, hrt := by decide, hc1 := Block91392.hc11181699, hpExp := Block91392.hpExp1181699, ht := by decide },
  { original := ⟨91471, by norm_num⟩, p := 1181701, hp := Block91392.hp1181701, r := 531218, t := 341792, hrt := by decide, hc1 := Block91392.hc11181701, hpExp := Block91392.hpExp1181701, ht := by decide },
  { original := ⟨91472, by norm_num⟩, p := 1181723, hp := Block91392.hp1181723, r := 839894, t := 880269, hrt := by decide, hc1 := Block91392.hc11181723, hpExp := Block91392.hpExp1181723, ht := by decide },
  { original := ⟨91473, by norm_num⟩, p := 1181729, hp := Block91392.hp1181729, r := 961807, t := 133705, hrt := by decide, hc1 := Block91392.hc11181729, hpExp := Block91392.hpExp1181729, ht := by decide },
  { original := ⟨91474, by norm_num⟩, p := 1181731, hp := Block91392.hp1181731, r := 43570, t := 368302, hrt := by decide, hc1 := Block91392.hc11181731, hpExp := Block91392.hpExp1181731, ht := by decide },
  { original := ⟨91475, by norm_num⟩, p := 1181731, hp := Block91392.hp1181731, r := 561344, t := 426995, hrt := by decide, hc1 := Block91392.hc11181731, hpExp := Block91392.hpExp1181731, ht := by decide },
  { original := ⟨91476, by norm_num⟩, p := 1181731, hp := Block91392.hp1181731, r := 1167607, t := 386434, hrt := by decide, hc1 := Block91392.hc11181731, hpExp := Block91392.hpExp1181731, ht := by decide },
  { original := ⟨91477, by norm_num⟩, p := 1181759, hp := Block91392.hp1181759, r := 126495, t := 589449, hrt := by decide, hc1 := Block91392.hc11181759, hpExp := Block91392.hpExp1181759, ht := by decide },
  { original := ⟨91478, by norm_num⟩, p := 1181771, hp := Block91392.hp1181771, r := 639473, t := 106336, hrt := by decide, hc1 := Block91392.hc11181771, hpExp := Block91392.hpExp1181771, ht := by decide },
  { original := ⟨91479, by norm_num⟩, p := 1181773, hp := Block91392.hp1181773, r := 510273, t := 490288, hrt := by decide, hc1 := Block91392.hc11181773, hpExp := Block91392.hpExp1181773, ht := by decide },
  { original := ⟨91480, by norm_num⟩, p := 1181839, hp := Block91392.hp1181839, r := 36739, t := 219181, hrt := by decide, hc1 := Block91392.hc11181839, hpExp := Block91392.hpExp1181839, ht := by decide },
  { original := ⟨91481, by norm_num⟩, p := 1181893, hp := Block91392.hp1181893, r := 845666, t := 1006999, hrt := by decide, hc1 := Block91392.hc11181893, hpExp := Block91392.hpExp1181893, ht := by decide },
  { original := ⟨91482, by norm_num⟩, p := 1181897, hp := Block91392.hp1181897, r := 580748, t := 669505, hrt := by decide, hc1 := Block91392.hc11181897, hpExp := Block91392.hpExp1181897, ht := by decide },
  { original := ⟨91483, by norm_num⟩, p := 1181911, hp := Block91392.hp1181911, r := 1085673, t := 811885, hrt := by decide, hc1 := Block91392.hc11181911, hpExp := Block91392.hpExp1181911, ht := by decide },
  { original := ⟨91484, by norm_num⟩, p := 1181923, hp := Block91392.hp1181923, r := 782846, t := 928521, hrt := by decide, hc1 := Block91392.hc11181923, hpExp := Block91392.hpExp1181923, ht := by decide },
  { original := ⟨91485, by norm_num⟩, p := 1181969, hp := Block91392.hp1181969, r := 228250, t := 666961, hrt := by decide, hc1 := Block91392.hc11181969, hpExp := Block91392.hpExp1181969, ht := by decide },
  { original := ⟨91486, by norm_num⟩, p := 1181969, hp := Block91392.hp1181969, r := 962893, t := 632348, hrt := by decide, hc1 := Block91392.hc11181969, hpExp := Block91392.hpExp1181969, ht := by decide },
  { original := ⟨91487, by norm_num⟩, p := 1181969, hp := Block91392.hp1181969, r := 1052441, t := 1064629, hrt := by decide, hc1 := Block91392.hc11181969, hpExp := Block91392.hpExp1181969, ht := by decide },
  { original := ⟨91488, by norm_num⟩, p := 1181981, hp := Block91392.hp1181981, r := 198939, t := 956030, hrt := by decide, hc1 := Block91392.hc11181981, hpExp := Block91392.hpExp1181981, ht := by decide },
  { original := ⟨91489, by norm_num⟩, p := 1181981, hp := Block91392.hp1181981, r := 226057, t := 246858, hrt := by decide, hc1 := Block91392.hc11181981, hpExp := Block91392.hpExp1181981, ht := by decide },
  { original := ⟨91490, by norm_num⟩, p := 1181981, hp := Block91392.hp1181981, r := 1031418, t := 1161074, hrt := by decide, hc1 := Block91392.hc11181981, hpExp := Block91392.hpExp1181981, ht := by decide },
  { original := ⟨91491, by norm_num⟩, p := 1181987, hp := Block91392.hp1181987, r := 835042, t := 550577, hrt := by decide, hc1 := Block91392.hc11181987, hpExp := Block91392.hpExp1181987, ht := by decide },
  { original := ⟨91492, by norm_num⟩, p := 1182007, hp := Block91392.hp1182007, r := 10290, t := 962540, hrt := by decide, hc1 := Block91392.hc11182007, hpExp := Block91392.hpExp1182007, ht := by decide },
  { original := ⟨91493, by norm_num⟩, p := 1182023, hp := Block91392.hp1182023, r := 205944, t := 824229, hrt := by decide, hc1 := Block91392.hc11182023, hpExp := Block91392.hpExp1182023, ht := by decide },
  { original := ⟨91494, by norm_num⟩, p := 1182031, hp := Block91392.hp1182031, r := 128194, t := 900803, hrt := by decide, hc1 := Block91392.hc11182031, hpExp := Block91392.hpExp1182031, ht := by decide },
  { original := ⟨91495, by norm_num⟩, p := 1182043, hp := Block91392.hp1182043, r := 523526, t := 1032603, hrt := by decide, hc1 := Block91392.hc11182043, hpExp := Block91392.hpExp1182043, ht := by decide },
  { original := ⟨91496, by norm_num⟩, p := 1182133, hp := Block91392.hp1182133, r := 924127, t := 215909, hrt := by decide, hc1 := Block91392.hc11182133, hpExp := Block91392.hpExp1182133, ht := by decide },
  { original := ⟨91497, by norm_num⟩, p := 1182143, hp := Block91392.hp1182143, r := 136466, t := 569561, hrt := by decide, hc1 := Block91392.hc11182143, hpExp := Block91392.hpExp1182143, ht := by decide },
  { original := ⟨91498, by norm_num⟩, p := 1182157, hp := Block91392.hp1182157, r := 486734, t := 1142357, hrt := by decide, hc1 := Block91392.hc11182157, hpExp := Block91392.hpExp1182157, ht := by decide },
  { original := ⟨91499, by norm_num⟩, p := 1182211, hp := Block91392.hp1182211, r := 295802, t := 1161424, hrt := by decide, hc1 := Block91392.hc11182211, hpExp := Block91392.hpExp1182211, ht := by decide },
  { original := ⟨91500, by norm_num⟩, p := 1182211, hp := Block91392.hp1182211, r := 419543, t := 197320, hrt := by decide, hc1 := Block91392.hc11182211, hpExp := Block91392.hpExp1182211, ht := by decide },
  { original := ⟨91501, by norm_num⟩, p := 1182211, hp := Block91392.hp1182211, r := 789069, t := 1005678, hrt := by decide, hc1 := Block91392.hc11182211, hpExp := Block91392.hpExp1182211, ht := by decide },
  { original := ⟨91502, by norm_num⟩, p := 1182253, hp := Block91392.hp1182253, r := 589958, t := 410366, hrt := by decide, hc1 := Block91392.hc11182253, hpExp := Block91392.hpExp1182253, ht := by decide },
  { original := ⟨91503, by norm_num⟩, p := 1182287, hp := Block91392.hp1182287, r := 895238, t := 799123, hrt := by decide, hc1 := Block91392.hc11182287, hpExp := Block91392.hpExp1182287, ht := by decide },
  { original := ⟨91504, by norm_num⟩, p := 1182289, hp := Block91392.hp1182289, r := 1110453, t := 848164, hrt := by decide, hc1 := Block91392.hc11182289, hpExp := Block91392.hpExp1182289, ht := by decide },
  { original := ⟨91505, by norm_num⟩, p := 1182341, hp := Block91392.hp1182341, r := 395388, t := 27299, hrt := by decide, hc1 := Block91392.hc11182341, hpExp := Block91392.hpExp1182341, ht := by decide },
  { original := ⟨91506, by norm_num⟩, p := 1182347, hp := Block91392.hp1182347, r := 387559, t := 1151481, hrt := by decide, hc1 := Block91392.hc11182347, hpExp := Block91392.hpExp1182347, ht := by decide },
  { original := ⟨91507, by norm_num⟩, p := 1182353, hp := Block91392.hp1182353, r := 232751, t := 903667, hrt := by decide, hc1 := Block91392.hc11182353, hpExp := Block91392.hpExp1182353, ht := by decide },
  { original := ⟨91508, by norm_num⟩, p := 1182353, hp := Block91392.hp1182353, r := 265768, t := 99956, hrt := by decide, hc1 := Block91392.hc11182353, hpExp := Block91392.hpExp1182353, ht := by decide },
  { original := ⟨91509, by norm_num⟩, p := 1182353, hp := Block91392.hp1182353, r := 596577, t := 178730, hrt := by decide, hc1 := Block91392.hc11182353, hpExp := Block91392.hpExp1182353, ht := by decide },
  { original := ⟨91510, by norm_num⟩, p := 1182397, hp := Block91392.hp1182397, r := 428428, t := 1076157, hrt := by decide, hc1 := Block91392.hc11182397, hpExp := Block91392.hpExp1182397, ht := by decide },
  { original := ⟨91511, by norm_num⟩, p := 1182403, hp := Block91392.hp1182403, r := 250857, t := 862029, hrt := by decide, hc1 := Block91392.hc11182403, hpExp := Block91392.hpExp1182403, ht := by decide },
  { original := ⟨91512, by norm_num⟩, p := 1182413, hp := Block91392.hp1182413, r := 368873, t := 678925, hrt := by decide, hc1 := Block91392.hc11182413, hpExp := Block91392.hpExp1182413, ht := by decide },
  { original := ⟨91513, by norm_num⟩, p := 1182413, hp := Block91392.hp1182413, r := 821801, t := 441985, hrt := by decide, hc1 := Block91392.hc11182413, hpExp := Block91392.hpExp1182413, ht := by decide },
  { original := ⟨91514, by norm_num⟩, p := 1182413, hp := Block91392.hp1182413, r := 974172, t := 61503, hrt := by decide, hc1 := Block91392.hc11182413, hpExp := Block91392.hpExp1182413, ht := by decide },
  { original := ⟨91515, by norm_num⟩, p := 1182421, hp := Block91392.hp1182421, r := 856030, t := 136328, hrt := by decide, hc1 := Block91392.hc11182421, hpExp := Block91392.hpExp1182421, ht := by decide },
  { original := ⟨91516, by norm_num⟩, p := 1182431, hp := Block91392.hp1182431, r := 859312, t := 1095060, hrt := by decide, hc1 := Block91392.hc11182431, hpExp := Block91392.hpExp1182431, ht := by decide },
  { original := ⟨91517, by norm_num⟩, p := 1182463, hp := Block91392.hp1182463, r := 175328, t := 888896, hrt := by decide, hc1 := Block91392.hc11182463, hpExp := Block91392.hpExp1182463, ht := by decide },
  { original := ⟨91518, by norm_num⟩, p := 1182463, hp := Block91392.hp1182463, r := 805210, t := 628257, hrt := by decide, hc1 := Block91392.hc11182463, hpExp := Block91392.hpExp1182463, ht := by decide },
  { original := ⟨91519, by norm_num⟩, p := 1182463, hp := Block91392.hp1182463, r := 1104773, t := 847773, hrt := by decide, hc1 := Block91392.hc11182463, hpExp := Block91392.hpExp1182463, ht := by decide },
  { original := ⟨91520, by norm_num⟩, p := 1182479, hp := Block91392.hp1182479, r := 482917, t := 401395, hrt := by decide, hc1 := Block91392.hc11182479, hpExp := Block91392.hpExp1182479, ht := by decide },
  { original := ⟨91521, by norm_num⟩, p := 1182487, hp := Block91392.hp1182487, r := 139410, t := 786227, hrt := by decide, hc1 := Block91392.hc11182487, hpExp := Block91392.hpExp1182487, ht := by decide },
  { original := ⟨91522, by norm_num⟩, p := 1182491, hp := Block91392.hp1182491, r := 243012, t := 311892, hrt := by decide, hc1 := Block91392.hc11182491, hpExp := Block91392.hpExp1182491, ht := by decide },
  { original := ⟨91523, by norm_num⟩, p := 1182509, hp := Block91392.hp1182509, r := 1097228, t := 125464, hrt := by decide, hc1 := Block91392.hc11182509, hpExp := Block91392.hpExp1182509, ht := by decide },
  { original := ⟨91524, by norm_num⟩, p := 1182521, hp := Block91392.hp1182521, r := 1158124, t := 79, hrt := by decide, hc1 := Block91392.hc11182521, hpExp := Block91392.hpExp1182521, ht := by decide },
  { original := ⟨91525, by norm_num⟩, p := 1182539, hp := Block91392.hp1182539, r := 493448, t := 181893, hrt := by decide, hc1 := Block91392.hc11182539, hpExp := Block91392.hpExp1182539, ht := by decide },
  { original := ⟨91526, by norm_num⟩, p := 1182539, hp := Block91392.hp1182539, r := 765576, t := 235811, hrt := by decide, hc1 := Block91392.hc11182539, hpExp := Block91392.hpExp1182539, ht := by decide },
  { original := ⟨91527, by norm_num⟩, p := 1182539, hp := Block91392.hp1182539, r := 909143, t := 764835, hrt := by decide, hc1 := Block91392.hc11182539, hpExp := Block91392.hpExp1182539, ht := by decide },
  { original := ⟨91528, by norm_num⟩, p := 1182547, hp := Block91392.hp1182547, r := 817564, t := 685795, hrt := by decide, hc1 := Block91392.hc11182547, hpExp := Block91392.hpExp1182547, ht := by decide },
  { original := ⟨91529, by norm_num⟩, p := 1182581, hp := Block91392.hp1182581, r := 668953, t := 406313, hrt := by decide, hc1 := Block91392.hc11182581, hpExp := Block91392.hpExp1182581, ht := by decide },
  { original := ⟨91530, by norm_num⟩, p := 1182593, hp := Block91392.hp1182593, r := 262442, t := 1060596, hrt := by decide, hc1 := Block91392.hc11182593, hpExp := Block91392.hpExp1182593, ht := by decide },
  { original := ⟨91531, by norm_num⟩, p := 1182593, hp := Block91392.hp1182593, r := 475882, t := 694196, hrt := by decide, hc1 := Block91392.hc11182593, hpExp := Block91392.hpExp1182593, ht := by decide },
  { original := ⟨91532, by norm_num⟩, p := 1182593, hp := Block91392.hp1182593, r := 939898, t := 610394, hrt := by decide, hc1 := Block91392.hc11182593, hpExp := Block91392.hpExp1182593, ht := by decide },
  { original := ⟨91533, by norm_num⟩, p := 1182611, hp := Block91392.hp1182611, r := 540003, t := 659491, hrt := by decide, hc1 := Block91392.hc11182611, hpExp := Block91392.hpExp1182611, ht := by decide },
  { original := ⟨91534, by norm_num⟩, p := 1182611, hp := Block91392.hp1182611, r := 649859, t := 680492, hrt := by decide, hc1 := Block91392.hc11182611, hpExp := Block91392.hpExp1182611, ht := by decide },
  { original := ⟨91535, by norm_num⟩, p := 1182611, hp := Block91392.hp1182611, r := 1007976, t := 1025239, hrt := by decide, hc1 := Block91392.hc11182611, hpExp := Block91392.hpExp1182611, ht := by decide },
  { original := ⟨91536, by norm_num⟩, p := 1182677, hp := Block91392.hp1182677, r := 329536, t := 297250, hrt := by decide, hc1 := Block91392.hc11182677, hpExp := Block91392.hpExp1182677, ht := by decide },
  { original := ⟨91537, by norm_num⟩, p := 1182697, hp := Block91392.hp1182697, r := 66678, t := 744511, hrt := by decide, hc1 := Block91392.hc11182697, hpExp := Block91392.hpExp1182697, ht := by decide },
  { original := ⟨91538, by norm_num⟩, p := 1182703, hp := Block91392.hp1182703, r := 835451, t := 310667, hrt := by decide, hc1 := Block91392.hc11182703, hpExp := Block91392.hpExp1182703, ht := by decide },
  { original := ⟨91539, by norm_num⟩, p := 1182739, hp := Block91392.hp1182739, r := 239431, t := 784597, hrt := by decide, hc1 := Block91392.hc11182739, hpExp := Block91392.hpExp1182739, ht := by decide },
  { original := ⟨91540, by norm_num⟩, p := 1182739, hp := Block91392.hp1182739, r := 608944, t := 502597, hrt := by decide, hc1 := Block91392.hc11182739, hpExp := Block91392.hpExp1182739, ht := by decide },
  { original := ⟨91541, by norm_num⟩, p := 1182739, hp := Block91392.hp1182739, r := 739683, t := 1078284, hrt := by decide, hc1 := Block91392.hc11182739, hpExp := Block91392.hpExp1182739, ht := by decide },
  { original := ⟨91542, by norm_num⟩, p := 1182757, hp := Block91392.hp1182757, r := 1020698, t := 195441, hrt := by decide, hc1 := Block91392.hc11182757, hpExp := Block91392.hpExp1182757, ht := by decide },
  { original := ⟨91543, by norm_num⟩, p := 1182763, hp := Block91392.hp1182763, r := 952770, t := 332902, hrt := by decide, hc1 := Block91392.hc11182763, hpExp := Block91392.hpExp1182763, ht := by decide },
  { original := ⟨91544, by norm_num⟩, p := 1182781, hp := Block91392.hp1182781, r := 211088, t := 790275, hrt := by decide, hc1 := Block91392.hc11182781, hpExp := Block91392.hpExp1182781, ht := by decide },
  { original := ⟨91545, by norm_num⟩, p := 1182787, hp := Block91392.hp1182787, r := 595334, t := 434195, hrt := by decide, hc1 := Block91392.hc11182787, hpExp := Block91392.hpExp1182787, ht := by decide },
  { original := ⟨91546, by norm_num⟩, p := 1182817, hp := Block91392.hp1182817, r := 219588, t := 347848, hrt := by decide, hc1 := Block91392.hc11182817, hpExp := Block91392.hpExp1182817, ht := by decide },
  { original := ⟨91547, by norm_num⟩, p := 1182817, hp := Block91392.hp1182817, r := 337166, t := 853319, hrt := by decide, hc1 := Block91392.hc11182817, hpExp := Block91392.hpExp1182817, ht := by decide },
  { original := ⟨91548, by norm_num⟩, p := 1182817, hp := Block91392.hp1182817, r := 416167, t := 1164467, hrt := by decide, hc1 := Block91392.hc11182817, hpExp := Block91392.hpExp1182817, ht := by decide },
  { original := ⟨91549, by norm_num⟩, p := 1182847, hp := Block91392.hp1182847, r := 818079, t := 138271, hrt := by decide, hc1 := Block91392.hc11182847, hpExp := Block91392.hpExp1182847, ht := by decide },
  { original := ⟨91550, by norm_num⟩, p := 1182869, hp := Block91392.hp1182869, r := 297011, t := 723736, hrt := by decide, hc1 := Block91392.hc11182869, hpExp := Block91392.hpExp1182869, ht := by decide },
  { original := ⟨91551, by norm_num⟩, p := 1182901, hp := Block91392.hp1182901, r := 383587, t := 1137854, hrt := by decide, hc1 := Block91392.hc11182901, hpExp := Block91392.hpExp1182901, ht := by decide },
  { original := ⟨91552, by norm_num⟩, p := 1182917, hp := Block91392.hp1182917, r := 1116784, t := 788083, hrt := by decide, hc1 := Block91392.hc11182917, hpExp := Block91392.hpExp1182917, ht := by decide },
  { original := ⟨91553, by norm_num⟩, p := 1182919, hp := Block91392.hp1182919, r := 169058, t := 1120925, hrt := by decide, hc1 := Block91392.hc11182919, hpExp := Block91392.hpExp1182919, ht := by decide },
  { original := ⟨91554, by norm_num⟩, p := 1182919, hp := Block91392.hp1182919, r := 393660, t := 1030110, hrt := by decide, hc1 := Block91392.hc11182919, hpExp := Block91392.hpExp1182919, ht := by decide },
  { original := ⟨91555, by norm_num⟩, p := 1182919, hp := Block91392.hp1182919, r := 758665, t := 214803, hrt := by decide, hc1 := Block91392.hc11182919, hpExp := Block91392.hpExp1182919, ht := by decide },
  { original := ⟨91556, by norm_num⟩, p := 1182947, hp := Block91392.hp1182947, r := 58025, t := 428408, hrt := by decide, hc1 := Block91392.hc11182947, hpExp := Block91392.hpExp1182947, ht := by decide },
  { original := ⟨91557, by norm_num⟩, p := 1182947, hp := Block91392.hp1182947, r := 627594, t := 394805, hrt := by decide, hc1 := Block91392.hc11182947, hpExp := Block91392.hpExp1182947, ht := by decide },
  { original := ⟨91558, by norm_num⟩, p := 1182947, hp := Block91392.hp1182947, r := 792139, t := 359734, hrt := by decide, hc1 := Block91392.hc11182947, hpExp := Block91392.hpExp1182947, ht := by decide },
  { original := ⟨91559, by norm_num⟩, p := 1182989, hp := Block91392.hp1182989, r := 585470, t := 686559, hrt := by decide, hc1 := Block91392.hc11182989, hpExp := Block91392.hpExp1182989, ht := by decide },
  { original := ⟨91560, by norm_num⟩, p := 1183003, hp := Block91392.hp1183003, r := 543286, t := 680005, hrt := by decide, hc1 := Block91392.hc11183003, hpExp := Block91392.hpExp1183003, ht := by decide },
  { original := ⟨91561, by norm_num⟩, p := 1183027, hp := Block91392.hp1183027, r := 567948, t := 366946, hrt := by decide, hc1 := Block91392.hc11183027, hpExp := Block91392.hpExp1183027, ht := by decide },
  { original := ⟨91562, by norm_num⟩, p := 1183031, hp := Block91392.hp1183031, r := 921628, t := 963207, hrt := by decide, hc1 := Block91392.hc11183031, hpExp := Block91392.hpExp1183031, ht := by decide },
  { original := ⟨91563, by norm_num⟩, p := 1183057, hp := Block91392.hp1183057, r := 58502, t := 423337, hrt := by decide, hc1 := Block91392.hc11183057, hpExp := Block91392.hpExp1183057, ht := by decide },
  { original := ⟨91564, by norm_num⟩, p := 1183079, hp := Block91392.hp1183079, r := 805559, t := 950127, hrt := by decide, hc1 := Block91392.hc11183079, hpExp := Block91392.hpExp1183079, ht := by decide },
  { original := ⟨91565, by norm_num⟩, p := 1183079, hp := Block91392.hp1183079, r := 1049565, t := 772817, hrt := by decide, hc1 := Block91392.hc11183079, hpExp := Block91392.hpExp1183079, ht := by decide },
  { original := ⟨91566, by norm_num⟩, p := 1183079, hp := Block91392.hp1183079, r := 1061830, t := 643214, hrt := by decide, hc1 := Block91392.hc11183079, hpExp := Block91392.hpExp1183079, ht := by decide },
  { original := ⟨91567, by norm_num⟩, p := 1183093, hp := Block91392.hp1183093, r := 47650, t := 761489, hrt := by decide, hc1 := Block91392.hc11183093, hpExp := Block91392.hpExp1183093, ht := by decide },
  { original := ⟨91568, by norm_num⟩, p := 1183123, hp := Block91392.hp1183123, r := 1097835, t := 1054792, hrt := by decide, hc1 := Block91392.hc11183123, hpExp := Block91392.hpExp1183123, ht := by decide },
  { original := ⟨91569, by norm_num⟩, p := 1183141, hp := Block91392.hp1183141, r := 21943, t := 621193, hrt := by decide, hc1 := Block91392.hc11183141, hpExp := Block91392.hpExp1183141, ht := by decide },
  { original := ⟨91570, by norm_num⟩, p := 1183157, hp := Block91392.hp1183157, r := 815821, t := 976684, hrt := by decide, hc1 := Block91392.hc11183157, hpExp := Block91392.hpExp1183157, ht := by decide },
  { original := ⟨91571, by norm_num⟩, p := 1183201, hp := Block91392.hp1183201, r := 951700, t := 52155, hrt := by decide, hc1 := Block91392.hc11183201, hpExp := Block91392.hpExp1183201, ht := by decide },
  { original := ⟨91572, by norm_num⟩, p := 1183213, hp := Block91392.hp1183213, r := 540325, t := 57888, hrt := by decide, hc1 := Block91392.hc11183213, hpExp := Block91392.hpExp1183213, ht := by decide },
  { original := ⟨91573, by norm_num⟩, p := 1183241, hp := Block91392.hp1183241, r := 82522, t := 161905, hrt := by decide, hc1 := Block91392.hc11183241, hpExp := Block91392.hpExp1183241, ht := by decide },
  { original := ⟨91574, by norm_num⟩, p := 1183261, hp := Block91392.hp1183261, r := 129392, t := 109968, hrt := by decide, hc1 := Block91392.hc11183261, hpExp := Block91392.hpExp1183261, ht := by decide },
  { original := ⟨91575, by norm_num⟩, p := 1183267, hp := Block91392.hp1183267, r := 861679, t := 372782, hrt := by decide, hc1 := Block91392.hc11183267, hpExp := Block91392.hpExp1183267, ht := by decide },
  { original := ⟨91576, by norm_num⟩, p := 1183279, hp := Block91392.hp1183279, r := 881453, t := 655374, hrt := by decide, hc1 := Block91392.hc11183279, hpExp := Block91392.hpExp1183279, ht := by decide },
  { original := ⟨91577, by norm_num⟩, p := 1183333, hp := Block91392.hp1183333, r := 22381, t := 479174, hrt := by decide, hc1 := Block91392.hc11183333, hpExp := Block91392.hpExp1183333, ht := by decide },
  { original := ⟨91578, by norm_num⟩, p := 1183337, hp := Block91392.hp1183337, r := 801835, t := 269260, hrt := by decide, hc1 := Block91392.hc11183337, hpExp := Block91392.hpExp1183337, ht := by decide },
  { original := ⟨91579, by norm_num⟩, p := 1183349, hp := Block91392.hp1183349, r := 259924, t := 547613, hrt := by decide, hc1 := Block91392.hc11183349, hpExp := Block91392.hpExp1183349, ht := by decide },
  { original := ⟨91580, by norm_num⟩, p := 1183349, hp := Block91392.hp1183349, r := 497407, t := 629529, hrt := by decide, hc1 := Block91392.hc11183349, hpExp := Block91392.hpExp1183349, ht := by decide },
  { original := ⟨91581, by norm_num⟩, p := 1183349, hp := Block91392.hp1183349, r := 986216, t := 6207, hrt := by decide, hc1 := Block91392.hc11183349, hpExp := Block91392.hpExp1183349, ht := by decide },
  { original := ⟨91582, by norm_num⟩, p := 1183393, hp := Block91392.hp1183393, r := 96862, t := 528356, hrt := by decide, hc1 := Block91392.hc11183393, hpExp := Block91392.hpExp1183393, ht := by decide },
  { original := ⟨91583, by norm_num⟩, p := 1183393, hp := Block91392.hp1183393, r := 491152, t := 785902, hrt := by decide, hc1 := Block91392.hc11183393, hpExp := Block91392.hpExp1183393, ht := by decide },
  { original := ⟨91584, by norm_num⟩, p := 1183393, hp := Block91392.hp1183393, r := 719334, t := 1052528, hrt := by decide, hc1 := Block91392.hc11183393, hpExp := Block91392.hpExp1183393, ht := by decide },
  { original := ⟨91585, by norm_num⟩, p := 1183397, hp := Block91392.hp1183397, r := 388228, t := 502241, hrt := by decide, hc1 := Block91392.hc11183397, hpExp := Block91392.hpExp1183397, ht := by decide },
  { original := ⟨91586, by norm_num⟩, p := 1183409, hp := Block91392.hp1183409, r := 705298, t := 135905, hrt := by decide, hc1 := Block91392.hc11183409, hpExp := Block91392.hpExp1183409, ht := by decide },
  { original := ⟨91587, by norm_num⟩, p := 1183423, hp := Block91392.hp1183423, r := 970853, t := 268200, hrt := by decide, hc1 := Block91392.hc11183423, hpExp := Block91392.hpExp1183423, ht := by decide },
  { original := ⟨91588, by norm_num⟩, p := 1183447, hp := Block91392.hp1183447, r := 801488, t := 1026968, hrt := by decide, hc1 := Block91392.hc11183447, hpExp := Block91392.hpExp1183447, ht := by decide },
  { original := ⟨91589, by norm_num⟩, p := 1183451, hp := Block91392.hp1183451, r := 555048, t := 192405, hrt := by decide, hc1 := Block91392.hc11183451, hpExp := Block91392.hpExp1183451, ht := by decide },
  { original := ⟨91590, by norm_num⟩, p := 1183451, hp := Block91392.hp1183451, r := 1066332, t := 1099176, hrt := by decide, hc1 := Block91392.hc11183451, hpExp := Block91392.hpExp1183451, ht := by decide },
  { original := ⟨91591, by norm_num⟩, p := 1183451, hp := Block91392.hp1183451, r := 1075939, t := 1075321, hrt := by decide, hc1 := Block91392.hc11183451, hpExp := Block91392.hpExp1183451, ht := by decide },
  { original := ⟨91592, by norm_num⟩, p := 1183471, hp := Block91392.hp1183471, r := 71026, t := 570479, hrt := by decide, hc1 := Block91392.hc11183471, hpExp := Block91392.hpExp1183471, ht := by decide },
  { original := ⟨91593, by norm_num⟩, p := 1183537, hp := Block91392.hp1183537, r := 1103183, t := 1047768, hrt := by decide, hc1 := Block91392.hc11183537, hpExp := Block91392.hpExp1183537, ht := by decide },
  { original := ⟨91594, by norm_num⟩, p := 1183541, hp := Block91392.hp1183541, r := 504287, t := 96980, hrt := by decide, hc1 := Block91392.hc11183541, hpExp := Block91392.hpExp1183541, ht := by decide },
  { original := ⟨91595, by norm_num⟩, p := 1183571, hp := Block91392.hp1183571, r := 171469, t := 836490, hrt := by decide, hc1 := Block91392.hc11183571, hpExp := Block91392.hpExp1183571, ht := by decide },
  { original := ⟨91596, by norm_num⟩, p := 1183571, hp := Block91392.hp1183571, r := 539352, t := 315443, hrt := by decide, hc1 := Block91392.hc11183571, hpExp := Block91392.hpExp1183571, ht := by decide },
  { original := ⟨91597, by norm_num⟩, p := 1183571, hp := Block91392.hp1183571, r := 978941, t := 31638, hrt := by decide, hc1 := Block91392.hc11183571, hpExp := Block91392.hpExp1183571, ht := by decide },
  { original := ⟨91598, by norm_num⟩, p := 1183579, hp := Block91392.hp1183579, r := 1140449, t := 958684, hrt := by decide, hc1 := Block91392.hc11183579, hpExp := Block91392.hpExp1183579, ht := by decide },
  { original := ⟨91599, by norm_num⟩, p := 1183697, hp := Block91392.hp1183697, r := 377236, t := 932045, hrt := by decide, hc1 := Block91392.hc11183697, hpExp := Block91392.hpExp1183697, ht := by decide },
  { original := ⟨91600, by norm_num⟩, p := 1183697, hp := Block91392.hp1183697, r := 821869, t := 461939, hrt := by decide, hc1 := Block91392.hc11183697, hpExp := Block91392.hpExp1183697, ht := by decide },
  { original := ⟨91601, by norm_num⟩, p := 1183697, hp := Block91392.hp1183697, r := 854030, t := 973410, hrt := by decide, hc1 := Block91392.hc11183697, hpExp := Block91392.hpExp1183697, ht := by decide },
  { original := ⟨91602, by norm_num⟩, p := 1183709, hp := Block91392.hp1183709, r := 841707, t := 1054008, hrt := by decide, hc1 := Block91392.hc11183709, hpExp := Block91392.hpExp1183709, ht := by decide },
  { original := ⟨91603, by norm_num⟩, p := 1183733, hp := Block91392.hp1183733, r := 76913, t := 993925, hrt := by decide, hc1 := Block91392.hc11183733, hpExp := Block91392.hpExp1183733, ht := by decide },
  { original := ⟨91604, by norm_num⟩, p := 1183733, hp := Block91392.hp1183733, r := 419455, t := 959199, hrt := by decide, hc1 := Block91392.hc11183733, hpExp := Block91392.hpExp1183733, ht := by decide },
  { original := ⟨91605, by norm_num⟩, p := 1183733, hp := Block91392.hp1183733, r := 498936, t := 414342, hrt := by decide, hc1 := Block91392.hc11183733, hpExp := Block91392.hpExp1183733, ht := by decide },
  { original := ⟨91606, by norm_num⟩, p := 1183739, hp := Block91392.hp1183739, r := 920424, t := 673750, hrt := by decide, hc1 := Block91392.hc11183739, hpExp := Block91392.hpExp1183739, ht := by decide },
  { original := ⟨91607, by norm_num⟩, p := 1183759, hp := Block91392.hp1183759, r := 146506, t := 929203, hrt := by decide, hc1 := Block91392.hc11183759, hpExp := Block91392.hpExp1183759, ht := by decide },
  { original := ⟨91608, by norm_num⟩, p := 1183769, hp := Block91392.hp1183769, r := 135148, t := 675762, hrt := by decide, hc1 := Block91392.hc11183769, hpExp := Block91392.hpExp1183769, ht := by decide },
  { original := ⟨91609, by norm_num⟩, p := 1183771, hp := Block91392.hp1183771, r := 762985, t := 424352, hrt := by decide, hc1 := Block91392.hc11183771, hpExp := Block91392.hpExp1183771, ht := by decide },
  { original := ⟨91610, by norm_num⟩, p := 1183811, hp := Block91392.hp1183811, r := 945047, t := 1176108, hrt := by decide, hc1 := Block91392.hc11183811, hpExp := Block91392.hpExp1183811, ht := by decide },
  { original := ⟨91611, by norm_num⟩, p := 1183811, hp := Block91392.hp1183811, r := 997822, t := 404203, hrt := by decide, hc1 := Block91392.hc11183811, hpExp := Block91392.hpExp1183811, ht := by decide },
  { original := ⟨91612, by norm_num⟩, p := 1183811, hp := Block91392.hp1183811, r := 1075992, t := 787311, hrt := by decide, hc1 := Block91392.hc11183811, hpExp := Block91392.hpExp1183811, ht := by decide },
  { original := ⟨91613, by norm_num⟩, p := 1183813, hp := Block91392.hp1183813, r := 145275, t := 40314, hrt := by decide, hc1 := Block91392.hc11183813, hpExp := Block91392.hpExp1183813, ht := by decide },
  { original := ⟨91614, by norm_num⟩, p := 1183813, hp := Block91392.hp1183813, r := 1088256, t := 206311, hrt := by decide, hc1 := Block91392.hc11183813, hpExp := Block91392.hpExp1183813, ht := by decide },
  { original := ⟨91615, by norm_num⟩, p := 1183813, hp := Block91392.hp1183813, r := 1144140, t := 937188, hrt := by decide, hc1 := Block91392.hc11183813, hpExp := Block91392.hpExp1183813, ht := by decide },
  { original := ⟨91616, by norm_num⟩, p := 1183837, hp := Block91392.hp1183837, r := 984701, t := 96384, hrt := by decide, hc1 := Block91392.hc11183837, hpExp := Block91392.hpExp1183837, ht := by decide },
  { original := ⟨91617, by norm_num⟩, p := 1183843, hp := Block91392.hp1183843, r := 901604, t := 157118, hrt := by decide, hc1 := Block91392.hc11183843, hpExp := Block91392.hpExp1183843, ht := by decide },
  { original := ⟨91618, by norm_num⟩, p := 1183877, hp := Block91392.hp1183877, r := 209804, t := 400437, hrt := by decide, hc1 := Block91392.hc11183877, hpExp := Block91392.hpExp1183877, ht := by decide },
  { original := ⟨91619, by norm_num⟩, p := 1183913, hp := Block91392.hp1183913, r := 1084873, t := 7303, hrt := by decide, hc1 := Block91392.hc11183913, hpExp := Block91392.hpExp1183913, ht := by decide },
  { original := ⟨91620, by norm_num⟩, p := 1183933, hp := Block91392.hp1183933, r := 1062567, t := 977979, hrt := by decide, hc1 := Block91392.hc11183933, hpExp := Block91392.hpExp1183933, ht := by decide },
  { original := ⟨91621, by norm_num⟩, p := 1183939, hp := Block91392.hp1183939, r := 546380, t := 700204, hrt := by decide, hc1 := Block91392.hc11183939, hpExp := Block91392.hpExp1183939, ht := by decide },
  { original := ⟨91622, by norm_num⟩, p := 1183943, hp := Block91392.hp1183943, r := 228541, t := 135000, hrt := by decide, hc1 := Block91392.hc11183943, hpExp := Block91392.hpExp1183943, ht := by decide },
  { original := ⟨91623, by norm_num⟩, p := 1183951, hp := Block91392.hp1183951, r := 927156, t := 1105150, hrt := by decide, hc1 := Block91392.hc11183951, hpExp := Block91392.hpExp1183951, ht := by decide },
  { original := ⟨91624, by norm_num⟩, p := 1183969, hp := Block91392.hp1183969, r := 73393, t := 290657, hrt := by decide, hc1 := Block91392.hc11183969, hpExp := Block91392.hpExp1183969, ht := by decide },
  { original := ⟨91625, by norm_num⟩, p := 1183969, hp := Block91392.hp1183969, r := 144699, t := 1175156, hrt := by decide, hc1 := Block91392.hc11183969, hpExp := Block91392.hpExp1183969, ht := by decide },
  { original := ⟨91626, by norm_num⟩, p := 1183969, hp := Block91392.hp1183969, r := 619914, t := 902125, hrt := by decide, hc1 := Block91392.hc11183969, hpExp := Block91392.hpExp1183969, ht := by decide },
  { original := ⟨91627, by norm_num⟩, p := 1183981, hp := Block91392.hp1183981, r := 756804, t := 591700, hrt := by decide, hc1 := Block91392.hc11183981, hpExp := Block91392.hpExp1183981, ht := by decide },
  { original := ⟨91628, by norm_num⟩, p := 1184003, hp := Block91392.hp1184003, r := 71043, t := 480801, hrt := by decide, hc1 := Block91392.hc11184003, hpExp := Block91392.hpExp1184003, ht := by decide },
  { original := ⟨91629, by norm_num⟩, p := 1184003, hp := Block91392.hp1184003, r := 1011734, t := 478575, hrt := by decide, hc1 := Block91392.hc11184003, hpExp := Block91392.hpExp1184003, ht := by decide },
  { original := ⟨91630, by norm_num⟩, p := 1184003, hp := Block91392.hp1184003, r := 1070146, t := 224627, hrt := by decide, hc1 := Block91392.hc11184003, hpExp := Block91392.hpExp1184003, ht := by decide },
  { original := ⟨91631, by norm_num⟩, p := 1184011, hp := Block91392.hp1184011, r := 808960, t := 733522, hrt := by decide, hc1 := Block91392.hc11184011, hpExp := Block91392.hpExp1184011, ht := by decide },
  { original := ⟨91632, by norm_num⟩, p := 1184059, hp := Block91392.hp1184059, r := 478002, t := 1033088, hrt := by decide, hc1 := Block91392.hc11184059, hpExp := Block91392.hpExp1184059, ht := by decide },
  { original := ⟨91633, by norm_num⟩, p := 1184059, hp := Block91392.hp1184059, r := 635966, t := 974959, hrt := by decide, hc1 := Block91392.hc11184059, hpExp := Block91392.hpExp1184059, ht := by decide },
  { original := ⟨91634, by norm_num⟩, p := 1184059, hp := Block91392.hp1184059, r := 1127167, t := 360071, hrt := by decide, hc1 := Block91392.hc11184059, hpExp := Block91392.hpExp1184059, ht := by decide },
  { original := ⟨91635, by norm_num⟩, p := 1184077, hp := Block91392.hp1184077, r := 516026, t := 487042, hrt := by decide, hc1 := Block91392.hc11184077, hpExp := Block91392.hpExp1184077, ht := by decide },
  { original := ⟨91636, by norm_num⟩, p := 1184083, hp := Block91392.hp1184083, r := 113022, t := 1050282, hrt := by decide, hc1 := Block91392.hc11184083, hpExp := Block91392.hpExp1184083, ht := by decide },
  { original := ⟨91637, by norm_num⟩, p := 1184093, hp := Block91392.hp1184093, r := 70474, t := 939522, hrt := by decide, hc1 := Block91392.hc11184093, hpExp := Block91392.hpExp1184093, ht := by decide },
  { original := ⟨91638, by norm_num⟩, p := 1184119, hp := Block91392.hp1184119, r := 569963, t := 512708, hrt := by decide, hc1 := Block91392.hc11184119, hpExp := Block91392.hpExp1184119, ht := by decide },
  { original := ⟨91639, by norm_num⟩, p := 1184119, hp := Block91392.hp1184119, r := 592906, t := 886734, hrt := by decide, hc1 := Block91392.hc11184119, hpExp := Block91392.hpExp1184119, ht := by decide },
  { original := ⟨91640, by norm_num⟩, p := 1184119, hp := Block91392.hp1184119, r := 595559, t := 968796, hrt := by decide, hc1 := Block91392.hc11184119, hpExp := Block91392.hpExp1184119, ht := by decide },
  { original := ⟨91641, by norm_num⟩, p := 1184129, hp := Block91392.hp1184129, r := 202703, t := 218461, hrt := by decide, hc1 := Block91392.hc11184129, hpExp := Block91392.hpExp1184129, ht := by decide },
  { original := ⟨91642, by norm_num⟩, p := 1184129, hp := Block91392.hp1184129, r := 285440, t := 858271, hrt := by decide, hc1 := Block91392.hc11184129, hpExp := Block91392.hpExp1184129, ht := by decide },
  { original := ⟨91643, by norm_num⟩, p := 1184129, hp := Block91392.hp1184129, r := 648034, t := 107397, hrt := by decide, hc1 := Block91392.hc11184129, hpExp := Block91392.hpExp1184129, ht := by decide },
  { original := ⟨91644, by norm_num⟩, p := 1184143, hp := Block91392.hp1184143, r := 929689, t := 410688, hrt := by decide, hc1 := Block91392.hc11184143, hpExp := Block91392.hpExp1184143, ht := by decide },
  { original := ⟨91645, by norm_num⟩, p := 1184149, hp := Block91392.hp1184149, r := 234241, t := 681174, hrt := by decide, hc1 := Block91392.hc11184149, hpExp := Block91392.hpExp1184149, ht := by decide },
  { original := ⟨91646, by norm_num⟩, p := 1184171, hp := Block91392.hp1184171, r := 28731, t := 673234, hrt := by decide, hc1 := Block91392.hc11184171, hpExp := Block91392.hpExp1184171, ht := by decide },
  { original := ⟨91647, by norm_num⟩, p := 1184171, hp := Block91392.hp1184171, r := 348208, t := 498508, hrt := by decide, hc1 := Block91392.hc11184171, hpExp := Block91392.hpExp1184171, ht := by decide },
  { original := ⟨91648, by norm_num⟩, p := 1184171, hp := Block91392.hp1184171, r := 416510, t := 12429, hrt := by decide, hc1 := Block91392.hc11184171, hpExp := Block91392.hpExp1184171, ht := by decide },
  { original := ⟨91649, by norm_num⟩, p := 1184173, hp := Block91392.hp1184173, r := 712815, t := 474398, hrt := by decide, hc1 := Block91392.hc11184173, hpExp := Block91392.hpExp1184173, ht := by decide },
  { original := ⟨91650, by norm_num⟩, p := 1184207, hp := Block91392.hp1184207, r := 864615, t := 920128, hrt := by decide, hc1 := Block91392.hc11184207, hpExp := Block91392.hpExp1184207, ht := by decide },
  { original := ⟨91651, by norm_num⟩, p := 1184243, hp := Block91392.hp1184243, r := 239346, t := 843915, hrt := by decide, hc1 := Block91392.hc11184243, hpExp := Block91392.hpExp1184243, ht := by decide },
  { original := ⟨91652, by norm_num⟩, p := 1184291, hp := Block91392.hp1184291, r := 148161, t := 702148, hrt := by decide, hc1 := Block91392.hc11184291, hpExp := Block91392.hpExp1184291, ht := by decide },
  { original := ⟨91653, by norm_num⟩, p := 1184299, hp := Block91392.hp1184299, r := 608305, t := 679436, hrt := by decide, hc1 := Block91392.hc11184299, hpExp := Block91392.hpExp1184299, ht := by decide },
  { original := ⟨91654, by norm_num⟩, p := 1184303, hp := Block91392.hp1184303, r := 952706, t := 37768, hrt := by decide, hc1 := Block91392.hc11184303, hpExp := Block91392.hpExp1184303, ht := by decide },
  { original := ⟨91655, by norm_num⟩, p := 1184317, hp := Block91392.hp1184317, r := 835306, t := 394286, hrt := by decide, hc1 := Block91392.hc11184317, hpExp := Block91392.hpExp1184317, ht := by decide },
  { original := ⟨91656, by norm_num⟩, p := 1184329, hp := Block91392.hp1184329, r := 300116, t := 872956, hrt := by decide, hc1 := Block91392.hc11184329, hpExp := Block91392.hpExp1184329, ht := by decide },
  { original := ⟨91657, by norm_num⟩, p := 1184329, hp := Block91392.hp1184329, r := 312868, t := 304614, hrt := by decide, hc1 := Block91392.hc11184329, hpExp := Block91392.hpExp1184329, ht := by decide },
  { original := ⟨91658, by norm_num⟩, p := 1184329, hp := Block91392.hp1184329, r := 402375, t := 6759, hrt := by decide, hc1 := Block91392.hc11184329, hpExp := Block91392.hpExp1184329, ht := by decide },
  { original := ⟨91659, by norm_num⟩, p := 1184347, hp := Block91392.hp1184347, r := 712388, t := 686844, hrt := by decide, hc1 := Block91392.hc11184347, hpExp := Block91392.hpExp1184347, ht := by decide },
  { original := ⟨91660, by norm_num⟩, p := 1184357, hp := Block91392.hp1184357, r := 491599, t := 353182, hrt := by decide, hc1 := Block91392.hc11184357, hpExp := Block91392.hpExp1184357, ht := by decide },
  { original := ⟨91661, by norm_num⟩, p := 1184363, hp := Block91392.hp1184363, r := 20284, t := 273245, hrt := by decide, hc1 := Block91392.hc11184363, hpExp := Block91392.hpExp1184363, ht := by decide },
  { original := ⟨91662, by norm_num⟩, p := 1184369, hp := Block91392.hp1184369, r := 571680, t := 418068, hrt := by decide, hc1 := Block91392.hc11184369, hpExp := Block91392.hpExp1184369, ht := by decide },
  { original := ⟨91663, by norm_num⟩, p := 1184377, hp := Block91392.hp1184377, r := 421479, t := 610250, hrt := by decide, hc1 := Block91392.hc11184377, hpExp := Block91392.hpExp1184377, ht := by decide },
  { original := ⟨91664, by norm_num⟩, p := 1184399, hp := Block91392.hp1184399, r := 685855, t := 767341, hrt := by decide, hc1 := Block91392.hc11184399, hpExp := Block91392.hpExp1184399, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime91392 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert91392 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert91392_original : CertSeq 91392 cert91392 := by intro i; fin_cases i <;> rfl

theorem cert91392_rawRoot (i : Fin 256) : rawEval (cert91392 i).p (cert91392 i).r = 0 := by
  exact cert_rawRoot (cert91392 i)

@[simp] theorem prime91392_absNorm (i : Fin 256) :
    (prime91392 i).asIdeal.absNorm = (cert91392 i).p := by
  simp [prime91392]

@[simp] theorem prime91392_inertiaDeg (i : Fin 256) :
    (prime91392 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime91392]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert91392_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert91392_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime91392_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime91392_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
