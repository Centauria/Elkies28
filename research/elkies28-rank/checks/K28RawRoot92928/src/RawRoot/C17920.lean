import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block17920
theorem hp198971 : Nat.Prime 198971 := by norm_num
theorem hc1198971 : (K28Cubic.c1 : ZMod 198971) ≠ 0 := by decide
theorem hpExp198971 : ¬ 198971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 198971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp198977 : Nat.Prime 198977 := by norm_num
theorem hc1198977 : (K28Cubic.c1 : ZMod 198977) ≠ 0 := by decide
theorem hpExp198977 : ¬ 198977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 198977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp198997 : Nat.Prime 198997 := by norm_num
theorem hc1198997 : (K28Cubic.c1 : ZMod 198997) ≠ 0 := by decide
theorem hpExp198997 : ¬ 198997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 198997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp199021 : Nat.Prime 199021 := by norm_num
theorem hc1199021 : (K28Cubic.c1 : ZMod 199021) ≠ 0 := by decide
theorem hpExp199021 : ¬ 199021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 199021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp199039 : Nat.Prime 199039 := by norm_num
theorem hc1199039 : (K28Cubic.c1 : ZMod 199039) ≠ 0 := by decide
theorem hpExp199039 : ¬ 199039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 199039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp199049 : Nat.Prime 199049 := by norm_num
theorem hc1199049 : (K28Cubic.c1 : ZMod 199049) ≠ 0 := by decide
theorem hpExp199049 : ¬ 199049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 199049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp199081 : Nat.Prime 199081 := by norm_num
theorem hc1199081 : (K28Cubic.c1 : ZMod 199081) ≠ 0 := by decide
theorem hpExp199081 : ¬ 199081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 199081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp199103 : Nat.Prime 199103 := by norm_num
theorem hc1199103 : (K28Cubic.c1 : ZMod 199103) ≠ 0 := by decide
theorem hpExp199103 : ¬ 199103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 199103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp199109 : Nat.Prime 199109 := by norm_num
theorem hc1199109 : (K28Cubic.c1 : ZMod 199109) ≠ 0 := by decide
theorem hpExp199109 : ¬ 199109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 199109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp199151 : Nat.Prime 199151 := by norm_num
theorem hc1199151 : (K28Cubic.c1 : ZMod 199151) ≠ 0 := by decide
theorem hpExp199151 : ¬ 199151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 199151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp199193 : Nat.Prime 199193 := by norm_num
theorem hc1199193 : (K28Cubic.c1 : ZMod 199193) ≠ 0 := by decide
theorem hpExp199193 : ¬ 199193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 199193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp199211 : Nat.Prime 199211 := by norm_num
theorem hc1199211 : (K28Cubic.c1 : ZMod 199211) ≠ 0 := by decide
theorem hpExp199211 : ¬ 199211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 199211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp199247 : Nat.Prime 199247 := by norm_num
theorem hc1199247 : (K28Cubic.c1 : ZMod 199247) ≠ 0 := by decide
theorem hpExp199247 : ¬ 199247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 199247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp199261 : Nat.Prime 199261 := by norm_num
theorem hc1199261 : (K28Cubic.c1 : ZMod 199261) ≠ 0 := by decide
theorem hpExp199261 : ¬ 199261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 199261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp199289 : Nat.Prime 199289 := by norm_num
theorem hc1199289 : (K28Cubic.c1 : ZMod 199289) ≠ 0 := by decide
theorem hpExp199289 : ¬ 199289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 199289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp199313 : Nat.Prime 199313 := by norm_num
theorem hc1199313 : (K28Cubic.c1 : ZMod 199313) ≠ 0 := by decide
theorem hpExp199313 : ¬ 199313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 199313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp199321 : Nat.Prime 199321 := by norm_num
theorem hc1199321 : (K28Cubic.c1 : ZMod 199321) ≠ 0 := by decide
theorem hpExp199321 : ¬ 199321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 199321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp199337 : Nat.Prime 199337 := by norm_num
theorem hc1199337 : (K28Cubic.c1 : ZMod 199337) ≠ 0 := by decide
theorem hpExp199337 : ¬ 199337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 199337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp199343 : Nat.Prime 199343 := by norm_num
theorem hc1199343 : (K28Cubic.c1 : ZMod 199343) ≠ 0 := by decide
theorem hpExp199343 : ¬ 199343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 199343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp199357 : Nat.Prime 199357 := by norm_num
theorem hc1199357 : (K28Cubic.c1 : ZMod 199357) ≠ 0 := by decide
theorem hpExp199357 : ¬ 199357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 199357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp199399 : Nat.Prime 199399 := by norm_num
theorem hc1199399 : (K28Cubic.c1 : ZMod 199399) ≠ 0 := by decide
theorem hpExp199399 : ¬ 199399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 199399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp199411 : Nat.Prime 199411 := by norm_num
theorem hc1199411 : (K28Cubic.c1 : ZMod 199411) ≠ 0 := by decide
theorem hpExp199411 : ¬ 199411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 199411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp199417 : Nat.Prime 199417 := by norm_num
theorem hc1199417 : (K28Cubic.c1 : ZMod 199417) ≠ 0 := by decide
theorem hpExp199417 : ¬ 199417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 199417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp199429 : Nat.Prime 199429 := by norm_num
theorem hc1199429 : (K28Cubic.c1 : ZMod 199429) ≠ 0 := by decide
theorem hpExp199429 : ¬ 199429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 199429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp199447 : Nat.Prime 199447 := by norm_num
theorem hc1199447 : (K28Cubic.c1 : ZMod 199447) ≠ 0 := by decide
theorem hpExp199447 : ¬ 199447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 199447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp199453 : Nat.Prime 199453 := by norm_num
theorem hc1199453 : (K28Cubic.c1 : ZMod 199453) ≠ 0 := by decide
theorem hpExp199453 : ¬ 199453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 199453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp199457 : Nat.Prime 199457 := by norm_num
theorem hc1199457 : (K28Cubic.c1 : ZMod 199457) ≠ 0 := by decide
theorem hpExp199457 : ¬ 199457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 199457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp199483 : Nat.Prime 199483 := by norm_num
theorem hc1199483 : (K28Cubic.c1 : ZMod 199483) ≠ 0 := by decide
theorem hpExp199483 : ¬ 199483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 199483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp199487 : Nat.Prime 199487 := by norm_num
theorem hc1199487 : (K28Cubic.c1 : ZMod 199487) ≠ 0 := by decide
theorem hpExp199487 : ¬ 199487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 199487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp199489 : Nat.Prime 199489 := by norm_num
theorem hc1199489 : (K28Cubic.c1 : ZMod 199489) ≠ 0 := by decide
theorem hpExp199489 : ¬ 199489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 199489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp199499 : Nat.Prime 199499 := by norm_num
theorem hc1199499 : (K28Cubic.c1 : ZMod 199499) ≠ 0 := by decide
theorem hpExp199499 : ¬ 199499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 199499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp199501 : Nat.Prime 199501 := by norm_num
theorem hc1199501 : (K28Cubic.c1 : ZMod 199501) ≠ 0 := by decide
theorem hpExp199501 : ¬ 199501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 199501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp199523 : Nat.Prime 199523 := by norm_num
theorem hc1199523 : (K28Cubic.c1 : ZMod 199523) ≠ 0 := by decide
theorem hpExp199523 : ¬ 199523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 199523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp199559 : Nat.Prime 199559 := by norm_num
theorem hc1199559 : (K28Cubic.c1 : ZMod 199559) ≠ 0 := by decide
theorem hpExp199559 : ¬ 199559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 199559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp199567 : Nat.Prime 199567 := by norm_num
theorem hc1199567 : (K28Cubic.c1 : ZMod 199567) ≠ 0 := by decide
theorem hpExp199567 : ¬ 199567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 199567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp199583 : Nat.Prime 199583 := by norm_num
theorem hc1199583 : (K28Cubic.c1 : ZMod 199583) ≠ 0 := by decide
theorem hpExp199583 : ¬ 199583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 199583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp199601 : Nat.Prime 199601 := by norm_num
theorem hc1199601 : (K28Cubic.c1 : ZMod 199601) ≠ 0 := by decide
theorem hpExp199601 : ¬ 199601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 199601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp199637 : Nat.Prime 199637 := by norm_num
theorem hc1199637 : (K28Cubic.c1 : ZMod 199637) ≠ 0 := by decide
theorem hpExp199637 : ¬ 199637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 199637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp199657 : Nat.Prime 199657 := by norm_num
theorem hc1199657 : (K28Cubic.c1 : ZMod 199657) ≠ 0 := by decide
theorem hpExp199657 : ¬ 199657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 199657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp199669 : Nat.Prime 199669 := by norm_num
theorem hc1199669 : (K28Cubic.c1 : ZMod 199669) ≠ 0 := by decide
theorem hpExp199669 : ¬ 199669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 199669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp199673 : Nat.Prime 199673 := by norm_num
theorem hc1199673 : (K28Cubic.c1 : ZMod 199673) ≠ 0 := by decide
theorem hpExp199673 : ¬ 199673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 199673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp199679 : Nat.Prime 199679 := by norm_num
theorem hc1199679 : (K28Cubic.c1 : ZMod 199679) ≠ 0 := by decide
theorem hpExp199679 : ¬ 199679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 199679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp199697 : Nat.Prime 199697 := by norm_num
theorem hc1199697 : (K28Cubic.c1 : ZMod 199697) ≠ 0 := by decide
theorem hpExp199697 : ¬ 199697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 199697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp199721 : Nat.Prime 199721 := by norm_num
theorem hc1199721 : (K28Cubic.c1 : ZMod 199721) ≠ 0 := by decide
theorem hpExp199721 : ¬ 199721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 199721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp199739 : Nat.Prime 199739 := by norm_num
theorem hc1199739 : (K28Cubic.c1 : ZMod 199739) ≠ 0 := by decide
theorem hpExp199739 : ¬ 199739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 199739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp199751 : Nat.Prime 199751 := by norm_num
theorem hc1199751 : (K28Cubic.c1 : ZMod 199751) ≠ 0 := by decide
theorem hpExp199751 : ¬ 199751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 199751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp199753 : Nat.Prime 199753 := by norm_num
theorem hc1199753 : (K28Cubic.c1 : ZMod 199753) ≠ 0 := by decide
theorem hpExp199753 : ¬ 199753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 199753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp199777 : Nat.Prime 199777 := by norm_num
theorem hc1199777 : (K28Cubic.c1 : ZMod 199777) ≠ 0 := by decide
theorem hpExp199777 : ¬ 199777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 199777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp199783 : Nat.Prime 199783 := by norm_num
theorem hc1199783 : (K28Cubic.c1 : ZMod 199783) ≠ 0 := by decide
theorem hpExp199783 : ¬ 199783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 199783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp199811 : Nat.Prime 199811 := by norm_num
theorem hc1199811 : (K28Cubic.c1 : ZMod 199811) ≠ 0 := by decide
theorem hpExp199811 : ¬ 199811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 199811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp199813 : Nat.Prime 199813 := by norm_num
theorem hc1199813 : (K28Cubic.c1 : ZMod 199813) ≠ 0 := by decide
theorem hpExp199813 : ¬ 199813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 199813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp199819 : Nat.Prime 199819 := by norm_num
theorem hc1199819 : (K28Cubic.c1 : ZMod 199819) ≠ 0 := by decide
theorem hpExp199819 : ¬ 199819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 199819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp199853 : Nat.Prime 199853 := by norm_num
theorem hc1199853 : (K28Cubic.c1 : ZMod 199853) ≠ 0 := by decide
theorem hpExp199853 : ¬ 199853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 199853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp199873 : Nat.Prime 199873 := by norm_num
theorem hc1199873 : (K28Cubic.c1 : ZMod 199873) ≠ 0 := by decide
theorem hpExp199873 : ¬ 199873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 199873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp199877 : Nat.Prime 199877 := by norm_num
theorem hc1199877 : (K28Cubic.c1 : ZMod 199877) ≠ 0 := by decide
theorem hpExp199877 : ¬ 199877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 199877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp199889 : Nat.Prime 199889 := by norm_num
theorem hc1199889 : (K28Cubic.c1 : ZMod 199889) ≠ 0 := by decide
theorem hpExp199889 : ¬ 199889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 199889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp199921 : Nat.Prime 199921 := by norm_num
theorem hc1199921 : (K28Cubic.c1 : ZMod 199921) ≠ 0 := by decide
theorem hpExp199921 : ¬ 199921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 199921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp199931 : Nat.Prime 199931 := by norm_num
theorem hc1199931 : (K28Cubic.c1 : ZMod 199931) ≠ 0 := by decide
theorem hpExp199931 : ¬ 199931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 199931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp199933 : Nat.Prime 199933 := by norm_num
theorem hc1199933 : (K28Cubic.c1 : ZMod 199933) ≠ 0 := by decide
theorem hpExp199933 : ¬ 199933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 199933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp199967 : Nat.Prime 199967 := by norm_num
theorem hc1199967 : (K28Cubic.c1 : ZMod 199967) ≠ 0 := by decide
theorem hpExp199967 : ¬ 199967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 199967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp200003 : Nat.Prime 200003 := by norm_num
theorem hc1200003 : (K28Cubic.c1 : ZMod 200003) ≠ 0 := by decide
theorem hpExp200003 : ¬ 200003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 200003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp200029 : Nat.Prime 200029 := by norm_num
theorem hc1200029 : (K28Cubic.c1 : ZMod 200029) ≠ 0 := by decide
theorem hpExp200029 : ¬ 200029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 200029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp200041 : Nat.Prime 200041 := by norm_num
theorem hc1200041 : (K28Cubic.c1 : ZMod 200041) ≠ 0 := by decide
theorem hpExp200041 : ¬ 200041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 200041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp200087 : Nat.Prime 200087 := by norm_num
theorem hc1200087 : (K28Cubic.c1 : ZMod 200087) ≠ 0 := by decide
theorem hpExp200087 : ¬ 200087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 200087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp200153 : Nat.Prime 200153 := by norm_num
theorem hc1200153 : (K28Cubic.c1 : ZMod 200153) ≠ 0 := by decide
theorem hpExp200153 : ¬ 200153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 200153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp200159 : Nat.Prime 200159 := by norm_num
theorem hc1200159 : (K28Cubic.c1 : ZMod 200159) ≠ 0 := by decide
theorem hpExp200159 : ¬ 200159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 200159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp200171 : Nat.Prime 200171 := by norm_num
theorem hc1200171 : (K28Cubic.c1 : ZMod 200171) ≠ 0 := by decide
theorem hpExp200171 : ¬ 200171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 200171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp200191 : Nat.Prime 200191 := by norm_num
theorem hc1200191 : (K28Cubic.c1 : ZMod 200191) ≠ 0 := by decide
theorem hpExp200191 : ¬ 200191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 200191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp200201 : Nat.Prime 200201 := by norm_num
theorem hc1200201 : (K28Cubic.c1 : ZMod 200201) ≠ 0 := by decide
theorem hpExp200201 : ¬ 200201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 200201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp200227 : Nat.Prime 200227 := by norm_num
theorem hc1200227 : (K28Cubic.c1 : ZMod 200227) ≠ 0 := by decide
theorem hpExp200227 : ¬ 200227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 200227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp200231 : Nat.Prime 200231 := by norm_num
theorem hc1200231 : (K28Cubic.c1 : ZMod 200231) ≠ 0 := by decide
theorem hpExp200231 : ¬ 200231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 200231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp200257 : Nat.Prime 200257 := by norm_num
theorem hc1200257 : (K28Cubic.c1 : ZMod 200257) ≠ 0 := by decide
theorem hpExp200257 : ¬ 200257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 200257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp200293 : Nat.Prime 200293 := by norm_num
theorem hc1200293 : (K28Cubic.c1 : ZMod 200293) ≠ 0 := by decide
theorem hpExp200293 : ¬ 200293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 200293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp200329 : Nat.Prime 200329 := by norm_num
theorem hc1200329 : (K28Cubic.c1 : ZMod 200329) ≠ 0 := by decide
theorem hpExp200329 : ¬ 200329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 200329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp200341 : Nat.Prime 200341 := by norm_num
theorem hc1200341 : (K28Cubic.c1 : ZMod 200341) ≠ 0 := by decide
theorem hpExp200341 : ¬ 200341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 200341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp200371 : Nat.Prime 200371 := by norm_num
theorem hc1200371 : (K28Cubic.c1 : ZMod 200371) ≠ 0 := by decide
theorem hpExp200371 : ¬ 200371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 200371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp200381 : Nat.Prime 200381 := by norm_num
theorem hc1200381 : (K28Cubic.c1 : ZMod 200381) ≠ 0 := by decide
theorem hpExp200381 : ¬ 200381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 200381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp200383 : Nat.Prime 200383 := by norm_num
theorem hc1200383 : (K28Cubic.c1 : ZMod 200383) ≠ 0 := by decide
theorem hpExp200383 : ¬ 200383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 200383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp200401 : Nat.Prime 200401 := by norm_num
theorem hc1200401 : (K28Cubic.c1 : ZMod 200401) ≠ 0 := by decide
theorem hpExp200401 : ¬ 200401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 200401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp200437 : Nat.Prime 200437 := by norm_num
theorem hc1200437 : (K28Cubic.c1 : ZMod 200437) ≠ 0 := by decide
theorem hpExp200437 : ¬ 200437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 200437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp200443 : Nat.Prime 200443 := by norm_num
theorem hc1200443 : (K28Cubic.c1 : ZMod 200443) ≠ 0 := by decide
theorem hpExp200443 : ¬ 200443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 200443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp200461 : Nat.Prime 200461 := by norm_num
theorem hc1200461 : (K28Cubic.c1 : ZMod 200461) ≠ 0 := by decide
theorem hpExp200461 : ¬ 200461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 200461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp200467 : Nat.Prime 200467 := by norm_num
theorem hc1200467 : (K28Cubic.c1 : ZMod 200467) ≠ 0 := by decide
theorem hpExp200467 : ¬ 200467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 200467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp200483 : Nat.Prime 200483 := by norm_num
theorem hc1200483 : (K28Cubic.c1 : ZMod 200483) ≠ 0 := by decide
theorem hpExp200483 : ¬ 200483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 200483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp200579 : Nat.Prime 200579 := by norm_num
theorem hc1200579 : (K28Cubic.c1 : ZMod 200579) ≠ 0 := by decide
theorem hpExp200579 : ¬ 200579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 200579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp200587 : Nat.Prime 200587 := by norm_num
theorem hc1200587 : (K28Cubic.c1 : ZMod 200587) ≠ 0 := by decide
theorem hpExp200587 : ¬ 200587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 200587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp200597 : Nat.Prime 200597 := by norm_num
theorem hc1200597 : (K28Cubic.c1 : ZMod 200597) ≠ 0 := by decide
theorem hpExp200597 : ¬ 200597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 200597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp200609 : Nat.Prime 200609 := by norm_num
theorem hc1200609 : (K28Cubic.c1 : ZMod 200609) ≠ 0 := by decide
theorem hpExp200609 : ¬ 200609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 200609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp200639 : Nat.Prime 200639 := by norm_num
theorem hc1200639 : (K28Cubic.c1 : ZMod 200639) ≠ 0 := by decide
theorem hpExp200639 : ¬ 200639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 200639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp200657 : Nat.Prime 200657 := by norm_num
theorem hc1200657 : (K28Cubic.c1 : ZMod 200657) ≠ 0 := by decide
theorem hpExp200657 : ¬ 200657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 200657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp200671 : Nat.Prime 200671 := by norm_num
theorem hc1200671 : (K28Cubic.c1 : ZMod 200671) ≠ 0 := by decide
theorem hpExp200671 : ¬ 200671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 200671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp200689 : Nat.Prime 200689 := by norm_num
theorem hc1200689 : (K28Cubic.c1 : ZMod 200689) ≠ 0 := by decide
theorem hpExp200689 : ¬ 200689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 200689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp200699 : Nat.Prime 200699 := by norm_num
theorem hc1200699 : (K28Cubic.c1 : ZMod 200699) ≠ 0 := by decide
theorem hpExp200699 : ¬ 200699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 200699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp200723 : Nat.Prime 200723 := by norm_num
theorem hc1200723 : (K28Cubic.c1 : ZMod 200723) ≠ 0 := by decide
theorem hpExp200723 : ¬ 200723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 200723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp200771 : Nat.Prime 200771 := by norm_num
theorem hc1200771 : (K28Cubic.c1 : ZMod 200771) ≠ 0 := by decide
theorem hpExp200771 : ¬ 200771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 200771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp200789 : Nat.Prime 200789 := by norm_num
theorem hc1200789 : (K28Cubic.c1 : ZMod 200789) ≠ 0 := by decide
theorem hpExp200789 : ¬ 200789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 200789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp200807 : Nat.Prime 200807 := by norm_num
theorem hc1200807 : (K28Cubic.c1 : ZMod 200807) ≠ 0 := by decide
theorem hpExp200807 : ¬ 200807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 200807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp200843 : Nat.Prime 200843 := by norm_num
theorem hc1200843 : (K28Cubic.c1 : ZMod 200843) ≠ 0 := by decide
theorem hpExp200843 : ¬ 200843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 200843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp200861 : Nat.Prime 200861 := by norm_num
theorem hc1200861 : (K28Cubic.c1 : ZMod 200861) ≠ 0 := by decide
theorem hpExp200861 : ¬ 200861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 200861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp200867 : Nat.Prime 200867 := by norm_num
theorem hc1200867 : (K28Cubic.c1 : ZMod 200867) ≠ 0 := by decide
theorem hpExp200867 : ¬ 200867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 200867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp200869 : Nat.Prime 200869 := by norm_num
theorem hc1200869 : (K28Cubic.c1 : ZMod 200869) ≠ 0 := by decide
theorem hpExp200869 : ¬ 200869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 200869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp200881 : Nat.Prime 200881 := by norm_num
theorem hc1200881 : (K28Cubic.c1 : ZMod 200881) ≠ 0 := by decide
theorem hpExp200881 : ¬ 200881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 200881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp200899 : Nat.Prime 200899 := by norm_num
theorem hc1200899 : (K28Cubic.c1 : ZMod 200899) ≠ 0 := by decide
theorem hpExp200899 : ¬ 200899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 200899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp200903 : Nat.Prime 200903 := by norm_num
theorem hc1200903 : (K28Cubic.c1 : ZMod 200903) ≠ 0 := by decide
theorem hpExp200903 : ¬ 200903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 200903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp200927 : Nat.Prime 200927 := by norm_num
theorem hc1200927 : (K28Cubic.c1 : ZMod 200927) ≠ 0 := by decide
theorem hpExp200927 : ¬ 200927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 200927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp200929 : Nat.Prime 200929 := by norm_num
theorem hc1200929 : (K28Cubic.c1 : ZMod 200929) ≠ 0 := by decide
theorem hpExp200929 : ¬ 200929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 200929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp201007 : Nat.Prime 201007 := by norm_num
theorem hc1201007 : (K28Cubic.c1 : ZMod 201007) ≠ 0 := by decide
theorem hpExp201007 : ¬ 201007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 201007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp201031 : Nat.Prime 201031 := by norm_num
theorem hc1201031 : (K28Cubic.c1 : ZMod 201031) ≠ 0 := by decide
theorem hpExp201031 : ¬ 201031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 201031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp201049 : Nat.Prime 201049 := by norm_num
theorem hc1201049 : (K28Cubic.c1 : ZMod 201049) ≠ 0 := by decide
theorem hpExp201049 : ¬ 201049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 201049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp201073 : Nat.Prime 201073 := by norm_num
theorem hc1201073 : (K28Cubic.c1 : ZMod 201073) ≠ 0 := by decide
theorem hpExp201073 : ¬ 201073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 201073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp201101 : Nat.Prime 201101 := by norm_num
theorem hc1201101 : (K28Cubic.c1 : ZMod 201101) ≠ 0 := by decide
theorem hpExp201101 : ¬ 201101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 201101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp201121 : Nat.Prime 201121 := by norm_num
theorem hc1201121 : (K28Cubic.c1 : ZMod 201121) ≠ 0 := by decide
theorem hpExp201121 : ¬ 201121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 201121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp201139 : Nat.Prime 201139 := by norm_num
theorem hc1201139 : (K28Cubic.c1 : ZMod 201139) ≠ 0 := by decide
theorem hpExp201139 : ¬ 201139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 201139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp201163 : Nat.Prime 201163 := by norm_num
theorem hc1201163 : (K28Cubic.c1 : ZMod 201163) ≠ 0 := by decide
theorem hpExp201163 : ¬ 201163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 201163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp201167 : Nat.Prime 201167 := by norm_num
theorem hc1201167 : (K28Cubic.c1 : ZMod 201167) ≠ 0 := by decide
theorem hpExp201167 : ¬ 201167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 201167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp201203 : Nat.Prime 201203 := by norm_num
theorem hc1201203 : (K28Cubic.c1 : ZMod 201203) ≠ 0 := by decide
theorem hpExp201203 : ¬ 201203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 201203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp201209 : Nat.Prime 201209 := by norm_num
theorem hc1201209 : (K28Cubic.c1 : ZMod 201209) ≠ 0 := by decide
theorem hpExp201209 : ¬ 201209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 201209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp201233 : Nat.Prime 201233 := by norm_num
theorem hc1201233 : (K28Cubic.c1 : ZMod 201233) ≠ 0 := by decide
theorem hpExp201233 : ¬ 201233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 201233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp201247 : Nat.Prime 201247 := by norm_num
theorem hc1201247 : (K28Cubic.c1 : ZMod 201247) ≠ 0 := by decide
theorem hpExp201247 : ¬ 201247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 201247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp201251 : Nat.Prime 201251 := by norm_num
theorem hc1201251 : (K28Cubic.c1 : ZMod 201251) ≠ 0 := by decide
theorem hpExp201251 : ¬ 201251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 201251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp201281 : Nat.Prime 201281 := by norm_num
theorem hc1201281 : (K28Cubic.c1 : ZMod 201281) ≠ 0 := by decide
theorem hpExp201281 : ¬ 201281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 201281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp201287 : Nat.Prime 201287 := by norm_num
theorem hc1201287 : (K28Cubic.c1 : ZMod 201287) ≠ 0 := by decide
theorem hpExp201287 : ¬ 201287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 201287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp201359 : Nat.Prime 201359 := by norm_num
theorem hc1201359 : (K28Cubic.c1 : ZMod 201359) ≠ 0 := by decide
theorem hpExp201359 : ¬ 201359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 201359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp201401 : Nat.Prime 201401 := by norm_num
theorem hc1201401 : (K28Cubic.c1 : ZMod 201401) ≠ 0 := by decide
theorem hpExp201401 : ¬ 201401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 201401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp201437 : Nat.Prime 201437 := by norm_num
theorem hc1201437 : (K28Cubic.c1 : ZMod 201437) ≠ 0 := by decide
theorem hpExp201437 : ¬ 201437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 201437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp201451 : Nat.Prime 201451 := by norm_num
theorem hc1201451 : (K28Cubic.c1 : ZMod 201451) ≠ 0 := by decide
theorem hpExp201451 : ¬ 201451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 201451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp201473 : Nat.Prime 201473 := by norm_num
theorem hc1201473 : (K28Cubic.c1 : ZMod 201473) ≠ 0 := by decide
theorem hpExp201473 : ¬ 201473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 201473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp201511 : Nat.Prime 201511 := by norm_num
theorem hc1201511 : (K28Cubic.c1 : ZMod 201511) ≠ 0 := by decide
theorem hpExp201511 : ¬ 201511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 201511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp201517 : Nat.Prime 201517 := by norm_num
theorem hc1201517 : (K28Cubic.c1 : ZMod 201517) ≠ 0 := by decide
theorem hpExp201517 : ¬ 201517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 201517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp201547 : Nat.Prime 201547 := by norm_num
theorem hc1201547 : (K28Cubic.c1 : ZMod 201547) ≠ 0 := by decide
theorem hpExp201547 : ¬ 201547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 201547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp201577 : Nat.Prime 201577 := by norm_num
theorem hc1201577 : (K28Cubic.c1 : ZMod 201577) ≠ 0 := by decide
theorem hpExp201577 : ¬ 201577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 201577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp201581 : Nat.Prime 201581 := by norm_num
theorem hc1201581 : (K28Cubic.c1 : ZMod 201581) ≠ 0 := by decide
theorem hpExp201581 : ¬ 201581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 201581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp201589 : Nat.Prime 201589 := by norm_num
theorem hc1201589 : (K28Cubic.c1 : ZMod 201589) ≠ 0 := by decide
theorem hpExp201589 : ¬ 201589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 201589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp201611 : Nat.Prime 201611 := by norm_num
theorem hc1201611 : (K28Cubic.c1 : ZMod 201611) ≠ 0 := by decide
theorem hpExp201611 : ¬ 201611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 201611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp201623 : Nat.Prime 201623 := by norm_num
theorem hc1201623 : (K28Cubic.c1 : ZMod 201623) ≠ 0 := by decide
theorem hpExp201623 : ¬ 201623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 201623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp201653 : Nat.Prime 201653 := by norm_num
theorem hc1201653 : (K28Cubic.c1 : ZMod 201653) ≠ 0 := by decide
theorem hpExp201653 : ¬ 201653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 201653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp201667 : Nat.Prime 201667 := by norm_num
theorem hc1201667 : (K28Cubic.c1 : ZMod 201667) ≠ 0 := by decide
theorem hpExp201667 : ¬ 201667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 201667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp201683 : Nat.Prime 201683 := by norm_num
theorem hc1201683 : (K28Cubic.c1 : ZMod 201683) ≠ 0 := by decide
theorem hpExp201683 : ¬ 201683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 201683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp201731 : Nat.Prime 201731 := by norm_num
theorem hc1201731 : (K28Cubic.c1 : ZMod 201731) ≠ 0 := by decide
theorem hpExp201731 : ¬ 201731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 201731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp201743 : Nat.Prime 201743 := by norm_num
theorem hc1201743 : (K28Cubic.c1 : ZMod 201743) ≠ 0 := by decide
theorem hpExp201743 : ¬ 201743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 201743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp201757 : Nat.Prime 201757 := by norm_num
theorem hc1201757 : (K28Cubic.c1 : ZMod 201757) ≠ 0 := by decide
theorem hpExp201757 : ¬ 201757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 201757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp201769 : Nat.Prime 201769 := by norm_num
theorem hc1201769 : (K28Cubic.c1 : ZMod 201769) ≠ 0 := by decide
theorem hpExp201769 : ¬ 201769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 201769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp201781 : Nat.Prime 201781 := by norm_num
theorem hc1201781 : (K28Cubic.c1 : ZMod 201781) ≠ 0 := by decide
theorem hpExp201781 : ¬ 201781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 201781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp201797 : Nat.Prime 201797 := by norm_num
theorem hc1201797 : (K28Cubic.c1 : ZMod 201797) ≠ 0 := by decide
theorem hpExp201797 : ¬ 201797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 201797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp201809 : Nat.Prime 201809 := by norm_num
theorem hc1201809 : (K28Cubic.c1 : ZMod 201809) ≠ 0 := by decide
theorem hpExp201809 : ¬ 201809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 201809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp201821 : Nat.Prime 201821 := by norm_num
theorem hc1201821 : (K28Cubic.c1 : ZMod 201821) ≠ 0 := by decide
theorem hpExp201821 : ¬ 201821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 201821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp201823 : Nat.Prime 201823 := by norm_num
theorem hc1201823 : (K28Cubic.c1 : ZMod 201823) ≠ 0 := by decide
theorem hpExp201823 : ¬ 201823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 201823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp201829 : Nat.Prime 201829 := by norm_num
theorem hc1201829 : (K28Cubic.c1 : ZMod 201829) ≠ 0 := by decide
theorem hpExp201829 : ¬ 201829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 201829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp201833 : Nat.Prime 201833 := by norm_num
theorem hc1201833 : (K28Cubic.c1 : ZMod 201833) ≠ 0 := by decide
theorem hpExp201833 : ¬ 201833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 201833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp201889 : Nat.Prime 201889 := by norm_num
theorem hc1201889 : (K28Cubic.c1 : ZMod 201889) ≠ 0 := by decide
theorem hpExp201889 : ¬ 201889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 201889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp201893 : Nat.Prime 201893 := by norm_num
theorem hc1201893 : (K28Cubic.c1 : ZMod 201893) ≠ 0 := by decide
theorem hpExp201893 : ¬ 201893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 201893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp201907 : Nat.Prime 201907 := by norm_num
theorem hc1201907 : (K28Cubic.c1 : ZMod 201907) ≠ 0 := by decide
theorem hpExp201907 : ¬ 201907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 201907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp201911 : Nat.Prime 201911 := by norm_num
theorem hc1201911 : (K28Cubic.c1 : ZMod 201911) ≠ 0 := by decide
theorem hpExp201911 : ¬ 201911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 201911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp201923 : Nat.Prime 201923 := by norm_num
theorem hc1201923 : (K28Cubic.c1 : ZMod 201923) ≠ 0 := by decide
theorem hpExp201923 : ¬ 201923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 201923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp201937 : Nat.Prime 201937 := by norm_num
theorem hc1201937 : (K28Cubic.c1 : ZMod 201937) ≠ 0 := by decide
theorem hpExp201937 : ¬ 201937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 201937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp201947 : Nat.Prime 201947 := by norm_num
theorem hc1201947 : (K28Cubic.c1 : ZMod 201947) ≠ 0 := by decide
theorem hpExp201947 : ¬ 201947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 201947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp201961 : Nat.Prime 201961 := by norm_num
theorem hc1201961 : (K28Cubic.c1 : ZMod 201961) ≠ 0 := by decide
theorem hpExp201961 : ¬ 201961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 201961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp201979 : Nat.Prime 201979 := by norm_num
theorem hc1201979 : (K28Cubic.c1 : ZMod 201979) ≠ 0 := by decide
theorem hpExp201979 : ¬ 201979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 201979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp201997 : Nat.Prime 201997 := by norm_num
theorem hc1201997 : (K28Cubic.c1 : ZMod 201997) ≠ 0 := by decide
theorem hpExp201997 : ¬ 201997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 201997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp202001 : Nat.Prime 202001 := by norm_num
theorem hc1202001 : (K28Cubic.c1 : ZMod 202001) ≠ 0 := by decide
theorem hpExp202001 : ¬ 202001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 202001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp202021 : Nat.Prime 202021 := by norm_num
theorem hc1202021 : (K28Cubic.c1 : ZMod 202021) ≠ 0 := by decide
theorem hpExp202021 : ¬ 202021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 202021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp202049 : Nat.Prime 202049 := by norm_num
theorem hc1202049 : (K28Cubic.c1 : ZMod 202049) ≠ 0 := by decide
theorem hpExp202049 : ¬ 202049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 202049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp202061 : Nat.Prime 202061 := by norm_num
theorem hc1202061 : (K28Cubic.c1 : ZMod 202061) ≠ 0 := by decide
theorem hpExp202061 : ¬ 202061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 202061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp202063 : Nat.Prime 202063 := by norm_num
theorem hc1202063 : (K28Cubic.c1 : ZMod 202063) ≠ 0 := by decide
theorem hpExp202063 : ¬ 202063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 202063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp202087 : Nat.Prime 202087 := by norm_num
theorem hc1202087 : (K28Cubic.c1 : ZMod 202087) ≠ 0 := by decide
theorem hpExp202087 : ¬ 202087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 202087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp202121 : Nat.Prime 202121 := by norm_num
theorem hc1202121 : (K28Cubic.c1 : ZMod 202121) ≠ 0 := by decide
theorem hpExp202121 : ¬ 202121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 202121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp202127 : Nat.Prime 202127 := by norm_num
theorem hc1202127 : (K28Cubic.c1 : ZMod 202127) ≠ 0 := by decide
theorem hpExp202127 : ¬ 202127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 202127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp202129 : Nat.Prime 202129 := by norm_num
theorem hc1202129 : (K28Cubic.c1 : ZMod 202129) ≠ 0 := by decide
theorem hpExp202129 : ¬ 202129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 202129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp202183 : Nat.Prime 202183 := by norm_num
theorem hc1202183 : (K28Cubic.c1 : ZMod 202183) ≠ 0 := by decide
theorem hpExp202183 : ¬ 202183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 202183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp202187 : Nat.Prime 202187 := by norm_num
theorem hc1202187 : (K28Cubic.c1 : ZMod 202187) ≠ 0 := by decide
theorem hpExp202187 : ¬ 202187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 202187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp202219 : Nat.Prime 202219 := by norm_num
theorem hc1202219 : (K28Cubic.c1 : ZMod 202219) ≠ 0 := by decide
theorem hpExp202219 : ¬ 202219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 202219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp202231 : Nat.Prime 202231 := by norm_num
theorem hc1202231 : (K28Cubic.c1 : ZMod 202231) ≠ 0 := by decide
theorem hpExp202231 : ¬ 202231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 202231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block17920

/-- Raw-root certificates 17920 through 18175; original columns are stored explicitly. -/
def cert17920 : Fin 256 → RootCert := ![
  { original := ⟨17937, by norm_num⟩, p := 198971, hp := Block17920.hp198971, r := 41387, t := 146895, hrt := by decide, hc1 := Block17920.hc1198971, hpExp := Block17920.hpExp198971, ht := by decide },
  { original := ⟨17938, by norm_num⟩, p := 198977, hp := Block17920.hp198977, r := 33834, t := 104025, hrt := by decide, hc1 := Block17920.hc1198977, hpExp := Block17920.hpExp198977, ht := by decide },
  { original := ⟨17939, by norm_num⟩, p := 198997, hp := Block17920.hp198997, r := 43824, t := 75459, hrt := by decide, hc1 := Block17920.hc1198997, hpExp := Block17920.hpExp198997, ht := by decide },
  { original := ⟨17940, by norm_num⟩, p := 199021, hp := Block17920.hp199021, r := 168034, t := 159017, hrt := by decide, hc1 := Block17920.hc1199021, hpExp := Block17920.hpExp199021, ht := by decide },
  { original := ⟨17941, by norm_num⟩, p := 199039, hp := Block17920.hp199039, r := 76616, t := 167427, hrt := by decide, hc1 := Block17920.hc1199039, hpExp := Block17920.hpExp199039, ht := by decide },
  { original := ⟨17942, by norm_num⟩, p := 199049, hp := Block17920.hp199049, r := 127143, t := 139358, hrt := by decide, hc1 := Block17920.hc1199049, hpExp := Block17920.hpExp199049, ht := by decide },
  { original := ⟨17943, by norm_num⟩, p := 199081, hp := Block17920.hp199081, r := 75261, t := 8559, hrt := by decide, hc1 := Block17920.hc1199081, hpExp := Block17920.hpExp199081, ht := by decide },
  { original := ⟨17944, by norm_num⟩, p := 199103, hp := Block17920.hp199103, r := 16382, t := 91859, hrt := by decide, hc1 := Block17920.hc1199103, hpExp := Block17920.hpExp199103, ht := by decide },
  { original := ⟨17945, by norm_num⟩, p := 199103, hp := Block17920.hp199103, r := 95463, t := 164473, hrt := by decide, hc1 := Block17920.hc1199103, hpExp := Block17920.hpExp199103, ht := by decide },
  { original := ⟨17946, by norm_num⟩, p := 199103, hp := Block17920.hp199103, r := 180208, t := 141874, hrt := by decide, hc1 := Block17920.hc1199103, hpExp := Block17920.hpExp199103, ht := by decide },
  { original := ⟨17947, by norm_num⟩, p := 199109, hp := Block17920.hp199109, r := 104041, t := 109783, hrt := by decide, hc1 := Block17920.hc1199109, hpExp := Block17920.hpExp199109, ht := by decide },
  { original := ⟨17948, by norm_num⟩, p := 199151, hp := Block17920.hp199151, r := 61805, t := 189607, hrt := by decide, hc1 := Block17920.hc1199151, hpExp := Block17920.hpExp199151, ht := by decide },
  { original := ⟨17949, by norm_num⟩, p := 199151, hp := Block17920.hp199151, r := 157484, t := 13715, hrt := by decide, hc1 := Block17920.hc1199151, hpExp := Block17920.hpExp199151, ht := by decide },
  { original := ⟨17950, by norm_num⟩, p := 199151, hp := Block17920.hp199151, r := 181518, t := 194980, hrt := by decide, hc1 := Block17920.hc1199151, hpExp := Block17920.hpExp199151, ht := by decide },
  { original := ⟨17951, by norm_num⟩, p := 199193, hp := Block17920.hp199193, r := 70935, t := 197491, hrt := by decide, hc1 := Block17920.hc1199193, hpExp := Block17920.hpExp199193, ht := by decide },
  { original := ⟨17952, by norm_num⟩, p := 199211, hp := Block17920.hp199211, r := 58771, t := 136863, hrt := by decide, hc1 := Block17920.hc1199211, hpExp := Block17920.hpExp199211, ht := by decide },
  { original := ⟨17953, by norm_num⟩, p := 199247, hp := Block17920.hp199247, r := 78130, t := 117490, hrt := by decide, hc1 := Block17920.hc1199247, hpExp := Block17920.hpExp199247, ht := by decide },
  { original := ⟨17954, by norm_num⟩, p := 199261, hp := Block17920.hp199261, r := 9774, t := 96465, hrt := by decide, hc1 := Block17920.hc1199261, hpExp := Block17920.hpExp199261, ht := by decide },
  { original := ⟨17955, by norm_num⟩, p := 199289, hp := Block17920.hp199289, r := 14963, t := 42105, hrt := by decide, hc1 := Block17920.hc1199289, hpExp := Block17920.hpExp199289, ht := by decide },
  { original := ⟨17956, by norm_num⟩, p := 199289, hp := Block17920.hp199289, r := 117495, t := 73586, hrt := by decide, hc1 := Block17920.hc1199289, hpExp := Block17920.hpExp199289, ht := by decide },
  { original := ⟨17957, by norm_num⟩, p := 199289, hp := Block17920.hp199289, r := 139633, t := 83598, hrt := by decide, hc1 := Block17920.hc1199289, hpExp := Block17920.hpExp199289, ht := by decide },
  { original := ⟨17958, by norm_num⟩, p := 199313, hp := Block17920.hp199313, r := 17818, t := 158512, hrt := by decide, hc1 := Block17920.hc1199313, hpExp := Block17920.hpExp199313, ht := by decide },
  { original := ⟨17959, by norm_num⟩, p := 199321, hp := Block17920.hp199321, r := 72717, t := 197623, hrt := by decide, hc1 := Block17920.hc1199321, hpExp := Block17920.hpExp199321, ht := by decide },
  { original := ⟨17960, by norm_num⟩, p := 199337, hp := Block17920.hp199337, r := 106166, t := 116298, hrt := by decide, hc1 := Block17920.hc1199337, hpExp := Block17920.hpExp199337, ht := by decide },
  { original := ⟨17961, by norm_num⟩, p := 199343, hp := Block17920.hp199343, r := 185911, t := 43710, hrt := by decide, hc1 := Block17920.hc1199343, hpExp := Block17920.hpExp199343, ht := by decide },
  { original := ⟨17962, by norm_num⟩, p := 199357, hp := Block17920.hp199357, r := 25257, t := 111476, hrt := by decide, hc1 := Block17920.hc1199357, hpExp := Block17920.hpExp199357, ht := by decide },
  { original := ⟨17963, by norm_num⟩, p := 199357, hp := Block17920.hp199357, r := 59086, t := 83033, hrt := by decide, hc1 := Block17920.hc1199357, hpExp := Block17920.hpExp199357, ht := by decide },
  { original := ⟨17964, by norm_num⟩, p := 199357, hp := Block17920.hp199357, r := 171386, t := 4848, hrt := by decide, hc1 := Block17920.hc1199357, hpExp := Block17920.hpExp199357, ht := by decide },
  { original := ⟨17965, by norm_num⟩, p := 199399, hp := Block17920.hp199399, r := 87493, t := 7365, hrt := by decide, hc1 := Block17920.hc1199399, hpExp := Block17920.hpExp199399, ht := by decide },
  { original := ⟨17966, by norm_num⟩, p := 199411, hp := Block17920.hp199411, r := 31730, t := 129469, hrt := by decide, hc1 := Block17920.hc1199411, hpExp := Block17920.hpExp199411, ht := by decide },
  { original := ⟨17967, by norm_num⟩, p := 199417, hp := Block17920.hp199417, r := 179201, t := 154583, hrt := by decide, hc1 := Block17920.hc1199417, hpExp := Block17920.hpExp199417, ht := by decide },
  { original := ⟨17968, by norm_num⟩, p := 199429, hp := Block17920.hp199429, r := 177444, t := 53101, hrt := by decide, hc1 := Block17920.hc1199429, hpExp := Block17920.hpExp199429, ht := by decide },
  { original := ⟨17969, by norm_num⟩, p := 199447, hp := Block17920.hp199447, r := 11242, t := 122770, hrt := by decide, hc1 := Block17920.hc1199447, hpExp := Block17920.hpExp199447, ht := by decide },
  { original := ⟨17970, by norm_num⟩, p := 199447, hp := Block17920.hp199447, r := 15977, t := 148770, hrt := by decide, hc1 := Block17920.hc1199447, hpExp := Block17920.hpExp199447, ht := by decide },
  { original := ⟨17971, by norm_num⟩, p := 199447, hp := Block17920.hp199447, r := 112414, t := 127354, hrt := by decide, hc1 := Block17920.hc1199447, hpExp := Block17920.hpExp199447, ht := by decide },
  { original := ⟨17972, by norm_num⟩, p := 199453, hp := Block17920.hp199453, r := 61469, t := 165246, hrt := by decide, hc1 := Block17920.hc1199453, hpExp := Block17920.hpExp199453, ht := by decide },
  { original := ⟨17973, by norm_num⟩, p := 199457, hp := Block17920.hp199457, r := 4174, t := 167803, hrt := by decide, hc1 := Block17920.hc1199457, hpExp := Block17920.hpExp199457, ht := by decide },
  { original := ⟨17974, by norm_num⟩, p := 199483, hp := Block17920.hp199483, r := 188617, t := 20371, hrt := by decide, hc1 := Block17920.hc1199483, hpExp := Block17920.hpExp199483, ht := by decide },
  { original := ⟨17975, by norm_num⟩, p := 199487, hp := Block17920.hp199487, r := 159772, t := 64855, hrt := by decide, hc1 := Block17920.hc1199487, hpExp := Block17920.hpExp199487, ht := by decide },
  { original := ⟨17976, by norm_num⟩, p := 199489, hp := Block17920.hp199489, r := 2207, t := 175237, hrt := by decide, hc1 := Block17920.hc1199489, hpExp := Block17920.hpExp199489, ht := by decide },
  { original := ⟨17977, by norm_num⟩, p := 199489, hp := Block17920.hp199489, r := 117284, t := 188020, hrt := by decide, hc1 := Block17920.hc1199489, hpExp := Block17920.hpExp199489, ht := by decide },
  { original := ⟨17978, by norm_num⟩, p := 199489, hp := Block17920.hp199489, r := 177678, t := 35721, hrt := by decide, hc1 := Block17920.hc1199489, hpExp := Block17920.hpExp199489, ht := by decide },
  { original := ⟨17979, by norm_num⟩, p := 199499, hp := Block17920.hp199499, r := 9564, t := 76260, hrt := by decide, hc1 := Block17920.hc1199499, hpExp := Block17920.hpExp199499, ht := by decide },
  { original := ⟨17980, by norm_num⟩, p := 199501, hp := Block17920.hp199501, r := 79683, t := 198454, hrt := by decide, hc1 := Block17920.hc1199501, hpExp := Block17920.hpExp199501, ht := by decide },
  { original := ⟨17981, by norm_num⟩, p := 199523, hp := Block17920.hp199523, r := 29974, t := 6319, hrt := by decide, hc1 := Block17920.hc1199523, hpExp := Block17920.hpExp199523, ht := by decide },
  { original := ⟨17982, by norm_num⟩, p := 199559, hp := Block17920.hp199559, r := 158696, t := 156167, hrt := by decide, hc1 := Block17920.hc1199559, hpExp := Block17920.hpExp199559, ht := by decide },
  { original := ⟨17983, by norm_num⟩, p := 199567, hp := Block17920.hp199567, r := 40133, t := 91785, hrt := by decide, hc1 := Block17920.hc1199567, hpExp := Block17920.hpExp199567, ht := by decide },
  { original := ⟨17984, by norm_num⟩, p := 199583, hp := Block17920.hp199583, r := 133823, t := 180972, hrt := by decide, hc1 := Block17920.hc1199583, hpExp := Block17920.hpExp199583, ht := by decide },
  { original := ⟨17985, by norm_num⟩, p := 199583, hp := Block17920.hp199583, r := 134394, t := 106487, hrt := by decide, hc1 := Block17920.hc1199583, hpExp := Block17920.hpExp199583, ht := by decide },
  { original := ⟨17986, by norm_num⟩, p := 199583, hp := Block17920.hp199583, r := 173314, t := 111707, hrt := by decide, hc1 := Block17920.hc1199583, hpExp := Block17920.hpExp199583, ht := by decide },
  { original := ⟨17987, by norm_num⟩, p := 199601, hp := Block17920.hp199601, r := 65759, t := 86261, hrt := by decide, hc1 := Block17920.hc1199601, hpExp := Block17920.hpExp199601, ht := by decide },
  { original := ⟨17988, by norm_num⟩, p := 199601, hp := Block17920.hp199601, r := 103287, t := 93541, hrt := by decide, hc1 := Block17920.hc1199601, hpExp := Block17920.hpExp199601, ht := by decide },
  { original := ⟨17989, by norm_num⟩, p := 199601, hp := Block17920.hp199601, r := 182014, t := 19799, hrt := by decide, hc1 := Block17920.hc1199601, hpExp := Block17920.hpExp199601, ht := by decide },
  { original := ⟨17990, by norm_num⟩, p := 199637, hp := Block17920.hp199637, r := 29480, t := 7543, hrt := by decide, hc1 := Block17920.hc1199637, hpExp := Block17920.hpExp199637, ht := by decide },
  { original := ⟨17991, by norm_num⟩, p := 199637, hp := Block17920.hp199637, r := 70242, t := 84890, hrt := by decide, hc1 := Block17920.hc1199637, hpExp := Block17920.hpExp199637, ht := by decide },
  { original := ⟨17992, by norm_num⟩, p := 199637, hp := Block17920.hp199637, r := 108096, t := 107204, hrt := by decide, hc1 := Block17920.hc1199637, hpExp := Block17920.hpExp199637, ht := by decide },
  { original := ⟨17993, by norm_num⟩, p := 199657, hp := Block17920.hp199657, r := 20054, t := 5377, hrt := by decide, hc1 := Block17920.hc1199657, hpExp := Block17920.hpExp199657, ht := by decide },
  { original := ⟨17994, by norm_num⟩, p := 199669, hp := Block17920.hp199669, r := 82526, t := 175987, hrt := by decide, hc1 := Block17920.hc1199669, hpExp := Block17920.hpExp199669, ht := by decide },
  { original := ⟨17995, by norm_num⟩, p := 199673, hp := Block17920.hp199673, r := 100567, t := 166590, hrt := by decide, hc1 := Block17920.hc1199673, hpExp := Block17920.hpExp199673, ht := by decide },
  { original := ⟨17996, by norm_num⟩, p := 199679, hp := Block17920.hp199679, r := 7558, t := 141656, hrt := by decide, hc1 := Block17920.hc1199679, hpExp := Block17920.hpExp199679, ht := by decide },
  { original := ⟨17997, by norm_num⟩, p := 199679, hp := Block17920.hp199679, r := 118520, t := 35254, hrt := by decide, hc1 := Block17920.hc1199679, hpExp := Block17920.hpExp199679, ht := by decide },
  { original := ⟨17998, by norm_num⟩, p := 199679, hp := Block17920.hp199679, r := 175052, t := 22769, hrt := by decide, hc1 := Block17920.hc1199679, hpExp := Block17920.hpExp199679, ht := by decide },
  { original := ⟨17999, by norm_num⟩, p := 199697, hp := Block17920.hp199697, r := 56128, t := 71585, hrt := by decide, hc1 := Block17920.hc1199697, hpExp := Block17920.hpExp199697, ht := by decide },
  { original := ⟨18000, by norm_num⟩, p := 199721, hp := Block17920.hp199721, r := 193607, t := 105993, hrt := by decide, hc1 := Block17920.hc1199721, hpExp := Block17920.hpExp199721, ht := by decide },
  { original := ⟨18001, by norm_num⟩, p := 199739, hp := Block17920.hp199739, r := 138525, t := 179628, hrt := by decide, hc1 := Block17920.hc1199739, hpExp := Block17920.hpExp199739, ht := by decide },
  { original := ⟨18002, by norm_num⟩, p := 199751, hp := Block17920.hp199751, r := 15096, t := 6347, hrt := by decide, hc1 := Block17920.hc1199751, hpExp := Block17920.hpExp199751, ht := by decide },
  { original := ⟨18003, by norm_num⟩, p := 199751, hp := Block17920.hp199751, r := 51781, t := 156373, hrt := by decide, hc1 := Block17920.hc1199751, hpExp := Block17920.hpExp199751, ht := by decide },
  { original := ⟨18004, by norm_num⟩, p := 199751, hp := Block17920.hp199751, r := 58500, t := 37031, hrt := by decide, hc1 := Block17920.hc1199751, hpExp := Block17920.hpExp199751, ht := by decide },
  { original := ⟨18005, by norm_num⟩, p := 199753, hp := Block17920.hp199753, r := 83, t := 51201, hrt := by decide, hc1 := Block17920.hc1199753, hpExp := Block17920.hpExp199753, ht := by decide },
  { original := ⟨18006, by norm_num⟩, p := 199777, hp := Block17920.hp199777, r := 14557, t := 19068, hrt := by decide, hc1 := Block17920.hc1199777, hpExp := Block17920.hpExp199777, ht := by decide },
  { original := ⟨18007, by norm_num⟩, p := 199777, hp := Block17920.hp199777, r := 49603, t := 105660, hrt := by decide, hc1 := Block17920.hc1199777, hpExp := Block17920.hpExp199777, ht := by decide },
  { original := ⟨18008, by norm_num⟩, p := 199777, hp := Block17920.hp199777, r := 155527, t := 75049, hrt := by decide, hc1 := Block17920.hc1199777, hpExp := Block17920.hpExp199777, ht := by decide },
  { original := ⟨18009, by norm_num⟩, p := 199783, hp := Block17920.hp199783, r := 7163, t := 86942, hrt := by decide, hc1 := Block17920.hc1199783, hpExp := Block17920.hpExp199783, ht := by decide },
  { original := ⟨18010, by norm_num⟩, p := 199783, hp := Block17920.hp199783, r := 39093, t := 182710, hrt := by decide, hc1 := Block17920.hc1199783, hpExp := Block17920.hpExp199783, ht := by decide },
  { original := ⟨18011, by norm_num⟩, p := 199783, hp := Block17920.hp199783, r := 91784, t := 129914, hrt := by decide, hc1 := Block17920.hc1199783, hpExp := Block17920.hpExp199783, ht := by decide },
  { original := ⟨18012, by norm_num⟩, p := 199811, hp := Block17920.hp199811, r := 96331, t := 171725, hrt := by decide, hc1 := Block17920.hc1199811, hpExp := Block17920.hpExp199811, ht := by decide },
  { original := ⟨18013, by norm_num⟩, p := 199813, hp := Block17920.hp199813, r := 24946, t := 199017, hrt := by decide, hc1 := Block17920.hc1199813, hpExp := Block17920.hpExp199813, ht := by decide },
  { original := ⟨18014, by norm_num⟩, p := 199813, hp := Block17920.hp199813, r := 107859, t := 35174, hrt := by decide, hc1 := Block17920.hc1199813, hpExp := Block17920.hpExp199813, ht := by decide },
  { original := ⟨18015, by norm_num⟩, p := 199813, hp := Block17920.hp199813, r := 171748, t := 165435, hrt := by decide, hc1 := Block17920.hc1199813, hpExp := Block17920.hpExp199813, ht := by decide },
  { original := ⟨18016, by norm_num⟩, p := 199819, hp := Block17920.hp199819, r := 44551, t := 71410, hrt := by decide, hc1 := Block17920.hc1199819, hpExp := Block17920.hpExp199819, ht := by decide },
  { original := ⟨18017, by norm_num⟩, p := 199853, hp := Block17920.hp199853, r := 103037, t := 185240, hrt := by decide, hc1 := Block17920.hc1199853, hpExp := Block17920.hpExp199853, ht := by decide },
  { original := ⟨18018, by norm_num⟩, p := 199873, hp := Block17920.hp199873, r := 50586, t := 111764, hrt := by decide, hc1 := Block17920.hc1199873, hpExp := Block17920.hpExp199873, ht := by decide },
  { original := ⟨18019, by norm_num⟩, p := 199873, hp := Block17920.hp199873, r := 135382, t := 185944, hrt := by decide, hc1 := Block17920.hc1199873, hpExp := Block17920.hpExp199873, ht := by decide },
  { original := ⟨18020, by norm_num⟩, p := 199873, hp := Block17920.hp199873, r := 161666, t := 102038, hrt := by decide, hc1 := Block17920.hc1199873, hpExp := Block17920.hpExp199873, ht := by decide },
  { original := ⟨18021, by norm_num⟩, p := 199877, hp := Block17920.hp199877, r := 16136, t := 175326, hrt := by decide, hc1 := Block17920.hc1199877, hpExp := Block17920.hpExp199877, ht := by decide },
  { original := ⟨18022, by norm_num⟩, p := 199877, hp := Block17920.hp199877, r := 29515, t := 176944, hrt := by decide, hc1 := Block17920.hc1199877, hpExp := Block17920.hpExp199877, ht := by decide },
  { original := ⟨18023, by norm_num⟩, p := 199877, hp := Block17920.hp199877, r := 89360, t := 47484, hrt := by decide, hc1 := Block17920.hc1199877, hpExp := Block17920.hpExp199877, ht := by decide },
  { original := ⟨18024, by norm_num⟩, p := 199889, hp := Block17920.hp199889, r := 135945, t := 149980, hrt := by decide, hc1 := Block17920.hc1199889, hpExp := Block17920.hpExp199889, ht := by decide },
  { original := ⟨18025, by norm_num⟩, p := 199921, hp := Block17920.hp199921, r := 160626, t := 183909, hrt := by decide, hc1 := Block17920.hc1199921, hpExp := Block17920.hpExp199921, ht := by decide },
  { original := ⟨18026, by norm_num⟩, p := 199931, hp := Block17920.hp199931, r := 13350, t := 155018, hrt := by decide, hc1 := Block17920.hc1199931, hpExp := Block17920.hpExp199931, ht := by decide },
  { original := ⟨18027, by norm_num⟩, p := 199933, hp := Block17920.hp199933, r := 48434, t := 131781, hrt := by decide, hc1 := Block17920.hc1199933, hpExp := Block17920.hpExp199933, ht := by decide },
  { original := ⟨18028, by norm_num⟩, p := 199967, hp := Block17920.hp199967, r := 107423, t := 185368, hrt := by decide, hc1 := Block17920.hc1199967, hpExp := Block17920.hpExp199967, ht := by decide },
  { original := ⟨18029, by norm_num⟩, p := 200003, hp := Block17920.hp200003, r := 53398, t := 197028, hrt := by decide, hc1 := Block17920.hc1200003, hpExp := Block17920.hpExp200003, ht := by decide },
  { original := ⟨18030, by norm_num⟩, p := 200029, hp := Block17920.hp200029, r := 32897, t := 179599, hrt := by decide, hc1 := Block17920.hc1200029, hpExp := Block17920.hpExp200029, ht := by decide },
  { original := ⟨18031, by norm_num⟩, p := 200041, hp := Block17920.hp200041, r := 156707, t := 2690, hrt := by decide, hc1 := Block17920.hc1200041, hpExp := Block17920.hpExp200041, ht := by decide },
  { original := ⟨18032, by norm_num⟩, p := 200087, hp := Block17920.hp200087, r := 76046, t := 41567, hrt := by decide, hc1 := Block17920.hc1200087, hpExp := Block17920.hpExp200087, ht := by decide },
  { original := ⟨18033, by norm_num⟩, p := 200087, hp := Block17920.hp200087, r := 95227, t := 110192, hrt := by decide, hc1 := Block17920.hc1200087, hpExp := Block17920.hpExp200087, ht := by decide },
  { original := ⟨18034, by norm_num⟩, p := 200087, hp := Block17920.hp200087, r := 178765, t := 48328, hrt := by decide, hc1 := Block17920.hc1200087, hpExp := Block17920.hpExp200087, ht := by decide },
  { original := ⟨18035, by norm_num⟩, p := 200153, hp := Block17920.hp200153, r := 75619, t := 52528, hrt := by decide, hc1 := Block17920.hc1200153, hpExp := Block17920.hpExp200153, ht := by decide },
  { original := ⟨18036, by norm_num⟩, p := 200159, hp := Block17920.hp200159, r := 33128, t := 183962, hrt := by decide, hc1 := Block17920.hc1200159, hpExp := Block17920.hpExp200159, ht := by decide },
  { original := ⟨18037, by norm_num⟩, p := 200159, hp := Block17920.hp200159, r := 63268, t := 180776, hrt := by decide, hc1 := Block17920.hc1200159, hpExp := Block17920.hpExp200159, ht := by decide },
  { original := ⟨18038, by norm_num⟩, p := 200159, hp := Block17920.hp200159, r := 175451, t := 35580, hrt := by decide, hc1 := Block17920.hc1200159, hpExp := Block17920.hpExp200159, ht := by decide },
  { original := ⟨18039, by norm_num⟩, p := 200171, hp := Block17920.hp200171, r := 72000, t := 181119, hrt := by decide, hc1 := Block17920.hc1200171, hpExp := Block17920.hpExp200171, ht := by decide },
  { original := ⟨18040, by norm_num⟩, p := 200171, hp := Block17920.hp200171, r := 110097, t := 126166, hrt := by decide, hc1 := Block17920.hc1200171, hpExp := Block17920.hpExp200171, ht := by decide },
  { original := ⟨18041, by norm_num⟩, p := 200171, hp := Block17920.hp200171, r := 153569, t := 93057, hrt := by decide, hc1 := Block17920.hc1200171, hpExp := Block17920.hpExp200171, ht := by decide },
  { original := ⟨18042, by norm_num⟩, p := 200191, hp := Block17920.hp200191, r := 17269, t := 30547, hrt := by decide, hc1 := Block17920.hc1200191, hpExp := Block17920.hpExp200191, ht := by decide },
  { original := ⟨18043, by norm_num⟩, p := 200201, hp := Block17920.hp200201, r := 157575, t := 11232, hrt := by decide, hc1 := Block17920.hc1200201, hpExp := Block17920.hpExp200201, ht := by decide },
  { original := ⟨18044, by norm_num⟩, p := 200227, hp := Block17920.hp200227, r := 6569, t := 69435, hrt := by decide, hc1 := Block17920.hc1200227, hpExp := Block17920.hpExp200227, ht := by decide },
  { original := ⟨18045, by norm_num⟩, p := 200231, hp := Block17920.hp200231, r := 116612, t := 152820, hrt := by decide, hc1 := Block17920.hc1200231, hpExp := Block17920.hpExp200231, ht := by decide },
  { original := ⟨18046, by norm_num⟩, p := 200257, hp := Block17920.hp200257, r := 17275, t := 112778, hrt := by decide, hc1 := Block17920.hc1200257, hpExp := Block17920.hpExp200257, ht := by decide },
  { original := ⟨18047, by norm_num⟩, p := 200257, hp := Block17920.hp200257, r := 32778, t := 181448, hrt := by decide, hc1 := Block17920.hc1200257, hpExp := Block17920.hpExp200257, ht := by decide },
  { original := ⟨18048, by norm_num⟩, p := 200257, hp := Block17920.hp200257, r := 52875, t := 106288, hrt := by decide, hc1 := Block17920.hc1200257, hpExp := Block17920.hpExp200257, ht := by decide },
  { original := ⟨18049, by norm_num⟩, p := 200293, hp := Block17920.hp200293, r := 79399, t := 102567, hrt := by decide, hc1 := Block17920.hc1200293, hpExp := Block17920.hpExp200293, ht := by decide },
  { original := ⟨18050, by norm_num⟩, p := 200329, hp := Block17920.hp200329, r := 65469, t := 169035, hrt := by decide, hc1 := Block17920.hc1200329, hpExp := Block17920.hpExp200329, ht := by decide },
  { original := ⟨18051, by norm_num⟩, p := 200341, hp := Block17920.hp200341, r := 58273, t := 175649, hrt := by decide, hc1 := Block17920.hc1200341, hpExp := Block17920.hpExp200341, ht := by decide },
  { original := ⟨18052, by norm_num⟩, p := 200371, hp := Block17920.hp200371, r := 158338, t := 165705, hrt := by decide, hc1 := Block17920.hc1200371, hpExp := Block17920.hpExp200371, ht := by decide },
  { original := ⟨18053, by norm_num⟩, p := 200371, hp := Block17920.hp200371, r := 160233, t := 74752, hrt := by decide, hc1 := Block17920.hc1200371, hpExp := Block17920.hpExp200371, ht := by decide },
  { original := ⟨18054, by norm_num⟩, p := 200371, hp := Block17920.hp200371, r := 170627, t := 160285, hrt := by decide, hc1 := Block17920.hc1200371, hpExp := Block17920.hpExp200371, ht := by decide },
  { original := ⟨18055, by norm_num⟩, p := 200381, hp := Block17920.hp200381, r := 83811, t := 100186, hrt := by decide, hc1 := Block17920.hc1200381, hpExp := Block17920.hpExp200381, ht := by decide },
  { original := ⟨18056, by norm_num⟩, p := 200381, hp := Block17920.hp200381, r := 147927, t := 162494, hrt := by decide, hc1 := Block17920.hc1200381, hpExp := Block17920.hpExp200381, ht := by decide },
  { original := ⟨18057, by norm_num⟩, p := 200381, hp := Block17920.hp200381, r := 191204, t := 138082, hrt := by decide, hc1 := Block17920.hc1200381, hpExp := Block17920.hpExp200381, ht := by decide },
  { original := ⟨18058, by norm_num⟩, p := 200383, hp := Block17920.hp200383, r := 44031, t := 198543, hrt := by decide, hc1 := Block17920.hc1200383, hpExp := Block17920.hpExp200383, ht := by decide },
  { original := ⟨18059, by norm_num⟩, p := 200383, hp := Block17920.hp200383, r := 102658, t := 153034, hrt := by decide, hc1 := Block17920.hc1200383, hpExp := Block17920.hpExp200383, ht := by decide },
  { original := ⟨18060, by norm_num⟩, p := 200383, hp := Block17920.hp200383, r := 170213, t := 49189, hrt := by decide, hc1 := Block17920.hc1200383, hpExp := Block17920.hpExp200383, ht := by decide },
  { original := ⟨18061, by norm_num⟩, p := 200401, hp := Block17920.hp200401, r := 89214, t := 154743, hrt := by decide, hc1 := Block17920.hc1200401, hpExp := Block17920.hpExp200401, ht := by decide },
  { original := ⟨18062, by norm_num⟩, p := 200437, hp := Block17920.hp200437, r := 120848, t := 191365, hrt := by decide, hc1 := Block17920.hc1200437, hpExp := Block17920.hpExp200437, ht := by decide },
  { original := ⟨18063, by norm_num⟩, p := 200443, hp := Block17920.hp200443, r := 113362, t := 172546, hrt := by decide, hc1 := Block17920.hc1200443, hpExp := Block17920.hpExp200443, ht := by decide },
  { original := ⟨18064, by norm_num⟩, p := 200461, hp := Block17920.hp200461, r := 94956, t := 66395, hrt := by decide, hc1 := Block17920.hc1200461, hpExp := Block17920.hpExp200461, ht := by decide },
  { original := ⟨18065, by norm_num⟩, p := 200467, hp := Block17920.hp200467, r := 163035, t := 27114, hrt := by decide, hc1 := Block17920.hc1200467, hpExp := Block17920.hpExp200467, ht := by decide },
  { original := ⟨18066, by norm_num⟩, p := 200483, hp := Block17920.hp200483, r := 16569, t := 147453, hrt := by decide, hc1 := Block17920.hc1200483, hpExp := Block17920.hpExp200483, ht := by decide },
  { original := ⟨18067, by norm_num⟩, p := 200579, hp := Block17920.hp200579, r := 147090, t := 106844, hrt := by decide, hc1 := Block17920.hc1200579, hpExp := Block17920.hpExp200579, ht := by decide },
  { original := ⟨18068, by norm_num⟩, p := 200587, hp := Block17920.hp200587, r := 187599, t := 191409, hrt := by decide, hc1 := Block17920.hc1200587, hpExp := Block17920.hpExp200587, ht := by decide },
  { original := ⟨18069, by norm_num⟩, p := 200597, hp := Block17920.hp200597, r := 87023, t := 68113, hrt := by decide, hc1 := Block17920.hc1200597, hpExp := Block17920.hpExp200597, ht := by decide },
  { original := ⟨18070, by norm_num⟩, p := 200609, hp := Block17920.hp200609, r := 41570, t := 34573, hrt := by decide, hc1 := Block17920.hc1200609, hpExp := Block17920.hpExp200609, ht := by decide },
  { original := ⟨18071, by norm_num⟩, p := 200639, hp := Block17920.hp200639, r := 20738, t := 95093, hrt := by decide, hc1 := Block17920.hc1200639, hpExp := Block17920.hpExp200639, ht := by decide },
  { original := ⟨18072, by norm_num⟩, p := 200639, hp := Block17920.hp200639, r := 82027, t := 72450, hrt := by decide, hc1 := Block17920.hc1200639, hpExp := Block17920.hpExp200639, ht := by decide },
  { original := ⟨18073, by norm_num⟩, p := 200639, hp := Block17920.hp200639, r := 90112, t := 33096, hrt := by decide, hc1 := Block17920.hc1200639, hpExp := Block17920.hpExp200639, ht := by decide },
  { original := ⟨18074, by norm_num⟩, p := 200657, hp := Block17920.hp200657, r := 190733, t := 175531, hrt := by decide, hc1 := Block17920.hc1200657, hpExp := Block17920.hpExp200657, ht := by decide },
  { original := ⟨18075, by norm_num⟩, p := 200671, hp := Block17920.hp200671, r := 135730, t := 124292, hrt := by decide, hc1 := Block17920.hc1200671, hpExp := Block17920.hpExp200671, ht := by decide },
  { original := ⟨18076, by norm_num⟩, p := 200689, hp := Block17920.hp200689, r := 36923, t := 130492, hrt := by decide, hc1 := Block17920.hc1200689, hpExp := Block17920.hpExp200689, ht := by decide },
  { original := ⟨18077, by norm_num⟩, p := 200689, hp := Block17920.hp200689, r := 61174, t := 9163, hrt := by decide, hc1 := Block17920.hc1200689, hpExp := Block17920.hpExp200689, ht := by decide },
  { original := ⟨18078, by norm_num⟩, p := 200689, hp := Block17920.hp200689, r := 123988, t := 61034, hrt := by decide, hc1 := Block17920.hc1200689, hpExp := Block17920.hpExp200689, ht := by decide },
  { original := ⟨18079, by norm_num⟩, p := 200699, hp := Block17920.hp200699, r := 66662, t := 59003, hrt := by decide, hc1 := Block17920.hc1200699, hpExp := Block17920.hpExp200699, ht := by decide },
  { original := ⟨18080, by norm_num⟩, p := 200699, hp := Block17920.hp200699, r := 87710, t := 67358, hrt := by decide, hc1 := Block17920.hc1200699, hpExp := Block17920.hpExp200699, ht := by decide },
  { original := ⟨18081, by norm_num⟩, p := 200699, hp := Block17920.hp200699, r := 188168, t := 74338, hrt := by decide, hc1 := Block17920.hc1200699, hpExp := Block17920.hpExp200699, ht := by decide },
  { original := ⟨18082, by norm_num⟩, p := 200723, hp := Block17920.hp200723, r := 36057, t := 85309, hrt := by decide, hc1 := Block17920.hc1200723, hpExp := Block17920.hpExp200723, ht := by decide },
  { original := ⟨18083, by norm_num⟩, p := 200723, hp := Block17920.hp200723, r := 64398, t := 91908, hrt := by decide, hc1 := Block17920.hc1200723, hpExp := Block17920.hpExp200723, ht := by decide },
  { original := ⟨18084, by norm_num⟩, p := 200723, hp := Block17920.hp200723, r := 98648, t := 23506, hrt := by decide, hc1 := Block17920.hc1200723, hpExp := Block17920.hpExp200723, ht := by decide },
  { original := ⟨18085, by norm_num⟩, p := 200771, hp := Block17920.hp200771, r := 135895, t := 13885, hrt := by decide, hc1 := Block17920.hc1200771, hpExp := Block17920.hpExp200771, ht := by decide },
  { original := ⟨18086, by norm_num⟩, p := 200789, hp := Block17920.hp200789, r := 142864, t := 62521, hrt := by decide, hc1 := Block17920.hc1200789, hpExp := Block17920.hpExp200789, ht := by decide },
  { original := ⟨18087, by norm_num⟩, p := 200807, hp := Block17920.hp200807, r := 183096, t := 42008, hrt := by decide, hc1 := Block17920.hc1200807, hpExp := Block17920.hpExp200807, ht := by decide },
  { original := ⟨18088, by norm_num⟩, p := 200843, hp := Block17920.hp200843, r := 97678, t := 75604, hrt := by decide, hc1 := Block17920.hc1200843, hpExp := Block17920.hpExp200843, ht := by decide },
  { original := ⟨18089, by norm_num⟩, p := 200861, hp := Block17920.hp200861, r := 11952, t := 46896, hrt := by decide, hc1 := Block17920.hc1200861, hpExp := Block17920.hpExp200861, ht := by decide },
  { original := ⟨18090, by norm_num⟩, p := 200867, hp := Block17920.hp200867, r := 180397, t := 71262, hrt := by decide, hc1 := Block17920.hc1200867, hpExp := Block17920.hpExp200867, ht := by decide },
  { original := ⟨18091, by norm_num⟩, p := 200869, hp := Block17920.hp200869, r := 61267, t := 9006, hrt := by decide, hc1 := Block17920.hc1200869, hpExp := Block17920.hpExp200869, ht := by decide },
  { original := ⟨18092, by norm_num⟩, p := 200869, hp := Block17920.hp200869, r := 65235, t := 200416, hrt := by decide, hc1 := Block17920.hc1200869, hpExp := Block17920.hpExp200869, ht := by decide },
  { original := ⟨18093, by norm_num⟩, p := 200869, hp := Block17920.hp200869, r := 159798, t := 192316, hrt := by decide, hc1 := Block17920.hc1200869, hpExp := Block17920.hpExp200869, ht := by decide },
  { original := ⟨18094, by norm_num⟩, p := 200881, hp := Block17920.hp200881, r := 58864, t := 150940, hrt := by decide, hc1 := Block17920.hc1200881, hpExp := Block17920.hpExp200881, ht := by decide },
  { original := ⟨18095, by norm_num⟩, p := 200899, hp := Block17920.hp200899, r := 82493, t := 42236, hrt := by decide, hc1 := Block17920.hc1200899, hpExp := Block17920.hpExp200899, ht := by decide },
  { original := ⟨18096, by norm_num⟩, p := 200903, hp := Block17920.hp200903, r := 73381, t := 146528, hrt := by decide, hc1 := Block17920.hc1200903, hpExp := Block17920.hpExp200903, ht := by decide },
  { original := ⟨18097, by norm_num⟩, p := 200927, hp := Block17920.hp200927, r := 29622, t := 13055, hrt := by decide, hc1 := Block17920.hc1200927, hpExp := Block17920.hpExp200927, ht := by decide },
  { original := ⟨18098, by norm_num⟩, p := 200929, hp := Block17920.hp200929, r := 47150, t := 43103, hrt := by decide, hc1 := Block17920.hc1200929, hpExp := Block17920.hpExp200929, ht := by decide },
  { original := ⟨18099, by norm_num⟩, p := 201007, hp := Block17920.hp201007, r := 27900, t := 98804, hrt := by decide, hc1 := Block17920.hc1201007, hpExp := Block17920.hpExp201007, ht := by decide },
  { original := ⟨18100, by norm_num⟩, p := 201007, hp := Block17920.hp201007, r := 49187, t := 124044, hrt := by decide, hc1 := Block17920.hc1201007, hpExp := Block17920.hpExp201007, ht := by decide },
  { original := ⟨18101, by norm_num⟩, p := 201007, hp := Block17920.hp201007, r := 146310, t := 179166, hrt := by decide, hc1 := Block17920.hc1201007, hpExp := Block17920.hpExp201007, ht := by decide },
  { original := ⟨18102, by norm_num⟩, p := 201031, hp := Block17920.hp201031, r := 36071, t := 110108, hrt := by decide, hc1 := Block17920.hc1201031, hpExp := Block17920.hpExp201031, ht := by decide },
  { original := ⟨18103, by norm_num⟩, p := 201031, hp := Block17920.hp201031, r := 49267, t := 154850, hrt := by decide, hc1 := Block17920.hc1201031, hpExp := Block17920.hpExp201031, ht := by decide },
  { original := ⟨18104, by norm_num⟩, p := 201031, hp := Block17920.hp201031, r := 61053, t := 137104, hrt := by decide, hc1 := Block17920.hc1201031, hpExp := Block17920.hpExp201031, ht := by decide },
  { original := ⟨18105, by norm_num⟩, p := 201049, hp := Block17920.hp201049, r := 3700, t := 55464, hrt := by decide, hc1 := Block17920.hc1201049, hpExp := Block17920.hpExp201049, ht := by decide },
  { original := ⟨18106, by norm_num⟩, p := 201049, hp := Block17920.hp201049, r := 175662, t := 51773, hrt := by decide, hc1 := Block17920.hc1201049, hpExp := Block17920.hpExp201049, ht := by decide },
  { original := ⟨18107, by norm_num⟩, p := 201049, hp := Block17920.hp201049, r := 185251, t := 93812, hrt := by decide, hc1 := Block17920.hc1201049, hpExp := Block17920.hpExp201049, ht := by decide },
  { original := ⟨18108, by norm_num⟩, p := 201073, hp := Block17920.hp201073, r := 121508, t := 19355, hrt := by decide, hc1 := Block17920.hc1201073, hpExp := Block17920.hpExp201073, ht := by decide },
  { original := ⟨18109, by norm_num⟩, p := 201101, hp := Block17920.hp201101, r := 70531, t := 130251, hrt := by decide, hc1 := Block17920.hc1201101, hpExp := Block17920.hpExp201101, ht := by decide },
  { original := ⟨18110, by norm_num⟩, p := 201121, hp := Block17920.hp201121, r := 181993, t := 152850, hrt := by decide, hc1 := Block17920.hc1201121, hpExp := Block17920.hpExp201121, ht := by decide },
  { original := ⟨18111, by norm_num⟩, p := 201139, hp := Block17920.hp201139, r := 13336, t := 114059, hrt := by decide, hc1 := Block17920.hc1201139, hpExp := Block17920.hpExp201139, ht := by decide },
  { original := ⟨18112, by norm_num⟩, p := 201163, hp := Block17920.hp201163, r := 123150, t := 45819, hrt := by decide, hc1 := Block17920.hc1201163, hpExp := Block17920.hpExp201163, ht := by decide },
  { original := ⟨18113, by norm_num⟩, p := 201167, hp := Block17920.hp201167, r := 123610, t := 37829, hrt := by decide, hc1 := Block17920.hc1201167, hpExp := Block17920.hpExp201167, ht := by decide },
  { original := ⟨18114, by norm_num⟩, p := 201203, hp := Block17920.hp201203, r := 119736, t := 90909, hrt := by decide, hc1 := Block17920.hc1201203, hpExp := Block17920.hpExp201203, ht := by decide },
  { original := ⟨18115, by norm_num⟩, p := 201209, hp := Block17920.hp201209, r := 100312, t := 67658, hrt := by decide, hc1 := Block17920.hc1201209, hpExp := Block17920.hpExp201209, ht := by decide },
  { original := ⟨18116, by norm_num⟩, p := 201233, hp := Block17920.hp201233, r := 64895, t := 112966, hrt := by decide, hc1 := Block17920.hc1201233, hpExp := Block17920.hpExp201233, ht := by decide },
  { original := ⟨18117, by norm_num⟩, p := 201247, hp := Block17920.hp201247, r := 34675, t := 48109, hrt := by decide, hc1 := Block17920.hc1201247, hpExp := Block17920.hpExp201247, ht := by decide },
  { original := ⟨18118, by norm_num⟩, p := 201247, hp := Block17920.hp201247, r := 52299, t := 180381, hrt := by decide, hc1 := Block17920.hc1201247, hpExp := Block17920.hpExp201247, ht := by decide },
  { original := ⟨18119, by norm_num⟩, p := 201247, hp := Block17920.hp201247, r := 159741, t := 174004, hrt := by decide, hc1 := Block17920.hc1201247, hpExp := Block17920.hpExp201247, ht := by decide },
  { original := ⟨18120, by norm_num⟩, p := 201251, hp := Block17920.hp201251, r := 52575, t := 140400, hrt := by decide, hc1 := Block17920.hc1201251, hpExp := Block17920.hpExp201251, ht := by decide },
  { original := ⟨18121, by norm_num⟩, p := 201251, hp := Block17920.hp201251, r := 72711, t := 48725, hrt := by decide, hc1 := Block17920.hc1201251, hpExp := Block17920.hpExp201251, ht := by decide },
  { original := ⟨18122, by norm_num⟩, p := 201251, hp := Block17920.hp201251, r := 150309, t := 12126, hrt := by decide, hc1 := Block17920.hc1201251, hpExp := Block17920.hpExp201251, ht := by decide },
  { original := ⟨18123, by norm_num⟩, p := 201281, hp := Block17920.hp201281, r := 66972, t := 194125, hrt := by decide, hc1 := Block17920.hc1201281, hpExp := Block17920.hpExp201281, ht := by decide },
  { original := ⟨18124, by norm_num⟩, p := 201281, hp := Block17920.hp201281, r := 91336, t := 179351, hrt := by decide, hc1 := Block17920.hc1201281, hpExp := Block17920.hpExp201281, ht := by decide },
  { original := ⟨18125, by norm_num⟩, p := 201281, hp := Block17920.hp201281, r := 178949, t := 29086, hrt := by decide, hc1 := Block17920.hc1201281, hpExp := Block17920.hpExp201281, ht := by decide },
  { original := ⟨18126, by norm_num⟩, p := 201287, hp := Block17920.hp201287, r := 162854, t := 61825, hrt := by decide, hc1 := Block17920.hc1201287, hpExp := Block17920.hpExp201287, ht := by decide },
  { original := ⟨18127, by norm_num⟩, p := 201359, hp := Block17920.hp201359, r := 128863, t := 42479, hrt := by decide, hc1 := Block17920.hc1201359, hpExp := Block17920.hpExp201359, ht := by decide },
  { original := ⟨18128, by norm_num⟩, p := 201401, hp := Block17920.hp201401, r := 97996, t := 28594, hrt := by decide, hc1 := Block17920.hc1201401, hpExp := Block17920.hpExp201401, ht := by decide },
  { original := ⟨18129, by norm_num⟩, p := 201437, hp := Block17920.hp201437, r := 158270, t := 47315, hrt := by decide, hc1 := Block17920.hc1201437, hpExp := Block17920.hpExp201437, ht := by decide },
  { original := ⟨18130, by norm_num⟩, p := 201451, hp := Block17920.hp201451, r := 23351, t := 84628, hrt := by decide, hc1 := Block17920.hc1201451, hpExp := Block17920.hpExp201451, ht := by decide },
  { original := ⟨18131, by norm_num⟩, p := 201473, hp := Block17920.hp201473, r := 148795, t := 121894, hrt := by decide, hc1 := Block17920.hc1201473, hpExp := Block17920.hpExp201473, ht := by decide },
  { original := ⟨18132, by norm_num⟩, p := 201511, hp := Block17920.hp201511, r := 28479, t := 127826, hrt := by decide, hc1 := Block17920.hc1201511, hpExp := Block17920.hpExp201511, ht := by decide },
  { original := ⟨18133, by norm_num⟩, p := 201517, hp := Block17920.hp201517, r := 28392, t := 104954, hrt := by decide, hc1 := Block17920.hc1201517, hpExp := Block17920.hpExp201517, ht := by decide },
  { original := ⟨18134, by norm_num⟩, p := 201547, hp := Block17920.hp201547, r := 79556, t := 185583, hrt := by decide, hc1 := Block17920.hc1201547, hpExp := Block17920.hpExp201547, ht := by decide },
  { original := ⟨18135, by norm_num⟩, p := 201577, hp := Block17920.hp201577, r := 116735, t := 119819, hrt := by decide, hc1 := Block17920.hc1201577, hpExp := Block17920.hpExp201577, ht := by decide },
  { original := ⟨18136, by norm_num⟩, p := 201581, hp := Block17920.hp201581, r := 169409, t := 25963, hrt := by decide, hc1 := Block17920.hc1201581, hpExp := Block17920.hpExp201581, ht := by decide },
  { original := ⟨18137, by norm_num⟩, p := 201589, hp := Block17920.hp201589, r := 190450, t := 148128, hrt := by decide, hc1 := Block17920.hc1201589, hpExp := Block17920.hpExp201589, ht := by decide },
  { original := ⟨18138, by norm_num⟩, p := 201611, hp := Block17920.hp201611, r := 61650, t := 8559, hrt := by decide, hc1 := Block17920.hc1201611, hpExp := Block17920.hpExp201611, ht := by decide },
  { original := ⟨18139, by norm_num⟩, p := 201623, hp := Block17920.hp201623, r := 73720, t := 10229, hrt := by decide, hc1 := Block17920.hc1201623, hpExp := Block17920.hpExp201623, ht := by decide },
  { original := ⟨18140, by norm_num⟩, p := 201653, hp := Block17920.hp201653, r := 51525, t := 178870, hrt := by decide, hc1 := Block17920.hc1201653, hpExp := Block17920.hpExp201653, ht := by decide },
  { original := ⟨18141, by norm_num⟩, p := 201653, hp := Block17920.hp201653, r := 195922, t := 150103, hrt := by decide, hc1 := Block17920.hc1201653, hpExp := Block17920.hpExp201653, ht := by decide },
  { original := ⟨18142, by norm_num⟩, p := 201653, hp := Block17920.hp201653, r := 201161, t := 74333, hrt := by decide, hc1 := Block17920.hc1201653, hpExp := Block17920.hpExp201653, ht := by decide },
  { original := ⟨18143, by norm_num⟩, p := 201667, hp := Block17920.hp201667, r := 67077, t := 61095, hrt := by decide, hc1 := Block17920.hc1201667, hpExp := Block17920.hpExp201667, ht := by decide },
  { original := ⟨18144, by norm_num⟩, p := 201683, hp := Block17920.hp201683, r := 127046, t := 42869, hrt := by decide, hc1 := Block17920.hc1201683, hpExp := Block17920.hpExp201683, ht := by decide },
  { original := ⟨18145, by norm_num⟩, p := 201731, hp := Block17920.hp201731, r := 42811, t := 114767, hrt := by decide, hc1 := Block17920.hc1201731, hpExp := Block17920.hpExp201731, ht := by decide },
  { original := ⟨18146, by norm_num⟩, p := 201743, hp := Block17920.hp201743, r := 82363, t := 70223, hrt := by decide, hc1 := Block17920.hc1201743, hpExp := Block17920.hpExp201743, ht := by decide },
  { original := ⟨18147, by norm_num⟩, p := 201757, hp := Block17920.hp201757, r := 103826, t := 120981, hrt := by decide, hc1 := Block17920.hc1201757, hpExp := Block17920.hpExp201757, ht := by decide },
  { original := ⟨18148, by norm_num⟩, p := 201769, hp := Block17920.hp201769, r := 4754, t := 150097, hrt := by decide, hc1 := Block17920.hc1201769, hpExp := Block17920.hpExp201769, ht := by decide },
  { original := ⟨18149, by norm_num⟩, p := 201769, hp := Block17920.hp201769, r := 49995, t := 26666, hrt := by decide, hc1 := Block17920.hc1201769, hpExp := Block17920.hpExp201769, ht := by decide },
  { original := ⟨18150, by norm_num⟩, p := 201769, hp := Block17920.hp201769, r := 172491, t := 25006, hrt := by decide, hc1 := Block17920.hc1201769, hpExp := Block17920.hpExp201769, ht := by decide },
  { original := ⟨18151, by norm_num⟩, p := 201781, hp := Block17920.hp201781, r := 67523, t := 8569, hrt := by decide, hc1 := Block17920.hc1201781, hpExp := Block17920.hpExp201781, ht := by decide },
  { original := ⟨18152, by norm_num⟩, p := 201781, hp := Block17920.hp201781, r := 76966, t := 38801, hrt := by decide, hc1 := Block17920.hc1201781, hpExp := Block17920.hpExp201781, ht := by decide },
  { original := ⟨18153, by norm_num⟩, p := 201781, hp := Block17920.hp201781, r := 196387, t := 154411, hrt := by decide, hc1 := Block17920.hc1201781, hpExp := Block17920.hpExp201781, ht := by decide },
  { original := ⟨18154, by norm_num⟩, p := 201797, hp := Block17920.hp201797, r := 197158, t := 127650, hrt := by decide, hc1 := Block17920.hc1201797, hpExp := Block17920.hpExp201797, ht := by decide },
  { original := ⟨18155, by norm_num⟩, p := 201809, hp := Block17920.hp201809, r := 122046, t := 194536, hrt := by decide, hc1 := Block17920.hc1201809, hpExp := Block17920.hpExp201809, ht := by decide },
  { original := ⟨18156, by norm_num⟩, p := 201821, hp := Block17920.hp201821, r := 111306, t := 158041, hrt := by decide, hc1 := Block17920.hc1201821, hpExp := Block17920.hpExp201821, ht := by decide },
  { original := ⟨18157, by norm_num⟩, p := 201823, hp := Block17920.hp201823, r := 14227, t := 103102, hrt := by decide, hc1 := Block17920.hc1201823, hpExp := Block17920.hpExp201823, ht := by decide },
  { original := ⟨18158, by norm_num⟩, p := 201823, hp := Block17920.hp201823, r := 25763, t := 178607, hrt := by decide, hc1 := Block17920.hc1201823, hpExp := Block17920.hpExp201823, ht := by decide },
  { original := ⟨18159, by norm_num⟩, p := 201823, hp := Block17920.hp201823, r := 85025, t := 121937, hrt := by decide, hc1 := Block17920.hc1201823, hpExp := Block17920.hpExp201823, ht := by decide },
  { original := ⟨18160, by norm_num⟩, p := 201829, hp := Block17920.hp201829, r := 134485, t := 57798, hrt := by decide, hc1 := Block17920.hc1201829, hpExp := Block17920.hpExp201829, ht := by decide },
  { original := ⟨18161, by norm_num⟩, p := 201833, hp := Block17920.hp201833, r := 49550, t := 137200, hrt := by decide, hc1 := Block17920.hc1201833, hpExp := Block17920.hpExp201833, ht := by decide },
  { original := ⟨18162, by norm_num⟩, p := 201833, hp := Block17920.hp201833, r := 57504, t := 76878, hrt := by decide, hc1 := Block17920.hc1201833, hpExp := Block17920.hpExp201833, ht := by decide },
  { original := ⟨18163, by norm_num⟩, p := 201833, hp := Block17920.hp201833, r := 72354, t := 189588, hrt := by decide, hc1 := Block17920.hc1201833, hpExp := Block17920.hpExp201833, ht := by decide },
  { original := ⟨18164, by norm_num⟩, p := 201889, hp := Block17920.hp201889, r := 139432, t := 138188, hrt := by decide, hc1 := Block17920.hc1201889, hpExp := Block17920.hpExp201889, ht := by decide },
  { original := ⟨18165, by norm_num⟩, p := 201893, hp := Block17920.hp201893, r := 193119, t := 10693, hrt := by decide, hc1 := Block17920.hc1201893, hpExp := Block17920.hpExp201893, ht := by decide },
  { original := ⟨18166, by norm_num⟩, p := 201907, hp := Block17920.hp201907, r := 163218, t := 181213, hrt := by decide, hc1 := Block17920.hc1201907, hpExp := Block17920.hpExp201907, ht := by decide },
  { original := ⟨18167, by norm_num⟩, p := 201911, hp := Block17920.hp201911, r := 52112, t := 79084, hrt := by decide, hc1 := Block17920.hc1201911, hpExp := Block17920.hpExp201911, ht := by decide },
  { original := ⟨18168, by norm_num⟩, p := 201923, hp := Block17920.hp201923, r := 41752, t := 65317, hrt := by decide, hc1 := Block17920.hc1201923, hpExp := Block17920.hpExp201923, ht := by decide },
  { original := ⟨18169, by norm_num⟩, p := 201937, hp := Block17920.hp201937, r := 12937, t := 41913, hrt := by decide, hc1 := Block17920.hc1201937, hpExp := Block17920.hpExp201937, ht := by decide },
  { original := ⟨18170, by norm_num⟩, p := 201937, hp := Block17920.hp201937, r := 132540, t := 159741, hrt := by decide, hc1 := Block17920.hc1201937, hpExp := Block17920.hpExp201937, ht := by decide },
  { original := ⟨18171, by norm_num⟩, p := 201937, hp := Block17920.hp201937, r := 162495, t := 283, hrt := by decide, hc1 := Block17920.hc1201937, hpExp := Block17920.hpExp201937, ht := by decide },
  { original := ⟨18172, by norm_num⟩, p := 201947, hp := Block17920.hp201947, r := 110977, t := 104655, hrt := by decide, hc1 := Block17920.hc1201947, hpExp := Block17920.hpExp201947, ht := by decide },
  { original := ⟨18173, by norm_num⟩, p := 201961, hp := Block17920.hp201961, r := 14908, t := 28860, hrt := by decide, hc1 := Block17920.hc1201961, hpExp := Block17920.hpExp201961, ht := by decide },
  { original := ⟨18174, by norm_num⟩, p := 201979, hp := Block17920.hp201979, r := 32875, t := 184530, hrt := by decide, hc1 := Block17920.hc1201979, hpExp := Block17920.hpExp201979, ht := by decide },
  { original := ⟨18175, by norm_num⟩, p := 201997, hp := Block17920.hp201997, r := 13263, t := 169853, hrt := by decide, hc1 := Block17920.hc1201997, hpExp := Block17920.hpExp201997, ht := by decide },
  { original := ⟨18176, by norm_num⟩, p := 202001, hp := Block17920.hp202001, r := 104090, t := 152237, hrt := by decide, hc1 := Block17920.hc1202001, hpExp := Block17920.hpExp202001, ht := by decide },
  { original := ⟨18177, by norm_num⟩, p := 202021, hp := Block17920.hp202021, r := 136389, t := 116928, hrt := by decide, hc1 := Block17920.hc1202021, hpExp := Block17920.hpExp202021, ht := by decide },
  { original := ⟨18178, by norm_num⟩, p := 202049, hp := Block17920.hp202049, r := 57401, t := 82603, hrt := by decide, hc1 := Block17920.hc1202049, hpExp := Block17920.hpExp202049, ht := by decide },
  { original := ⟨18179, by norm_num⟩, p := 202061, hp := Block17920.hp202061, r := 110029, t := 51038, hrt := by decide, hc1 := Block17920.hc1202061, hpExp := Block17920.hpExp202061, ht := by decide },
  { original := ⟨18180, by norm_num⟩, p := 202063, hp := Block17920.hp202063, r := 48866, t := 10080, hrt := by decide, hc1 := Block17920.hc1202063, hpExp := Block17920.hpExp202063, ht := by decide },
  { original := ⟨18181, by norm_num⟩, p := 202087, hp := Block17920.hp202087, r := 53390, t := 53245, hrt := by decide, hc1 := Block17920.hc1202087, hpExp := Block17920.hpExp202087, ht := by decide },
  { original := ⟨18182, by norm_num⟩, p := 202087, hp := Block17920.hp202087, r := 135653, t := 101174, hrt := by decide, hc1 := Block17920.hc1202087, hpExp := Block17920.hpExp202087, ht := by decide },
  { original := ⟨18183, by norm_num⟩, p := 202087, hp := Block17920.hp202087, r := 194094, t := 47668, hrt := by decide, hc1 := Block17920.hc1202087, hpExp := Block17920.hpExp202087, ht := by decide },
  { original := ⟨18184, by norm_num⟩, p := 202121, hp := Block17920.hp202121, r := 146725, t := 1654, hrt := by decide, hc1 := Block17920.hc1202121, hpExp := Block17920.hpExp202121, ht := by decide },
  { original := ⟨18185, by norm_num⟩, p := 202127, hp := Block17920.hp202127, r := 173175, t := 143465, hrt := by decide, hc1 := Block17920.hc1202127, hpExp := Block17920.hpExp202127, ht := by decide },
  { original := ⟨18186, by norm_num⟩, p := 202129, hp := Block17920.hp202129, r := 89787, t := 169276, hrt := by decide, hc1 := Block17920.hc1202129, hpExp := Block17920.hpExp202129, ht := by decide },
  { original := ⟨18187, by norm_num⟩, p := 202183, hp := Block17920.hp202183, r := 55389, t := 171844, hrt := by decide, hc1 := Block17920.hc1202183, hpExp := Block17920.hpExp202183, ht := by decide },
  { original := ⟨18188, by norm_num⟩, p := 202187, hp := Block17920.hp202187, r := 115392, t := 104213, hrt := by decide, hc1 := Block17920.hc1202187, hpExp := Block17920.hpExp202187, ht := by decide },
  { original := ⟨18189, by norm_num⟩, p := 202219, hp := Block17920.hp202219, r := 17513, t := 15042, hrt := by decide, hc1 := Block17920.hc1202219, hpExp := Block17920.hpExp202219, ht := by decide },
  { original := ⟨18190, by norm_num⟩, p := 202219, hp := Block17920.hp202219, r := 50029, t := 51113, hrt := by decide, hc1 := Block17920.hc1202219, hpExp := Block17920.hpExp202219, ht := by decide },
  { original := ⟨18191, by norm_num⟩, p := 202219, hp := Block17920.hp202219, r := 192917, t := 136064, hrt := by decide, hc1 := Block17920.hc1202219, hpExp := Block17920.hpExp202219, ht := by decide },
  { original := ⟨18192, by norm_num⟩, p := 202231, hp := Block17920.hp202231, r := 108483, t := 22217, hrt := by decide, hc1 := Block17920.hc1202231, hpExp := Block17920.hpExp202231, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime17920 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert17920 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert17920_original : CertSeq 17920 cert17920 := by intro i; fin_cases i <;> rfl

theorem cert17920_rawRoot (i : Fin 256) : rawEval (cert17920 i).p (cert17920 i).r = 0 := by
  exact cert_rawRoot (cert17920 i)

@[simp] theorem prime17920_absNorm (i : Fin 256) :
    (prime17920 i).asIdeal.absNorm = (cert17920 i).p := by
  simp [prime17920]

@[simp] theorem prime17920_inertiaDeg (i : Fin 256) :
    (prime17920 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime17920]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert17920_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert17920_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime17920_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime17920_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
