import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block60672
theorem hp759637 : Nat.Prime 759637 := by norm_num
theorem hc1759637 : (K28Cubic.c1 : ZMod 759637) ≠ 0 := by decide
theorem hpExp759637 : ¬ 759637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 759637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp759641 : Nat.Prime 759641 := by norm_num
theorem hc1759641 : (K28Cubic.c1 : ZMod 759641) ≠ 0 := by decide
theorem hpExp759641 : ¬ 759641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 759641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp759653 : Nat.Prime 759653 := by norm_num
theorem hc1759653 : (K28Cubic.c1 : ZMod 759653) ≠ 0 := by decide
theorem hpExp759653 : ¬ 759653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 759653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp759659 : Nat.Prime 759659 := by norm_num
theorem hc1759659 : (K28Cubic.c1 : ZMod 759659) ≠ 0 := by decide
theorem hpExp759659 : ¬ 759659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 759659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp759673 : Nat.Prime 759673 := by norm_num
theorem hc1759673 : (K28Cubic.c1 : ZMod 759673) ≠ 0 := by decide
theorem hpExp759673 : ¬ 759673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 759673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp759697 : Nat.Prime 759697 := by norm_num
theorem hc1759697 : (K28Cubic.c1 : ZMod 759697) ≠ 0 := by decide
theorem hpExp759697 : ¬ 759697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 759697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp759701 : Nat.Prime 759701 := by norm_num
theorem hc1759701 : (K28Cubic.c1 : ZMod 759701) ≠ 0 := by decide
theorem hpExp759701 : ¬ 759701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 759701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp759709 : Nat.Prime 759709 := by norm_num
theorem hc1759709 : (K28Cubic.c1 : ZMod 759709) ≠ 0 := by decide
theorem hpExp759709 : ¬ 759709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 759709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp759719 : Nat.Prime 759719 := by norm_num
theorem hc1759719 : (K28Cubic.c1 : ZMod 759719) ≠ 0 := by decide
theorem hpExp759719 : ¬ 759719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 759719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp759739 : Nat.Prime 759739 := by norm_num
theorem hc1759739 : (K28Cubic.c1 : ZMod 759739) ≠ 0 := by decide
theorem hpExp759739 : ¬ 759739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 759739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp759763 : Nat.Prime 759763 := by norm_num
theorem hc1759763 : (K28Cubic.c1 : ZMod 759763) ≠ 0 := by decide
theorem hpExp759763 : ¬ 759763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 759763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp759797 : Nat.Prime 759797 := by norm_num
theorem hc1759797 : (K28Cubic.c1 : ZMod 759797) ≠ 0 := by decide
theorem hpExp759797 : ¬ 759797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 759797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp759799 : Nat.Prime 759799 := by norm_num
theorem hc1759799 : (K28Cubic.c1 : ZMod 759799) ≠ 0 := by decide
theorem hpExp759799 : ¬ 759799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 759799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp759821 : Nat.Prime 759821 := by norm_num
theorem hc1759821 : (K28Cubic.c1 : ZMod 759821) ≠ 0 := by decide
theorem hpExp759821 : ¬ 759821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 759821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp759881 : Nat.Prime 759881 := by norm_num
theorem hc1759881 : (K28Cubic.c1 : ZMod 759881) ≠ 0 := by decide
theorem hpExp759881 : ¬ 759881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 759881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp759893 : Nat.Prime 759893 := by norm_num
theorem hc1759893 : (K28Cubic.c1 : ZMod 759893) ≠ 0 := by decide
theorem hpExp759893 : ¬ 759893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 759893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp759929 : Nat.Prime 759929 := by norm_num
theorem hc1759929 : (K28Cubic.c1 : ZMod 759929) ≠ 0 := by decide
theorem hpExp759929 : ¬ 759929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 759929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp759947 : Nat.Prime 759947 := by norm_num
theorem hc1759947 : (K28Cubic.c1 : ZMod 759947) ≠ 0 := by decide
theorem hpExp759947 : ¬ 759947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 759947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp759953 : Nat.Prime 759953 := by norm_num
theorem hc1759953 : (K28Cubic.c1 : ZMod 759953) ≠ 0 := by decide
theorem hpExp759953 : ¬ 759953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 759953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp759959 : Nat.Prime 759959 := by norm_num
theorem hc1759959 : (K28Cubic.c1 : ZMod 759959) ≠ 0 := by decide
theorem hpExp759959 : ¬ 759959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 759959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp759973 : Nat.Prime 759973 := by norm_num
theorem hc1759973 : (K28Cubic.c1 : ZMod 759973) ≠ 0 := by decide
theorem hpExp759973 : ¬ 759973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 759973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp760007 : Nat.Prime 760007 := by norm_num
theorem hc1760007 : (K28Cubic.c1 : ZMod 760007) ≠ 0 := by decide
theorem hpExp760007 : ¬ 760007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 760007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp760079 : Nat.Prime 760079 := by norm_num
theorem hc1760079 : (K28Cubic.c1 : ZMod 760079) ≠ 0 := by decide
theorem hpExp760079 : ¬ 760079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 760079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp760093 : Nat.Prime 760093 := by norm_num
theorem hc1760093 : (K28Cubic.c1 : ZMod 760093) ≠ 0 := by decide
theorem hpExp760093 : ¬ 760093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 760093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp760103 : Nat.Prime 760103 := by norm_num
theorem hc1760103 : (K28Cubic.c1 : ZMod 760103) ≠ 0 := by decide
theorem hpExp760103 : ¬ 760103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 760103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp760117 : Nat.Prime 760117 := by norm_num
theorem hc1760117 : (K28Cubic.c1 : ZMod 760117) ≠ 0 := by decide
theorem hpExp760117 : ¬ 760117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 760117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp760129 : Nat.Prime 760129 := by norm_num
theorem hc1760129 : (K28Cubic.c1 : ZMod 760129) ≠ 0 := by decide
theorem hpExp760129 : ¬ 760129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 760129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp760147 : Nat.Prime 760147 := by norm_num
theorem hc1760147 : (K28Cubic.c1 : ZMod 760147) ≠ 0 := by decide
theorem hpExp760147 : ¬ 760147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 760147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp760153 : Nat.Prime 760153 := by norm_num
theorem hc1760153 : (K28Cubic.c1 : ZMod 760153) ≠ 0 := by decide
theorem hpExp760153 : ¬ 760153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 760153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp760163 : Nat.Prime 760163 := by norm_num
theorem hc1760163 : (K28Cubic.c1 : ZMod 760163) ≠ 0 := by decide
theorem hpExp760163 : ¬ 760163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 760163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp760169 : Nat.Prime 760169 := by norm_num
theorem hc1760169 : (K28Cubic.c1 : ZMod 760169) ≠ 0 := by decide
theorem hpExp760169 : ¬ 760169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 760169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp760183 : Nat.Prime 760183 := by norm_num
theorem hc1760183 : (K28Cubic.c1 : ZMod 760183) ≠ 0 := by decide
theorem hpExp760183 : ¬ 760183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 760183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp760187 : Nat.Prime 760187 := by norm_num
theorem hc1760187 : (K28Cubic.c1 : ZMod 760187) ≠ 0 := by decide
theorem hpExp760187 : ¬ 760187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 760187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp760229 : Nat.Prime 760229 := by norm_num
theorem hc1760229 : (K28Cubic.c1 : ZMod 760229) ≠ 0 := by decide
theorem hpExp760229 : ¬ 760229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 760229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp760261 : Nat.Prime 760261 := by norm_num
theorem hc1760261 : (K28Cubic.c1 : ZMod 760261) ≠ 0 := by decide
theorem hpExp760261 : ¬ 760261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 760261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp760267 : Nat.Prime 760267 := by norm_num
theorem hc1760267 : (K28Cubic.c1 : ZMod 760267) ≠ 0 := by decide
theorem hpExp760267 : ¬ 760267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 760267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp760273 : Nat.Prime 760273 := by norm_num
theorem hc1760273 : (K28Cubic.c1 : ZMod 760273) ≠ 0 := by decide
theorem hpExp760273 : ¬ 760273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 760273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp760289 : Nat.Prime 760289 := by norm_num
theorem hc1760289 : (K28Cubic.c1 : ZMod 760289) ≠ 0 := by decide
theorem hpExp760289 : ¬ 760289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 760289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp760297 : Nat.Prime 760297 := by norm_num
theorem hc1760297 : (K28Cubic.c1 : ZMod 760297) ≠ 0 := by decide
theorem hpExp760297 : ¬ 760297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 760297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp760301 : Nat.Prime 760301 := by norm_num
theorem hc1760301 : (K28Cubic.c1 : ZMod 760301) ≠ 0 := by decide
theorem hpExp760301 : ¬ 760301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 760301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp760343 : Nat.Prime 760343 := by norm_num
theorem hc1760343 : (K28Cubic.c1 : ZMod 760343) ≠ 0 := by decide
theorem hpExp760343 : ¬ 760343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 760343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp760367 : Nat.Prime 760367 := by norm_num
theorem hc1760367 : (K28Cubic.c1 : ZMod 760367) ≠ 0 := by decide
theorem hpExp760367 : ¬ 760367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 760367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp760411 : Nat.Prime 760411 := by norm_num
theorem hc1760411 : (K28Cubic.c1 : ZMod 760411) ≠ 0 := by decide
theorem hpExp760411 : ¬ 760411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 760411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp760423 : Nat.Prime 760423 := by norm_num
theorem hc1760423 : (K28Cubic.c1 : ZMod 760423) ≠ 0 := by decide
theorem hpExp760423 : ¬ 760423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 760423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp760433 : Nat.Prime 760433 := by norm_num
theorem hc1760433 : (K28Cubic.c1 : ZMod 760433) ≠ 0 := by decide
theorem hpExp760433 : ¬ 760433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 760433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp760457 : Nat.Prime 760457 := by norm_num
theorem hc1760457 : (K28Cubic.c1 : ZMod 760457) ≠ 0 := by decide
theorem hpExp760457 : ¬ 760457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 760457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp760477 : Nat.Prime 760477 := by norm_num
theorem hc1760477 : (K28Cubic.c1 : ZMod 760477) ≠ 0 := by decide
theorem hpExp760477 : ¬ 760477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 760477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp760511 : Nat.Prime 760511 := by norm_num
theorem hc1760511 : (K28Cubic.c1 : ZMod 760511) ≠ 0 := by decide
theorem hpExp760511 : ¬ 760511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 760511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp760531 : Nat.Prime 760531 := by norm_num
theorem hc1760531 : (K28Cubic.c1 : ZMod 760531) ≠ 0 := by decide
theorem hpExp760531 : ¬ 760531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 760531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp760537 : Nat.Prime 760537 := by norm_num
theorem hc1760537 : (K28Cubic.c1 : ZMod 760537) ≠ 0 := by decide
theorem hpExp760537 : ¬ 760537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 760537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp760553 : Nat.Prime 760553 := by norm_num
theorem hc1760553 : (K28Cubic.c1 : ZMod 760553) ≠ 0 := by decide
theorem hpExp760553 : ¬ 760553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 760553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp760561 : Nat.Prime 760561 := by norm_num
theorem hc1760561 : (K28Cubic.c1 : ZMod 760561) ≠ 0 := by decide
theorem hpExp760561 : ¬ 760561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 760561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp760567 : Nat.Prime 760567 := by norm_num
theorem hc1760567 : (K28Cubic.c1 : ZMod 760567) ≠ 0 := by decide
theorem hpExp760567 : ¬ 760567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 760567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp760579 : Nat.Prime 760579 := by norm_num
theorem hc1760579 : (K28Cubic.c1 : ZMod 760579) ≠ 0 := by decide
theorem hpExp760579 : ¬ 760579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 760579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp760619 : Nat.Prime 760619 := by norm_num
theorem hc1760619 : (K28Cubic.c1 : ZMod 760619) ≠ 0 := by decide
theorem hpExp760619 : ¬ 760619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 760619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp760621 : Nat.Prime 760621 := by norm_num
theorem hc1760621 : (K28Cubic.c1 : ZMod 760621) ≠ 0 := by decide
theorem hpExp760621 : ¬ 760621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 760621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp760657 : Nat.Prime 760657 := by norm_num
theorem hc1760657 : (K28Cubic.c1 : ZMod 760657) ≠ 0 := by decide
theorem hpExp760657 : ¬ 760657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 760657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp760693 : Nat.Prime 760693 := by norm_num
theorem hc1760693 : (K28Cubic.c1 : ZMod 760693) ≠ 0 := by decide
theorem hpExp760693 : ¬ 760693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 760693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp760723 : Nat.Prime 760723 := by norm_num
theorem hc1760723 : (K28Cubic.c1 : ZMod 760723) ≠ 0 := by decide
theorem hpExp760723 : ¬ 760723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 760723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp760729 : Nat.Prime 760729 := by norm_num
theorem hc1760729 : (K28Cubic.c1 : ZMod 760729) ≠ 0 := by decide
theorem hpExp760729 : ¬ 760729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 760729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp760759 : Nat.Prime 760759 := by norm_num
theorem hc1760759 : (K28Cubic.c1 : ZMod 760759) ≠ 0 := by decide
theorem hpExp760759 : ¬ 760759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 760759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp760783 : Nat.Prime 760783 := by norm_num
theorem hc1760783 : (K28Cubic.c1 : ZMod 760783) ≠ 0 := by decide
theorem hpExp760783 : ¬ 760783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 760783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp760841 : Nat.Prime 760841 := by norm_num
theorem hc1760841 : (K28Cubic.c1 : ZMod 760841) ≠ 0 := by decide
theorem hpExp760841 : ¬ 760841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 760841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp760843 : Nat.Prime 760843 := by norm_num
theorem hc1760843 : (K28Cubic.c1 : ZMod 760843) ≠ 0 := by decide
theorem hpExp760843 : ¬ 760843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 760843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp760847 : Nat.Prime 760847 := by norm_num
theorem hc1760847 : (K28Cubic.c1 : ZMod 760847) ≠ 0 := by decide
theorem hpExp760847 : ¬ 760847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 760847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp760871 : Nat.Prime 760871 := by norm_num
theorem hc1760871 : (K28Cubic.c1 : ZMod 760871) ≠ 0 := by decide
theorem hpExp760871 : ¬ 760871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 760871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp760901 : Nat.Prime 760901 := by norm_num
theorem hc1760901 : (K28Cubic.c1 : ZMod 760901) ≠ 0 := by decide
theorem hpExp760901 : ¬ 760901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 760901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp760913 : Nat.Prime 760913 := by norm_num
theorem hc1760913 : (K28Cubic.c1 : ZMod 760913) ≠ 0 := by decide
theorem hpExp760913 : ¬ 760913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 760913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp760933 : Nat.Prime 760933 := by norm_num
theorem hc1760933 : (K28Cubic.c1 : ZMod 760933) ≠ 0 := by decide
theorem hpExp760933 : ¬ 760933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 760933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp760939 : Nat.Prime 760939 := by norm_num
theorem hc1760939 : (K28Cubic.c1 : ZMod 760939) ≠ 0 := by decide
theorem hpExp760939 : ¬ 760939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 760939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp760951 : Nat.Prime 760951 := by norm_num
theorem hc1760951 : (K28Cubic.c1 : ZMod 760951) ≠ 0 := by decide
theorem hpExp760951 : ¬ 760951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 760951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp760961 : Nat.Prime 760961 := by norm_num
theorem hc1760961 : (K28Cubic.c1 : ZMod 760961) ≠ 0 := by decide
theorem hpExp760961 : ¬ 760961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 760961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp761009 : Nat.Prime 761009 := by norm_num
theorem hc1761009 : (K28Cubic.c1 : ZMod 761009) ≠ 0 := by decide
theorem hpExp761009 : ¬ 761009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 761009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp761051 : Nat.Prime 761051 := by norm_num
theorem hc1761051 : (K28Cubic.c1 : ZMod 761051) ≠ 0 := by decide
theorem hpExp761051 : ¬ 761051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 761051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp761069 : Nat.Prime 761069 := by norm_num
theorem hc1761069 : (K28Cubic.c1 : ZMod 761069) ≠ 0 := by decide
theorem hpExp761069 : ¬ 761069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 761069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp761113 : Nat.Prime 761113 := by norm_num
theorem hc1761113 : (K28Cubic.c1 : ZMod 761113) ≠ 0 := by decide
theorem hpExp761113 : ¬ 761113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 761113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp761153 : Nat.Prime 761153 := by norm_num
theorem hc1761153 : (K28Cubic.c1 : ZMod 761153) ≠ 0 := by decide
theorem hpExp761153 : ¬ 761153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 761153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp761161 : Nat.Prime 761161 := by norm_num
theorem hc1761161 : (K28Cubic.c1 : ZMod 761161) ≠ 0 := by decide
theorem hpExp761161 : ¬ 761161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 761161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp761177 : Nat.Prime 761177 := by norm_num
theorem hc1761177 : (K28Cubic.c1 : ZMod 761177) ≠ 0 := by decide
theorem hpExp761177 : ¬ 761177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 761177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp761183 : Nat.Prime 761183 := by norm_num
theorem hc1761183 : (K28Cubic.c1 : ZMod 761183) ≠ 0 := by decide
theorem hpExp761183 : ¬ 761183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 761183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp761207 : Nat.Prime 761207 := by norm_num
theorem hc1761207 : (K28Cubic.c1 : ZMod 761207) ≠ 0 := by decide
theorem hpExp761207 : ¬ 761207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 761207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp761213 : Nat.Prime 761213 := by norm_num
theorem hc1761213 : (K28Cubic.c1 : ZMod 761213) ≠ 0 := by decide
theorem hpExp761213 : ¬ 761213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 761213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp761249 : Nat.Prime 761249 := by norm_num
theorem hc1761249 : (K28Cubic.c1 : ZMod 761249) ≠ 0 := by decide
theorem hpExp761249 : ¬ 761249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 761249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp761261 : Nat.Prime 761261 := by norm_num
theorem hc1761261 : (K28Cubic.c1 : ZMod 761261) ≠ 0 := by decide
theorem hpExp761261 : ¬ 761261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 761261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp761263 : Nat.Prime 761263 := by norm_num
theorem hc1761263 : (K28Cubic.c1 : ZMod 761263) ≠ 0 := by decide
theorem hpExp761263 : ¬ 761263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 761263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp761291 : Nat.Prime 761291 := by norm_num
theorem hc1761291 : (K28Cubic.c1 : ZMod 761291) ≠ 0 := by decide
theorem hpExp761291 : ¬ 761291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 761291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp761297 : Nat.Prime 761297 := by norm_num
theorem hc1761297 : (K28Cubic.c1 : ZMod 761297) ≠ 0 := by decide
theorem hpExp761297 : ¬ 761297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 761297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp761347 : Nat.Prime 761347 := by norm_num
theorem hc1761347 : (K28Cubic.c1 : ZMod 761347) ≠ 0 := by decide
theorem hpExp761347 : ¬ 761347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 761347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp761351 : Nat.Prime 761351 := by norm_num
theorem hc1761351 : (K28Cubic.c1 : ZMod 761351) ≠ 0 := by decide
theorem hpExp761351 : ¬ 761351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 761351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp761357 : Nat.Prime 761357 := by norm_num
theorem hc1761357 : (K28Cubic.c1 : ZMod 761357) ≠ 0 := by decide
theorem hpExp761357 : ¬ 761357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 761357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp761381 : Nat.Prime 761381 := by norm_num
theorem hc1761381 : (K28Cubic.c1 : ZMod 761381) ≠ 0 := by decide
theorem hpExp761381 : ¬ 761381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 761381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp761389 : Nat.Prime 761389 := by norm_num
theorem hc1761389 : (K28Cubic.c1 : ZMod 761389) ≠ 0 := by decide
theorem hpExp761389 : ¬ 761389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 761389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp761393 : Nat.Prime 761393 := by norm_num
theorem hc1761393 : (K28Cubic.c1 : ZMod 761393) ≠ 0 := by decide
theorem hpExp761393 : ¬ 761393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 761393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp761399 : Nat.Prime 761399 := by norm_num
theorem hc1761399 : (K28Cubic.c1 : ZMod 761399) ≠ 0 := by decide
theorem hpExp761399 : ¬ 761399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 761399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp761407 : Nat.Prime 761407 := by norm_num
theorem hc1761407 : (K28Cubic.c1 : ZMod 761407) ≠ 0 := by decide
theorem hpExp761407 : ¬ 761407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 761407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp761417 : Nat.Prime 761417 := by norm_num
theorem hc1761417 : (K28Cubic.c1 : ZMod 761417) ≠ 0 := by decide
theorem hpExp761417 : ¬ 761417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 761417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp761441 : Nat.Prime 761441 := by norm_num
theorem hc1761441 : (K28Cubic.c1 : ZMod 761441) ≠ 0 := by decide
theorem hpExp761441 : ¬ 761441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 761441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp761443 : Nat.Prime 761443 := by norm_num
theorem hc1761443 : (K28Cubic.c1 : ZMod 761443) ≠ 0 := by decide
theorem hpExp761443 : ¬ 761443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 761443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp761459 : Nat.Prime 761459 := by norm_num
theorem hc1761459 : (K28Cubic.c1 : ZMod 761459) ≠ 0 := by decide
theorem hpExp761459 : ¬ 761459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 761459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp761471 : Nat.Prime 761471 := by norm_num
theorem hc1761471 : (K28Cubic.c1 : ZMod 761471) ≠ 0 := by decide
theorem hpExp761471 : ¬ 761471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 761471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp761483 : Nat.Prime 761483 := by norm_num
theorem hc1761483 : (K28Cubic.c1 : ZMod 761483) ≠ 0 := by decide
theorem hpExp761483 : ¬ 761483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 761483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp761489 : Nat.Prime 761489 := by norm_num
theorem hc1761489 : (K28Cubic.c1 : ZMod 761489) ≠ 0 := by decide
theorem hpExp761489 : ¬ 761489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 761489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp761521 : Nat.Prime 761521 := by norm_num
theorem hc1761521 : (K28Cubic.c1 : ZMod 761521) ≠ 0 := by decide
theorem hpExp761521 : ¬ 761521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 761521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp761533 : Nat.Prime 761533 := by norm_num
theorem hc1761533 : (K28Cubic.c1 : ZMod 761533) ≠ 0 := by decide
theorem hpExp761533 : ¬ 761533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 761533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp761561 : Nat.Prime 761561 := by norm_num
theorem hc1761561 : (K28Cubic.c1 : ZMod 761561) ≠ 0 := by decide
theorem hpExp761561 : ¬ 761561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 761561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp761567 : Nat.Prime 761567 := by norm_num
theorem hc1761567 : (K28Cubic.c1 : ZMod 761567) ≠ 0 := by decide
theorem hpExp761567 : ¬ 761567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 761567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp761591 : Nat.Prime 761591 := by norm_num
theorem hc1761591 : (K28Cubic.c1 : ZMod 761591) ≠ 0 := by decide
theorem hpExp761591 : ¬ 761591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 761591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp761597 : Nat.Prime 761597 := by norm_num
theorem hc1761597 : (K28Cubic.c1 : ZMod 761597) ≠ 0 := by decide
theorem hpExp761597 : ¬ 761597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 761597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp761603 : Nat.Prime 761603 := by norm_num
theorem hc1761603 : (K28Cubic.c1 : ZMod 761603) ≠ 0 := by decide
theorem hpExp761603 : ¬ 761603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 761603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp761611 : Nat.Prime 761611 := by norm_num
theorem hc1761611 : (K28Cubic.c1 : ZMod 761611) ≠ 0 := by decide
theorem hpExp761611 : ¬ 761611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 761611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp761633 : Nat.Prime 761633 := by norm_num
theorem hc1761633 : (K28Cubic.c1 : ZMod 761633) ≠ 0 := by decide
theorem hpExp761633 : ¬ 761633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 761633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp761669 : Nat.Prime 761669 := by norm_num
theorem hc1761669 : (K28Cubic.c1 : ZMod 761669) ≠ 0 := by decide
theorem hpExp761669 : ¬ 761669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 761669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp761671 : Nat.Prime 761671 := by norm_num
theorem hc1761671 : (K28Cubic.c1 : ZMod 761671) ≠ 0 := by decide
theorem hpExp761671 : ¬ 761671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 761671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp761689 : Nat.Prime 761689 := by norm_num
theorem hc1761689 : (K28Cubic.c1 : ZMod 761689) ≠ 0 := by decide
theorem hpExp761689 : ¬ 761689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 761689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp761731 : Nat.Prime 761731 := by norm_num
theorem hc1761731 : (K28Cubic.c1 : ZMod 761731) ≠ 0 := by decide
theorem hpExp761731 : ¬ 761731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 761731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp761773 : Nat.Prime 761773 := by norm_num
theorem hc1761773 : (K28Cubic.c1 : ZMod 761773) ≠ 0 := by decide
theorem hpExp761773 : ¬ 761773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 761773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp761777 : Nat.Prime 761777 := by norm_num
theorem hc1761777 : (K28Cubic.c1 : ZMod 761777) ≠ 0 := by decide
theorem hpExp761777 : ¬ 761777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 761777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp761779 : Nat.Prime 761779 := by norm_num
theorem hc1761779 : (K28Cubic.c1 : ZMod 761779) ≠ 0 := by decide
theorem hpExp761779 : ¬ 761779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 761779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp761809 : Nat.Prime 761809 := by norm_num
theorem hc1761809 : (K28Cubic.c1 : ZMod 761809) ≠ 0 := by decide
theorem hpExp761809 : ¬ 761809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 761809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp761833 : Nat.Prime 761833 := by norm_num
theorem hc1761833 : (K28Cubic.c1 : ZMod 761833) ≠ 0 := by decide
theorem hpExp761833 : ¬ 761833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 761833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp761861 : Nat.Prime 761861 := by norm_num
theorem hc1761861 : (K28Cubic.c1 : ZMod 761861) ≠ 0 := by decide
theorem hpExp761861 : ¬ 761861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 761861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp761863 : Nat.Prime 761863 := by norm_num
theorem hc1761863 : (K28Cubic.c1 : ZMod 761863) ≠ 0 := by decide
theorem hpExp761863 : ¬ 761863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 761863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp761879 : Nat.Prime 761879 := by norm_num
theorem hc1761879 : (K28Cubic.c1 : ZMod 761879) ≠ 0 := by decide
theorem hpExp761879 : ¬ 761879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 761879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp761897 : Nat.Prime 761897 := by norm_num
theorem hc1761897 : (K28Cubic.c1 : ZMod 761897) ≠ 0 := by decide
theorem hpExp761897 : ¬ 761897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 761897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp761927 : Nat.Prime 761927 := by norm_num
theorem hc1761927 : (K28Cubic.c1 : ZMod 761927) ≠ 0 := by decide
theorem hpExp761927 : ¬ 761927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 761927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp761939 : Nat.Prime 761939 := by norm_num
theorem hc1761939 : (K28Cubic.c1 : ZMod 761939) ≠ 0 := by decide
theorem hpExp761939 : ¬ 761939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 761939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp761963 : Nat.Prime 761963 := by norm_num
theorem hc1761963 : (K28Cubic.c1 : ZMod 761963) ≠ 0 := by decide
theorem hpExp761963 : ¬ 761963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 761963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp761977 : Nat.Prime 761977 := by norm_num
theorem hc1761977 : (K28Cubic.c1 : ZMod 761977) ≠ 0 := by decide
theorem hpExp761977 : ¬ 761977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 761977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp761983 : Nat.Prime 761983 := by norm_num
theorem hc1761983 : (K28Cubic.c1 : ZMod 761983) ≠ 0 := by decide
theorem hpExp761983 : ¬ 761983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 761983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp762001 : Nat.Prime 762001 := by norm_num
theorem hc1762001 : (K28Cubic.c1 : ZMod 762001) ≠ 0 := by decide
theorem hpExp762001 : ¬ 762001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 762001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp762007 : Nat.Prime 762007 := by norm_num
theorem hc1762007 : (K28Cubic.c1 : ZMod 762007) ≠ 0 := by decide
theorem hpExp762007 : ¬ 762007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 762007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp762017 : Nat.Prime 762017 := by norm_num
theorem hc1762017 : (K28Cubic.c1 : ZMod 762017) ≠ 0 := by decide
theorem hpExp762017 : ¬ 762017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 762017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp762031 : Nat.Prime 762031 := by norm_num
theorem hc1762031 : (K28Cubic.c1 : ZMod 762031) ≠ 0 := by decide
theorem hpExp762031 : ¬ 762031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 762031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp762037 : Nat.Prime 762037 := by norm_num
theorem hc1762037 : (K28Cubic.c1 : ZMod 762037) ≠ 0 := by decide
theorem hpExp762037 : ¬ 762037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 762037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp762049 : Nat.Prime 762049 := by norm_num
theorem hc1762049 : (K28Cubic.c1 : ZMod 762049) ≠ 0 := by decide
theorem hpExp762049 : ¬ 762049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 762049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp762053 : Nat.Prime 762053 := by norm_num
theorem hc1762053 : (K28Cubic.c1 : ZMod 762053) ≠ 0 := by decide
theorem hpExp762053 : ¬ 762053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 762053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp762101 : Nat.Prime 762101 := by norm_num
theorem hc1762101 : (K28Cubic.c1 : ZMod 762101) ≠ 0 := by decide
theorem hpExp762101 : ¬ 762101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 762101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp762187 : Nat.Prime 762187 := by norm_num
theorem hc1762187 : (K28Cubic.c1 : ZMod 762187) ≠ 0 := by decide
theorem hpExp762187 : ¬ 762187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 762187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp762241 : Nat.Prime 762241 := by norm_num
theorem hc1762241 : (K28Cubic.c1 : ZMod 762241) ≠ 0 := by decide
theorem hpExp762241 : ¬ 762241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 762241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp762253 : Nat.Prime 762253 := by norm_num
theorem hc1762253 : (K28Cubic.c1 : ZMod 762253) ≠ 0 := by decide
theorem hpExp762253 : ¬ 762253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 762253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp762257 : Nat.Prime 762257 := by norm_num
theorem hc1762257 : (K28Cubic.c1 : ZMod 762257) ≠ 0 := by decide
theorem hpExp762257 : ¬ 762257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 762257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp762277 : Nat.Prime 762277 := by norm_num
theorem hc1762277 : (K28Cubic.c1 : ZMod 762277) ≠ 0 := by decide
theorem hpExp762277 : ¬ 762277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 762277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp762329 : Nat.Prime 762329 := by norm_num
theorem hc1762329 : (K28Cubic.c1 : ZMod 762329) ≠ 0 := by decide
theorem hpExp762329 : ¬ 762329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 762329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp762367 : Nat.Prime 762367 := by norm_num
theorem hc1762367 : (K28Cubic.c1 : ZMod 762367) ≠ 0 := by decide
theorem hpExp762367 : ¬ 762367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 762367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp762373 : Nat.Prime 762373 := by norm_num
theorem hc1762373 : (K28Cubic.c1 : ZMod 762373) ≠ 0 := by decide
theorem hpExp762373 : ¬ 762373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 762373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp762389 : Nat.Prime 762389 := by norm_num
theorem hc1762389 : (K28Cubic.c1 : ZMod 762389) ≠ 0 := by decide
theorem hpExp762389 : ¬ 762389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 762389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp762397 : Nat.Prime 762397 := by norm_num
theorem hc1762397 : (K28Cubic.c1 : ZMod 762397) ≠ 0 := by decide
theorem hpExp762397 : ¬ 762397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 762397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp762401 : Nat.Prime 762401 := by norm_num
theorem hc1762401 : (K28Cubic.c1 : ZMod 762401) ≠ 0 := by decide
theorem hpExp762401 : ¬ 762401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 762401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp762409 : Nat.Prime 762409 := by norm_num
theorem hc1762409 : (K28Cubic.c1 : ZMod 762409) ≠ 0 := by decide
theorem hpExp762409 : ¬ 762409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 762409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp762479 : Nat.Prime 762479 := by norm_num
theorem hc1762479 : (K28Cubic.c1 : ZMod 762479) ≠ 0 := by decide
theorem hpExp762479 : ¬ 762479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 762479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp762491 : Nat.Prime 762491 := by norm_num
theorem hc1762491 : (K28Cubic.c1 : ZMod 762491) ≠ 0 := by decide
theorem hpExp762491 : ¬ 762491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 762491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp762499 : Nat.Prime 762499 := by norm_num
theorem hc1762499 : (K28Cubic.c1 : ZMod 762499) ≠ 0 := by decide
theorem hpExp762499 : ¬ 762499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 762499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp762529 : Nat.Prime 762529 := by norm_num
theorem hc1762529 : (K28Cubic.c1 : ZMod 762529) ≠ 0 := by decide
theorem hpExp762529 : ¬ 762529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 762529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp762563 : Nat.Prime 762563 := by norm_num
theorem hc1762563 : (K28Cubic.c1 : ZMod 762563) ≠ 0 := by decide
theorem hpExp762563 : ¬ 762563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 762563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp762571 : Nat.Prime 762571 := by norm_num
theorem hc1762571 : (K28Cubic.c1 : ZMod 762571) ≠ 0 := by decide
theorem hpExp762571 : ¬ 762571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 762571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp762577 : Nat.Prime 762577 := by norm_num
theorem hc1762577 : (K28Cubic.c1 : ZMod 762577) ≠ 0 := by decide
theorem hpExp762577 : ¬ 762577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 762577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp762647 : Nat.Prime 762647 := by norm_num
theorem hc1762647 : (K28Cubic.c1 : ZMod 762647) ≠ 0 := by decide
theorem hpExp762647 : ¬ 762647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 762647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp762653 : Nat.Prime 762653 := by norm_num
theorem hc1762653 : (K28Cubic.c1 : ZMod 762653) ≠ 0 := by decide
theorem hpExp762653 : ¬ 762653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 762653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp762667 : Nat.Prime 762667 := by norm_num
theorem hc1762667 : (K28Cubic.c1 : ZMod 762667) ≠ 0 := by decide
theorem hpExp762667 : ¬ 762667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 762667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp762721 : Nat.Prime 762721 := by norm_num
theorem hc1762721 : (K28Cubic.c1 : ZMod 762721) ≠ 0 := by decide
theorem hpExp762721 : ¬ 762721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 762721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp762737 : Nat.Prime 762737 := by norm_num
theorem hc1762737 : (K28Cubic.c1 : ZMod 762737) ≠ 0 := by decide
theorem hpExp762737 : ¬ 762737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 762737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp762743 : Nat.Prime 762743 := by norm_num
theorem hc1762743 : (K28Cubic.c1 : ZMod 762743) ≠ 0 := by decide
theorem hpExp762743 : ¬ 762743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 762743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp762761 : Nat.Prime 762761 := by norm_num
theorem hc1762761 : (K28Cubic.c1 : ZMod 762761) ≠ 0 := by decide
theorem hpExp762761 : ¬ 762761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 762761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp762779 : Nat.Prime 762779 := by norm_num
theorem hc1762779 : (K28Cubic.c1 : ZMod 762779) ≠ 0 := by decide
theorem hpExp762779 : ¬ 762779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 762779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp762791 : Nat.Prime 762791 := by norm_num
theorem hc1762791 : (K28Cubic.c1 : ZMod 762791) ≠ 0 := by decide
theorem hpExp762791 : ¬ 762791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 762791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp762821 : Nat.Prime 762821 := by norm_num
theorem hc1762821 : (K28Cubic.c1 : ZMod 762821) ≠ 0 := by decide
theorem hpExp762821 : ¬ 762821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 762821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp762823 : Nat.Prime 762823 := by norm_num
theorem hc1762823 : (K28Cubic.c1 : ZMod 762823) ≠ 0 := by decide
theorem hpExp762823 : ¬ 762823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 762823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp762893 : Nat.Prime 762893 := by norm_num
theorem hc1762893 : (K28Cubic.c1 : ZMod 762893) ≠ 0 := by decide
theorem hpExp762893 : ¬ 762893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 762893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp762899 : Nat.Prime 762899 := by norm_num
theorem hc1762899 : (K28Cubic.c1 : ZMod 762899) ≠ 0 := by decide
theorem hpExp762899 : ¬ 762899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 762899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp762901 : Nat.Prime 762901 := by norm_num
theorem hc1762901 : (K28Cubic.c1 : ZMod 762901) ≠ 0 := by decide
theorem hpExp762901 : ¬ 762901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 762901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp762913 : Nat.Prime 762913 := by norm_num
theorem hc1762913 : (K28Cubic.c1 : ZMod 762913) ≠ 0 := by decide
theorem hpExp762913 : ¬ 762913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 762913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp762919 : Nat.Prime 762919 := by norm_num
theorem hc1762919 : (K28Cubic.c1 : ZMod 762919) ≠ 0 := by decide
theorem hpExp762919 : ¬ 762919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 762919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp762959 : Nat.Prime 762959 := by norm_num
theorem hc1762959 : (K28Cubic.c1 : ZMod 762959) ≠ 0 := by decide
theorem hpExp762959 : ¬ 762959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 762959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp762989 : Nat.Prime 762989 := by norm_num
theorem hc1762989 : (K28Cubic.c1 : ZMod 762989) ≠ 0 := by decide
theorem hpExp762989 : ¬ 762989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 762989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block60672

/-- Raw-root certificates 60672 through 60927; original columns are stored explicitly. -/
def cert60672 : Fin 256 → RootCert := ![
  { original := ⟨60689, by norm_num⟩, p := 759637, hp := Block60672.hp759637, r := 574449, t := 389256, hrt := by decide, hc1 := Block60672.hc1759637, hpExp := Block60672.hpExp759637, ht := by decide },
  { original := ⟨60690, by norm_num⟩, p := 759641, hp := Block60672.hp759641, r := 24018, t := 525751, hrt := by decide, hc1 := Block60672.hc1759641, hpExp := Block60672.hpExp759641, ht := by decide },
  { original := ⟨60691, by norm_num⟩, p := 759641, hp := Block60672.hp759641, r := 109354, t := 196830, hrt := by decide, hc1 := Block60672.hc1759641, hpExp := Block60672.hpExp759641, ht := by decide },
  { original := ⟨60692, by norm_num⟩, p := 759641, hp := Block60672.hp759641, r := 371595, t := 37060, hrt := by decide, hc1 := Block60672.hc1759641, hpExp := Block60672.hpExp759641, ht := by decide },
  { original := ⟨60693, by norm_num⟩, p := 759653, hp := Block60672.hp759653, r := 253532, t := 576284, hrt := by decide, hc1 := Block60672.hc1759653, hpExp := Block60672.hpExp759653, ht := by decide },
  { original := ⟨60694, by norm_num⟩, p := 759653, hp := Block60672.hp759653, r := 364892, t := 734253, hrt := by decide, hc1 := Block60672.hc1759653, hpExp := Block60672.hpExp759653, ht := by decide },
  { original := ⟨60695, by norm_num⟩, p := 759653, hp := Block60672.hp759653, r := 736616, t := 208769, hrt := by decide, hc1 := Block60672.hc1759653, hpExp := Block60672.hpExp759653, ht := by decide },
  { original := ⟨60696, by norm_num⟩, p := 759659, hp := Block60672.hp759659, r := 150330, t := 408589, hrt := by decide, hc1 := Block60672.hc1759659, hpExp := Block60672.hpExp759659, ht := by decide },
  { original := ⟨60697, by norm_num⟩, p := 759659, hp := Block60672.hp759659, r := 208152, t := 137159, hrt := by decide, hc1 := Block60672.hc1759659, hpExp := Block60672.hpExp759659, ht := by decide },
  { original := ⟨60698, by norm_num⟩, p := 759659, hp := Block60672.hp759659, r := 532060, t := 213911, hrt := by decide, hc1 := Block60672.hc1759659, hpExp := Block60672.hpExp759659, ht := by decide },
  { original := ⟨60699, by norm_num⟩, p := 759673, hp := Block60672.hp759673, r := 107815, t := 96638, hrt := by decide, hc1 := Block60672.hc1759673, hpExp := Block60672.hpExp759673, ht := by decide },
  { original := ⟨60700, by norm_num⟩, p := 759697, hp := Block60672.hp759697, r := 141677, t := 556359, hrt := by decide, hc1 := Block60672.hc1759697, hpExp := Block60672.hpExp759697, ht := by decide },
  { original := ⟨60701, by norm_num⟩, p := 759701, hp := Block60672.hp759701, r := 492516, t := 554146, hrt := by decide, hc1 := Block60672.hc1759701, hpExp := Block60672.hpExp759701, ht := by decide },
  { original := ⟨60702, by norm_num⟩, p := 759701, hp := Block60672.hp759701, r := 498315, t := 434191, hrt := by decide, hc1 := Block60672.hc1759701, hpExp := Block60672.hpExp759701, ht := by decide },
  { original := ⟨60703, by norm_num⟩, p := 759701, hp := Block60672.hp759701, r := 537464, t := 531065, hrt := by decide, hc1 := Block60672.hc1759701, hpExp := Block60672.hpExp759701, ht := by decide },
  { original := ⟨60704, by norm_num⟩, p := 759709, hp := Block60672.hp759709, r := 514635, t := 757041, hrt := by decide, hc1 := Block60672.hc1759709, hpExp := Block60672.hpExp759709, ht := by decide },
  { original := ⟨60705, by norm_num⟩, p := 759719, hp := Block60672.hp759719, r := 128632, t := 154306, hrt := by decide, hc1 := Block60672.hc1759719, hpExp := Block60672.hpExp759719, ht := by decide },
  { original := ⟨60706, by norm_num⟩, p := 759739, hp := Block60672.hp759739, r := 348229, t := 707707, hrt := by decide, hc1 := Block60672.hc1759739, hpExp := Block60672.hpExp759739, ht := by decide },
  { original := ⟨60707, by norm_num⟩, p := 759763, hp := Block60672.hp759763, r := 416262, t := 286577, hrt := by decide, hc1 := Block60672.hc1759763, hpExp := Block60672.hpExp759763, ht := by decide },
  { original := ⟨60708, by norm_num⟩, p := 759797, hp := Block60672.hp759797, r := 546970, t := 292285, hrt := by decide, hc1 := Block60672.hc1759797, hpExp := Block60672.hpExp759797, ht := by decide },
  { original := ⟨60709, by norm_num⟩, p := 759799, hp := Block60672.hp759799, r := 590947, t := 576853, hrt := by decide, hc1 := Block60672.hc1759799, hpExp := Block60672.hpExp759799, ht := by decide },
  { original := ⟨60710, by norm_num⟩, p := 759821, hp := Block60672.hp759821, r := 658782, t := 89712, hrt := by decide, hc1 := Block60672.hc1759821, hpExp := Block60672.hpExp759821, ht := by decide },
  { original := ⟨60711, by norm_num⟩, p := 759881, hp := Block60672.hp759881, r := 388497, t := 515654, hrt := by decide, hc1 := Block60672.hc1759881, hpExp := Block60672.hpExp759881, ht := by decide },
  { original := ⟨60712, by norm_num⟩, p := 759881, hp := Block60672.hp759881, r := 458376, t := 165857, hrt := by decide, hc1 := Block60672.hc1759881, hpExp := Block60672.hpExp759881, ht := by decide },
  { original := ⟨60713, by norm_num⟩, p := 759881, hp := Block60672.hp759881, r := 660025, t := 78370, hrt := by decide, hc1 := Block60672.hc1759881, hpExp := Block60672.hpExp759881, ht := by decide },
  { original := ⟨60714, by norm_num⟩, p := 759893, hp := Block60672.hp759893, r := 380391, t := 630651, hrt := by decide, hc1 := Block60672.hc1759893, hpExp := Block60672.hpExp759893, ht := by decide },
  { original := ⟨60715, by norm_num⟩, p := 759929, hp := Block60672.hp759929, r := 362517, t := 320101, hrt := by decide, hc1 := Block60672.hc1759929, hpExp := Block60672.hpExp759929, ht := by decide },
  { original := ⟨60716, by norm_num⟩, p := 759947, hp := Block60672.hp759947, r := 444209, t := 156163, hrt := by decide, hc1 := Block60672.hc1759947, hpExp := Block60672.hpExp759947, ht := by decide },
  { original := ⟨60717, by norm_num⟩, p := 759947, hp := Block60672.hp759947, r := 580369, t := 708575, hrt := by decide, hc1 := Block60672.hc1759947, hpExp := Block60672.hpExp759947, ht := by decide },
  { original := ⟨60718, by norm_num⟩, p := 759947, hp := Block60672.hp759947, r := 665784, t := 655156, hrt := by decide, hc1 := Block60672.hc1759947, hpExp := Block60672.hpExp759947, ht := by decide },
  { original := ⟨60719, by norm_num⟩, p := 759953, hp := Block60672.hp759953, r := 561482, t := 580004, hrt := by decide, hc1 := Block60672.hc1759953, hpExp := Block60672.hpExp759953, ht := by decide },
  { original := ⟨60720, by norm_num⟩, p := 759953, hp := Block60672.hp759953, r := 676907, t := 499481, hrt := by decide, hc1 := Block60672.hc1759953, hpExp := Block60672.hpExp759953, ht := by decide },
  { original := ⟨60721, by norm_num⟩, p := 759953, hp := Block60672.hp759953, r := 706950, t := 440421, hrt := by decide, hc1 := Block60672.hc1759953, hpExp := Block60672.hpExp759953, ht := by decide },
  { original := ⟨60722, by norm_num⟩, p := 759959, hp := Block60672.hp759959, r := 323478, t := 561712, hrt := by decide, hc1 := Block60672.hc1759959, hpExp := Block60672.hpExp759959, ht := by decide },
  { original := ⟨60723, by norm_num⟩, p := 759959, hp := Block60672.hp759959, r := 353621, t := 165287, hrt := by decide, hc1 := Block60672.hc1759959, hpExp := Block60672.hpExp759959, ht := by decide },
  { original := ⟨60724, by norm_num⟩, p := 759959, hp := Block60672.hp759959, r := 579389, t := 32960, hrt := by decide, hc1 := Block60672.hc1759959, hpExp := Block60672.hpExp759959, ht := by decide },
  { original := ⟨60725, by norm_num⟩, p := 759973, hp := Block60672.hp759973, r := 195837, t := 115305, hrt := by decide, hc1 := Block60672.hc1759973, hpExp := Block60672.hpExp759973, ht := by decide },
  { original := ⟨60726, by norm_num⟩, p := 759973, hp := Block60672.hp759973, r := 200007, t := 301147, hrt := by decide, hc1 := Block60672.hc1759973, hpExp := Block60672.hpExp759973, ht := by decide },
  { original := ⟨60727, by norm_num⟩, p := 759973, hp := Block60672.hp759973, r := 217855, t := 343521, hrt := by decide, hc1 := Block60672.hc1759973, hpExp := Block60672.hpExp759973, ht := by decide },
  { original := ⟨60728, by norm_num⟩, p := 760007, hp := Block60672.hp760007, r := 312545, t := 139084, hrt := by decide, hc1 := Block60672.hc1760007, hpExp := Block60672.hpExp760007, ht := by decide },
  { original := ⟨60729, by norm_num⟩, p := 760079, hp := Block60672.hp760079, r := 683823, t := 25217, hrt := by decide, hc1 := Block60672.hc1760079, hpExp := Block60672.hpExp760079, ht := by decide },
  { original := ⟨60730, by norm_num⟩, p := 760093, hp := Block60672.hp760093, r := 721663, t := 187446, hrt := by decide, hc1 := Block60672.hc1760093, hpExp := Block60672.hpExp760093, ht := by decide },
  { original := ⟨60731, by norm_num⟩, p := 760103, hp := Block60672.hp760103, r := 752548, t := 372842, hrt := by decide, hc1 := Block60672.hc1760103, hpExp := Block60672.hpExp760103, ht := by decide },
  { original := ⟨60732, by norm_num⟩, p := 760117, hp := Block60672.hp760117, r := 104404, t := 511937, hrt := by decide, hc1 := Block60672.hc1760117, hpExp := Block60672.hpExp760117, ht := by decide },
  { original := ⟨60733, by norm_num⟩, p := 760129, hp := Block60672.hp760129, r := 157119, t := 729313, hrt := by decide, hc1 := Block60672.hc1760129, hpExp := Block60672.hpExp760129, ht := by decide },
  { original := ⟨60734, by norm_num⟩, p := 760129, hp := Block60672.hp760129, r := 442926, t := 190143, hrt := by decide, hc1 := Block60672.hc1760129, hpExp := Block60672.hpExp760129, ht := by decide },
  { original := ⟨60735, by norm_num⟩, p := 760129, hp := Block60672.hp760129, r := 505127, t := 600802, hrt := by decide, hc1 := Block60672.hc1760129, hpExp := Block60672.hpExp760129, ht := by decide },
  { original := ⟨60736, by norm_num⟩, p := 760147, hp := Block60672.hp760147, r := 144350, t := 121110, hrt := by decide, hc1 := Block60672.hc1760147, hpExp := Block60672.hpExp760147, ht := by decide },
  { original := ⟨60737, by norm_num⟩, p := 760147, hp := Block60672.hp760147, r := 415213, t := 132823, hrt := by decide, hc1 := Block60672.hc1760147, hpExp := Block60672.hpExp760147, ht := by decide },
  { original := ⟨60738, by norm_num⟩, p := 760147, hp := Block60672.hp760147, r := 724991, t := 506214, hrt := by decide, hc1 := Block60672.hc1760147, hpExp := Block60672.hpExp760147, ht := by decide },
  { original := ⟨60739, by norm_num⟩, p := 760153, hp := Block60672.hp760153, r := 455511, t := 210880, hrt := by decide, hc1 := Block60672.hc1760153, hpExp := Block60672.hpExp760153, ht := by decide },
  { original := ⟨60740, by norm_num⟩, p := 760163, hp := Block60672.hp760163, r := 151147, t := 357101, hrt := by decide, hc1 := Block60672.hc1760163, hpExp := Block60672.hpExp760163, ht := by decide },
  { original := ⟨60741, by norm_num⟩, p := 760169, hp := Block60672.hp760169, r := 731484, t := 260694, hrt := by decide, hc1 := Block60672.hc1760169, hpExp := Block60672.hpExp760169, ht := by decide },
  { original := ⟨60742, by norm_num⟩, p := 760183, hp := Block60672.hp760183, r := 428186, t := 48140, hrt := by decide, hc1 := Block60672.hc1760183, hpExp := Block60672.hpExp760183, ht := by decide },
  { original := ⟨60743, by norm_num⟩, p := 760187, hp := Block60672.hp760187, r := 693928, t := 260834, hrt := by decide, hc1 := Block60672.hc1760187, hpExp := Block60672.hpExp760187, ht := by decide },
  { original := ⟨60744, by norm_num⟩, p := 760229, hp := Block60672.hp760229, r := 331952, t := 151730, hrt := by decide, hc1 := Block60672.hc1760229, hpExp := Block60672.hpExp760229, ht := by decide },
  { original := ⟨60745, by norm_num⟩, p := 760261, hp := Block60672.hp760261, r := 707959, t := 171935, hrt := by decide, hc1 := Block60672.hc1760261, hpExp := Block60672.hpExp760261, ht := by decide },
  { original := ⟨60746, by norm_num⟩, p := 760267, hp := Block60672.hp760267, r := 645756, t := 129276, hrt := by decide, hc1 := Block60672.hc1760267, hpExp := Block60672.hpExp760267, ht := by decide },
  { original := ⟨60747, by norm_num⟩, p := 760273, hp := Block60672.hp760273, r := 494141, t := 334931, hrt := by decide, hc1 := Block60672.hc1760273, hpExp := Block60672.hpExp760273, ht := by decide },
  { original := ⟨60748, by norm_num⟩, p := 760289, hp := Block60672.hp760289, r := 640338, t := 588250, hrt := by decide, hc1 := Block60672.hc1760289, hpExp := Block60672.hpExp760289, ht := by decide },
  { original := ⟨60749, by norm_num⟩, p := 760297, hp := Block60672.hp760297, r := 84599, t := 62695, hrt := by decide, hc1 := Block60672.hc1760297, hpExp := Block60672.hpExp760297, ht := by decide },
  { original := ⟨60750, by norm_num⟩, p := 760297, hp := Block60672.hp760297, r := 329945, t := 204171, hrt := by decide, hc1 := Block60672.hc1760297, hpExp := Block60672.hpExp760297, ht := by decide },
  { original := ⟨60751, by norm_num⟩, p := 760297, hp := Block60672.hp760297, r := 487681, t := 493431, hrt := by decide, hc1 := Block60672.hc1760297, hpExp := Block60672.hpExp760297, ht := by decide },
  { original := ⟨60752, by norm_num⟩, p := 760301, hp := Block60672.hp760301, r := 20910, t := 633440, hrt := by decide, hc1 := Block60672.hc1760301, hpExp := Block60672.hpExp760301, ht := by decide },
  { original := ⟨60753, by norm_num⟩, p := 760301, hp := Block60672.hp760301, r := 360466, t := 671641, hrt := by decide, hc1 := Block60672.hc1760301, hpExp := Block60672.hpExp760301, ht := by decide },
  { original := ⟨60754, by norm_num⟩, p := 760301, hp := Block60672.hp760301, r := 390986, t := 215521, hrt := by decide, hc1 := Block60672.hc1760301, hpExp := Block60672.hpExp760301, ht := by decide },
  { original := ⟨60755, by norm_num⟩, p := 760343, hp := Block60672.hp760343, r := 341953, t := 305069, hrt := by decide, hc1 := Block60672.hc1760343, hpExp := Block60672.hpExp760343, ht := by decide },
  { original := ⟨60756, by norm_num⟩, p := 760367, hp := Block60672.hp760367, r := 736932, t := 138600, hrt := by decide, hc1 := Block60672.hc1760367, hpExp := Block60672.hpExp760367, ht := by decide },
  { original := ⟨60757, by norm_num⟩, p := 760411, hp := Block60672.hp760411, r := 164442, t := 511926, hrt := by decide, hc1 := Block60672.hc1760411, hpExp := Block60672.hpExp760411, ht := by decide },
  { original := ⟨60758, by norm_num⟩, p := 760411, hp := Block60672.hp760411, r := 296994, t := 69686, hrt := by decide, hc1 := Block60672.hc1760411, hpExp := Block60672.hpExp760411, ht := by decide },
  { original := ⟨60759, by norm_num⟩, p := 760411, hp := Block60672.hp760411, r := 504009, t := 178799, hrt := by decide, hc1 := Block60672.hc1760411, hpExp := Block60672.hpExp760411, ht := by decide },
  { original := ⟨60760, by norm_num⟩, p := 760423, hp := Block60672.hp760423, r := 96388, t := 742081, hrt := by decide, hc1 := Block60672.hc1760423, hpExp := Block60672.hpExp760423, ht := by decide },
  { original := ⟨60761, by norm_num⟩, p := 760433, hp := Block60672.hp760433, r := 195594, t := 296991, hrt := by decide, hc1 := Block60672.hc1760433, hpExp := Block60672.hpExp760433, ht := by decide },
  { original := ⟨60762, by norm_num⟩, p := 760457, hp := Block60672.hp760457, r := 46264, t := 588234, hrt := by decide, hc1 := Block60672.hc1760457, hpExp := Block60672.hpExp760457, ht := by decide },
  { original := ⟨60763, by norm_num⟩, p := 760477, hp := Block60672.hp760477, r := 265282, t := 5395, hrt := by decide, hc1 := Block60672.hc1760477, hpExp := Block60672.hpExp760477, ht := by decide },
  { original := ⟨60764, by norm_num⟩, p := 760511, hp := Block60672.hp760511, r := 263105, t := 258609, hrt := by decide, hc1 := Block60672.hc1760511, hpExp := Block60672.hpExp760511, ht := by decide },
  { original := ⟨60765, by norm_num⟩, p := 760531, hp := Block60672.hp760531, r := 350575, t := 10432, hrt := by decide, hc1 := Block60672.hc1760531, hpExp := Block60672.hpExp760531, ht := by decide },
  { original := ⟨60766, by norm_num⟩, p := 760537, hp := Block60672.hp760537, r := 756495, t := 562535, hrt := by decide, hc1 := Block60672.hc1760537, hpExp := Block60672.hpExp760537, ht := by decide },
  { original := ⟨60767, by norm_num⟩, p := 760553, hp := Block60672.hp760553, r := 698828, t := 582042, hrt := by decide, hc1 := Block60672.hc1760553, hpExp := Block60672.hpExp760553, ht := by decide },
  { original := ⟨60768, by norm_num⟩, p := 760561, hp := Block60672.hp760561, r := 588174, t := 673445, hrt := by decide, hc1 := Block60672.hc1760561, hpExp := Block60672.hpExp760561, ht := by decide },
  { original := ⟨60769, by norm_num⟩, p := 760567, hp := Block60672.hp760567, r := 347184, t := 118378, hrt := by decide, hc1 := Block60672.hc1760567, hpExp := Block60672.hpExp760567, ht := by decide },
  { original := ⟨60770, by norm_num⟩, p := 760579, hp := Block60672.hp760579, r := 132095, t := 302485, hrt := by decide, hc1 := Block60672.hc1760579, hpExp := Block60672.hpExp760579, ht := by decide },
  { original := ⟨60771, by norm_num⟩, p := 760579, hp := Block60672.hp760579, r := 342865, t := 680552, hrt := by decide, hc1 := Block60672.hc1760579, hpExp := Block60672.hpExp760579, ht := by decide },
  { original := ⟨60772, by norm_num⟩, p := 760579, hp := Block60672.hp760579, r := 585042, t := 538121, hrt := by decide, hc1 := Block60672.hc1760579, hpExp := Block60672.hpExp760579, ht := by decide },
  { original := ⟨60773, by norm_num⟩, p := 760619, hp := Block60672.hp760619, r := 332550, t := 576012, hrt := by decide, hc1 := Block60672.hc1760619, hpExp := Block60672.hpExp760619, ht := by decide },
  { original := ⟨60774, by norm_num⟩, p := 760621, hp := Block60672.hp760621, r := 279941, t := 675038, hrt := by decide, hc1 := Block60672.hc1760621, hpExp := Block60672.hpExp760621, ht := by decide },
  { original := ⟨60775, by norm_num⟩, p := 760657, hp := Block60672.hp760657, r := 446694, t := 496441, hrt := by decide, hc1 := Block60672.hc1760657, hpExp := Block60672.hpExp760657, ht := by decide },
  { original := ⟨60776, by norm_num⟩, p := 760693, hp := Block60672.hp760693, r := 373451, t := 124280, hrt := by decide, hc1 := Block60672.hc1760693, hpExp := Block60672.hpExp760693, ht := by decide },
  { original := ⟨60777, by norm_num⟩, p := 760723, hp := Block60672.hp760723, r := 611683, t := 619216, hrt := by decide, hc1 := Block60672.hc1760723, hpExp := Block60672.hpExp760723, ht := by decide },
  { original := ⟨60778, by norm_num⟩, p := 760729, hp := Block60672.hp760729, r := 12517, t := 614150, hrt := by decide, hc1 := Block60672.hc1760729, hpExp := Block60672.hpExp760729, ht := by decide },
  { original := ⟨60779, by norm_num⟩, p := 760759, hp := Block60672.hp760759, r := 373301, t := 555394, hrt := by decide, hc1 := Block60672.hc1760759, hpExp := Block60672.hpExp760759, ht := by decide },
  { original := ⟨60780, by norm_num⟩, p := 760759, hp := Block60672.hp760759, r := 594289, t := 719265, hrt := by decide, hc1 := Block60672.hc1760759, hpExp := Block60672.hpExp760759, ht := by decide },
  { original := ⟨60781, by norm_num⟩, p := 760759, hp := Block60672.hp760759, r := 618763, t := 246859, hrt := by decide, hc1 := Block60672.hc1760759, hpExp := Block60672.hpExp760759, ht := by decide },
  { original := ⟨60782, by norm_num⟩, p := 760783, hp := Block60672.hp760783, r := 33488, t := 194426, hrt := by decide, hc1 := Block60672.hc1760783, hpExp := Block60672.hpExp760783, ht := by decide },
  { original := ⟨60783, by norm_num⟩, p := 760841, hp := Block60672.hp760841, r := 481567, t := 193933, hrt := by decide, hc1 := Block60672.hc1760841, hpExp := Block60672.hpExp760841, ht := by decide },
  { original := ⟨60784, by norm_num⟩, p := 760843, hp := Block60672.hp760843, r := 555096, t := 449220, hrt := by decide, hc1 := Block60672.hc1760843, hpExp := Block60672.hpExp760843, ht := by decide },
  { original := ⟨60785, by norm_num⟩, p := 760847, hp := Block60672.hp760847, r := 40872, t := 694262, hrt := by decide, hc1 := Block60672.hc1760847, hpExp := Block60672.hpExp760847, ht := by decide },
  { original := ⟨60786, by norm_num⟩, p := 760871, hp := Block60672.hp760871, r := 380051, t := 88091, hrt := by decide, hc1 := Block60672.hc1760871, hpExp := Block60672.hpExp760871, ht := by decide },
  { original := ⟨60787, by norm_num⟩, p := 760901, hp := Block60672.hp760901, r := 345830, t := 44185, hrt := by decide, hc1 := Block60672.hc1760901, hpExp := Block60672.hpExp760901, ht := by decide },
  { original := ⟨60788, by norm_num⟩, p := 760913, hp := Block60672.hp760913, r := 600773, t := 478377, hrt := by decide, hc1 := Block60672.hc1760913, hpExp := Block60672.hpExp760913, ht := by decide },
  { original := ⟨60789, by norm_num⟩, p := 760933, hp := Block60672.hp760933, r := 387764, t := 189109, hrt := by decide, hc1 := Block60672.hc1760933, hpExp := Block60672.hpExp760933, ht := by decide },
  { original := ⟨60790, by norm_num⟩, p := 760939, hp := Block60672.hp760939, r := 564696, t := 279458, hrt := by decide, hc1 := Block60672.hc1760939, hpExp := Block60672.hpExp760939, ht := by decide },
  { original := ⟨60791, by norm_num⟩, p := 760951, hp := Block60672.hp760951, r := 40433, t := 578790, hrt := by decide, hc1 := Block60672.hc1760951, hpExp := Block60672.hpExp760951, ht := by decide },
  { original := ⟨60792, by norm_num⟩, p := 760951, hp := Block60672.hp760951, r := 485167, t := 146885, hrt := by decide, hc1 := Block60672.hc1760951, hpExp := Block60672.hpExp760951, ht := by decide },
  { original := ⟨60793, by norm_num⟩, p := 760951, hp := Block60672.hp760951, r := 738139, t := 35276, hrt := by decide, hc1 := Block60672.hc1760951, hpExp := Block60672.hpExp760951, ht := by decide },
  { original := ⟨60794, by norm_num⟩, p := 760961, hp := Block60672.hp760961, r := 381567, t := 439354, hrt := by decide, hc1 := Block60672.hc1760961, hpExp := Block60672.hpExp760961, ht := by decide },
  { original := ⟨60795, by norm_num⟩, p := 761009, hp := Block60672.hp761009, r := 18926, t := 468993, hrt := by decide, hc1 := Block60672.hc1761009, hpExp := Block60672.hpExp761009, ht := by decide },
  { original := ⟨60796, by norm_num⟩, p := 761051, hp := Block60672.hp761051, r := 674093, t := 68748, hrt := by decide, hc1 := Block60672.hc1761051, hpExp := Block60672.hpExp761051, ht := by decide },
  { original := ⟨60797, by norm_num⟩, p := 761069, hp := Block60672.hp761069, r := 297183, t := 700667, hrt := by decide, hc1 := Block60672.hc1761069, hpExp := Block60672.hpExp761069, ht := by decide },
  { original := ⟨60798, by norm_num⟩, p := 761069, hp := Block60672.hp761069, r := 352367, t := 454718, hrt := by decide, hc1 := Block60672.hc1761069, hpExp := Block60672.hpExp761069, ht := by decide },
  { original := ⟨60799, by norm_num⟩, p := 761069, hp := Block60672.hp761069, r := 732520, t := 366753, hrt := by decide, hc1 := Block60672.hc1761069, hpExp := Block60672.hpExp761069, ht := by decide },
  { original := ⟨60800, by norm_num⟩, p := 761113, hp := Block60672.hp761113, r := 219099, t := 379034, hrt := by decide, hc1 := Block60672.hc1761113, hpExp := Block60672.hpExp761113, ht := by decide },
  { original := ⟨60801, by norm_num⟩, p := 761153, hp := Block60672.hp761153, r := 592787, t := 405882, hrt := by decide, hc1 := Block60672.hc1761153, hpExp := Block60672.hpExp761153, ht := by decide },
  { original := ⟨60802, by norm_num⟩, p := 761161, hp := Block60672.hp761161, r := 588636, t := 418930, hrt := by decide, hc1 := Block60672.hc1761161, hpExp := Block60672.hpExp761161, ht := by decide },
  { original := ⟨60803, by norm_num⟩, p := 761177, hp := Block60672.hp761177, r := 701224, t := 293579, hrt := by decide, hc1 := Block60672.hc1761177, hpExp := Block60672.hpExp761177, ht := by decide },
  { original := ⟨60804, by norm_num⟩, p := 761183, hp := Block60672.hp761183, r := 303811, t := 544263, hrt := by decide, hc1 := Block60672.hc1761183, hpExp := Block60672.hpExp761183, ht := by decide },
  { original := ⟨60805, by norm_num⟩, p := 761207, hp := Block60672.hp761207, r := 546856, t := 241533, hrt := by decide, hc1 := Block60672.hc1761207, hpExp := Block60672.hpExp761207, ht := by decide },
  { original := ⟨60806, by norm_num⟩, p := 761213, hp := Block60672.hp761213, r := 422700, t := 564509, hrt := by decide, hc1 := Block60672.hc1761213, hpExp := Block60672.hpExp761213, ht := by decide },
  { original := ⟨60807, by norm_num⟩, p := 761249, hp := Block60672.hp761249, r := 494980, t := 266026, hrt := by decide, hc1 := Block60672.hc1761249, hpExp := Block60672.hpExp761249, ht := by decide },
  { original := ⟨60808, by norm_num⟩, p := 761249, hp := Block60672.hp761249, r := 531253, t := 106517, hrt := by decide, hc1 := Block60672.hc1761249, hpExp := Block60672.hpExp761249, ht := by decide },
  { original := ⟨60809, by norm_num⟩, p := 761249, hp := Block60672.hp761249, r := 593385, t := 388706, hrt := by decide, hc1 := Block60672.hc1761249, hpExp := Block60672.hpExp761249, ht := by decide },
  { original := ⟨60810, by norm_num⟩, p := 761261, hp := Block60672.hp761261, r := 187113, t := 716690, hrt := by decide, hc1 := Block60672.hc1761261, hpExp := Block60672.hpExp761261, ht := by decide },
  { original := ⟨60811, by norm_num⟩, p := 761261, hp := Block60672.hp761261, r := 382226, t := 572353, hrt := by decide, hc1 := Block60672.hc1761261, hpExp := Block60672.hpExp761261, ht := by decide },
  { original := ⟨60812, by norm_num⟩, p := 761261, hp := Block60672.hp761261, r := 412290, t := 233479, hrt := by decide, hc1 := Block60672.hc1761261, hpExp := Block60672.hpExp761261, ht := by decide },
  { original := ⟨60813, by norm_num⟩, p := 761263, hp := Block60672.hp761263, r := 578698, t := 116979, hrt := by decide, hc1 := Block60672.hc1761263, hpExp := Block60672.hpExp761263, ht := by decide },
  { original := ⟨60814, by norm_num⟩, p := 761291, hp := Block60672.hp761291, r := 290736, t := 218668, hrt := by decide, hc1 := Block60672.hc1761291, hpExp := Block60672.hpExp761291, ht := by decide },
  { original := ⟨60815, by norm_num⟩, p := 761291, hp := Block60672.hp761291, r := 464467, t := 685811, hrt := by decide, hc1 := Block60672.hc1761291, hpExp := Block60672.hpExp761291, ht := by decide },
  { original := ⟨60816, by norm_num⟩, p := 761291, hp := Block60672.hp761291, r := 703877, t := 618103, hrt := by decide, hc1 := Block60672.hc1761291, hpExp := Block60672.hpExp761291, ht := by decide },
  { original := ⟨60817, by norm_num⟩, p := 761297, hp := Block60672.hp761297, r := 373074, t := 741595, hrt := by decide, hc1 := Block60672.hc1761297, hpExp := Block60672.hpExp761297, ht := by decide },
  { original := ⟨60818, by norm_num⟩, p := 761347, hp := Block60672.hp761347, r := 732306, t := 483613, hrt := by decide, hc1 := Block60672.hc1761347, hpExp := Block60672.hpExp761347, ht := by decide },
  { original := ⟨60819, by norm_num⟩, p := 761351, hp := Block60672.hp761351, r := 675064, t := 542492, hrt := by decide, hc1 := Block60672.hc1761351, hpExp := Block60672.hpExp761351, ht := by decide },
  { original := ⟨60820, by norm_num⟩, p := 761357, hp := Block60672.hp761357, r := 95609, t := 655460, hrt := by decide, hc1 := Block60672.hc1761357, hpExp := Block60672.hpExp761357, ht := by decide },
  { original := ⟨60821, by norm_num⟩, p := 761357, hp := Block60672.hp761357, r := 226982, t := 278875, hrt := by decide, hc1 := Block60672.hc1761357, hpExp := Block60672.hpExp761357, ht := by decide },
  { original := ⟨60822, by norm_num⟩, p := 761357, hp := Block60672.hp761357, r := 551028, t := 588379, hrt := by decide, hc1 := Block60672.hc1761357, hpExp := Block60672.hpExp761357, ht := by decide },
  { original := ⟨60823, by norm_num⟩, p := 761381, hp := Block60672.hp761381, r := 395974, t := 715407, hrt := by decide, hc1 := Block60672.hc1761381, hpExp := Block60672.hpExp761381, ht := by decide },
  { original := ⟨60824, by norm_num⟩, p := 761389, hp := Block60672.hp761389, r := 24836, t := 507351, hrt := by decide, hc1 := Block60672.hc1761389, hpExp := Block60672.hpExp761389, ht := by decide },
  { original := ⟨60825, by norm_num⟩, p := 761393, hp := Block60672.hp761393, r := 423449, t := 199566, hrt := by decide, hc1 := Block60672.hc1761393, hpExp := Block60672.hpExp761393, ht := by decide },
  { original := ⟨60826, by norm_num⟩, p := 761399, hp := Block60672.hp761399, r := 195386, t := 591707, hrt := by decide, hc1 := Block60672.hc1761399, hpExp := Block60672.hpExp761399, ht := by decide },
  { original := ⟨60827, by norm_num⟩, p := 761407, hp := Block60672.hp761407, r := 307840, t := 408529, hrt := by decide, hc1 := Block60672.hc1761407, hpExp := Block60672.hpExp761407, ht := by decide },
  { original := ⟨60828, by norm_num⟩, p := 761417, hp := Block60672.hp761417, r := 219807, t := 615972, hrt := by decide, hc1 := Block60672.hc1761417, hpExp := Block60672.hpExp761417, ht := by decide },
  { original := ⟨60829, by norm_num⟩, p := 761417, hp := Block60672.hp761417, r := 393081, t := 583173, hrt := by decide, hc1 := Block60672.hc1761417, hpExp := Block60672.hpExp761417, ht := by decide },
  { original := ⟨60830, by norm_num⟩, p := 761417, hp := Block60672.hp761417, r := 430856, t := 323689, hrt := by decide, hc1 := Block60672.hc1761417, hpExp := Block60672.hpExp761417, ht := by decide },
  { original := ⟨60831, by norm_num⟩, p := 761441, hp := Block60672.hp761441, r := 355769, t := 117010, hrt := by decide, hc1 := Block60672.hc1761441, hpExp := Block60672.hpExp761441, ht := by decide },
  { original := ⟨60832, by norm_num⟩, p := 761443, hp := Block60672.hp761443, r := 749012, t := 727157, hrt := by decide, hc1 := Block60672.hc1761443, hpExp := Block60672.hpExp761443, ht := by decide },
  { original := ⟨60833, by norm_num⟩, p := 761459, hp := Block60672.hp761459, r := 467981, t := 485116, hrt := by decide, hc1 := Block60672.hc1761459, hpExp := Block60672.hpExp761459, ht := by decide },
  { original := ⟨60834, by norm_num⟩, p := 761471, hp := Block60672.hp761471, r := 138732, t := 600724, hrt := by decide, hc1 := Block60672.hc1761471, hpExp := Block60672.hpExp761471, ht := by decide },
  { original := ⟨60835, by norm_num⟩, p := 761471, hp := Block60672.hp761471, r := 514293, t := 2674, hrt := by decide, hc1 := Block60672.hc1761471, hpExp := Block60672.hpExp761471, ht := by decide },
  { original := ⟨60836, by norm_num⟩, p := 761471, hp := Block60672.hp761471, r := 758205, t := 158073, hrt := by decide, hc1 := Block60672.hc1761471, hpExp := Block60672.hpExp761471, ht := by decide },
  { original := ⟨60837, by norm_num⟩, p := 761483, hp := Block60672.hp761483, r := 608339, t := 3685, hrt := by decide, hc1 := Block60672.hc1761483, hpExp := Block60672.hpExp761483, ht := by decide },
  { original := ⟨60838, by norm_num⟩, p := 761489, hp := Block60672.hp761489, r := 126245, t := 242631, hrt := by decide, hc1 := Block60672.hc1761489, hpExp := Block60672.hpExp761489, ht := by decide },
  { original := ⟨60839, by norm_num⟩, p := 761521, hp := Block60672.hp761521, r := 415468, t := 407114, hrt := by decide, hc1 := Block60672.hc1761521, hpExp := Block60672.hpExp761521, ht := by decide },
  { original := ⟨60840, by norm_num⟩, p := 761533, hp := Block60672.hp761533, r := 243694, t := 164640, hrt := by decide, hc1 := Block60672.hc1761533, hpExp := Block60672.hpExp761533, ht := by decide },
  { original := ⟨60841, by norm_num⟩, p := 761533, hp := Block60672.hp761533, r := 510815, t := 587475, hrt := by decide, hc1 := Block60672.hc1761533, hpExp := Block60672.hpExp761533, ht := by decide },
  { original := ⟨60842, by norm_num⟩, p := 761533, hp := Block60672.hp761533, r := 649413, t := 9418, hrt := by decide, hc1 := Block60672.hc1761533, hpExp := Block60672.hpExp761533, ht := by decide },
  { original := ⟨60843, by norm_num⟩, p := 761561, hp := Block60672.hp761561, r := 574183, t := 373943, hrt := by decide, hc1 := Block60672.hc1761561, hpExp := Block60672.hpExp761561, ht := by decide },
  { original := ⟨60844, by norm_num⟩, p := 761567, hp := Block60672.hp761567, r := 15479, t := 745790, hrt := by decide, hc1 := Block60672.hc1761567, hpExp := Block60672.hpExp761567, ht := by decide },
  { original := ⟨60845, by norm_num⟩, p := 761591, hp := Block60672.hp761591, r := 388713, t := 283845, hrt := by decide, hc1 := Block60672.hc1761591, hpExp := Block60672.hpExp761591, ht := by decide },
  { original := ⟨60846, by norm_num⟩, p := 761597, hp := Block60672.hp761597, r := 426651, t := 381648, hrt := by decide, hc1 := Block60672.hc1761597, hpExp := Block60672.hpExp761597, ht := by decide },
  { original := ⟨60847, by norm_num⟩, p := 761603, hp := Block60672.hp761603, r := 401096, t := 504160, hrt := by decide, hc1 := Block60672.hc1761603, hpExp := Block60672.hpExp761603, ht := by decide },
  { original := ⟨60848, by norm_num⟩, p := 761611, hp := Block60672.hp761611, r := 577521, t := 436356, hrt := by decide, hc1 := Block60672.hc1761611, hpExp := Block60672.hpExp761611, ht := by decide },
  { original := ⟨60849, by norm_num⟩, p := 761633, hp := Block60672.hp761633, r := 622786, t := 504995, hrt := by decide, hc1 := Block60672.hc1761633, hpExp := Block60672.hpExp761633, ht := by decide },
  { original := ⟨60850, by norm_num⟩, p := 761669, hp := Block60672.hp761669, r := 427588, t := 26609, hrt := by decide, hc1 := Block60672.hc1761669, hpExp := Block60672.hpExp761669, ht := by decide },
  { original := ⟨60851, by norm_num⟩, p := 761671, hp := Block60672.hp761671, r := 708873, t := 558482, hrt := by decide, hc1 := Block60672.hc1761671, hpExp := Block60672.hpExp761671, ht := by decide },
  { original := ⟨60852, by norm_num⟩, p := 761689, hp := Block60672.hp761689, r := 304645, t := 715939, hrt := by decide, hc1 := Block60672.hc1761689, hpExp := Block60672.hpExp761689, ht := by decide },
  { original := ⟨60853, by norm_num⟩, p := 761731, hp := Block60672.hp761731, r := 96579, t := 67598, hrt := by decide, hc1 := Block60672.hc1761731, hpExp := Block60672.hpExp761731, ht := by decide },
  { original := ⟨60854, by norm_num⟩, p := 761731, hp := Block60672.hp761731, r := 214604, t := 410817, hrt := by decide, hc1 := Block60672.hc1761731, hpExp := Block60672.hpExp761731, ht := by decide },
  { original := ⟨60855, by norm_num⟩, p := 761731, hp := Block60672.hp761731, r := 342601, t := 283316, hrt := by decide, hc1 := Block60672.hc1761731, hpExp := Block60672.hpExp761731, ht := by decide },
  { original := ⟨60856, by norm_num⟩, p := 761773, hp := Block60672.hp761773, r := 681400, t := 25712, hrt := by decide, hc1 := Block60672.hc1761773, hpExp := Block60672.hpExp761773, ht := by decide },
  { original := ⟨60857, by norm_num⟩, p := 761777, hp := Block60672.hp761777, r := 338428, t := 546293, hrt := by decide, hc1 := Block60672.hc1761777, hpExp := Block60672.hpExp761777, ht := by decide },
  { original := ⟨60858, by norm_num⟩, p := 761777, hp := Block60672.hp761777, r := 507154, t := 18998, hrt := by decide, hc1 := Block60672.hc1761777, hpExp := Block60672.hpExp761777, ht := by decide },
  { original := ⟨60859, by norm_num⟩, p := 761777, hp := Block60672.hp761777, r := 699019, t := 196486, hrt := by decide, hc1 := Block60672.hc1761777, hpExp := Block60672.hpExp761777, ht := by decide },
  { original := ⟨60860, by norm_num⟩, p := 761779, hp := Block60672.hp761779, r := 545453, t := 646883, hrt := by decide, hc1 := Block60672.hc1761779, hpExp := Block60672.hpExp761779, ht := by decide },
  { original := ⟨60861, by norm_num⟩, p := 761809, hp := Block60672.hp761809, r := 129253, t := 331609, hrt := by decide, hc1 := Block60672.hc1761809, hpExp := Block60672.hpExp761809, ht := by decide },
  { original := ⟨60862, by norm_num⟩, p := 761833, hp := Block60672.hp761833, r := 409480, t := 406651, hrt := by decide, hc1 := Block60672.hc1761833, hpExp := Block60672.hpExp761833, ht := by decide },
  { original := ⟨60863, by norm_num⟩, p := 761833, hp := Block60672.hp761833, r := 419540, t := 342214, hrt := by decide, hc1 := Block60672.hc1761833, hpExp := Block60672.hpExp761833, ht := by decide },
  { original := ⟨60864, by norm_num⟩, p := 761833, hp := Block60672.hp761833, r := 665181, t := 12968, hrt := by decide, hc1 := Block60672.hc1761833, hpExp := Block60672.hpExp761833, ht := by decide },
  { original := ⟨60865, by norm_num⟩, p := 761861, hp := Block60672.hp761861, r := 603875, t := 163048, hrt := by decide, hc1 := Block60672.hc1761861, hpExp := Block60672.hpExp761861, ht := by decide },
  { original := ⟨60866, by norm_num⟩, p := 761863, hp := Block60672.hp761863, r := 376483, t := 754928, hrt := by decide, hc1 := Block60672.hc1761863, hpExp := Block60672.hpExp761863, ht := by decide },
  { original := ⟨60867, by norm_num⟩, p := 761879, hp := Block60672.hp761879, r := 219659, t := 438164, hrt := by decide, hc1 := Block60672.hc1761879, hpExp := Block60672.hpExp761879, ht := by decide },
  { original := ⟨60868, by norm_num⟩, p := 761879, hp := Block60672.hp761879, r := 388953, t := 49472, hrt := by decide, hc1 := Block60672.hc1761879, hpExp := Block60672.hpExp761879, ht := by decide },
  { original := ⟨60869, by norm_num⟩, p := 761879, hp := Block60672.hp761879, r := 643541, t := 274243, hrt := by decide, hc1 := Block60672.hc1761879, hpExp := Block60672.hpExp761879, ht := by decide },
  { original := ⟨60870, by norm_num⟩, p := 761897, hp := Block60672.hp761897, r := 394399, t := 647751, hrt := by decide, hc1 := Block60672.hc1761897, hpExp := Block60672.hpExp761897, ht := by decide },
  { original := ⟨60871, by norm_num⟩, p := 761927, hp := Block60672.hp761927, r := 208625, t := 296892, hrt := by decide, hc1 := Block60672.hc1761927, hpExp := Block60672.hpExp761927, ht := by decide },
  { original := ⟨60872, by norm_num⟩, p := 761939, hp := Block60672.hp761939, r := 517942, t := 231226, hrt := by decide, hc1 := Block60672.hc1761939, hpExp := Block60672.hpExp761939, ht := by decide },
  { original := ⟨60873, by norm_num⟩, p := 761963, hp := Block60672.hp761963, r := 565124, t := 211602, hrt := by decide, hc1 := Block60672.hc1761963, hpExp := Block60672.hpExp761963, ht := by decide },
  { original := ⟨60874, by norm_num⟩, p := 761977, hp := Block60672.hp761977, r := 5153, t := 481175, hrt := by decide, hc1 := Block60672.hc1761977, hpExp := Block60672.hpExp761977, ht := by decide },
  { original := ⟨60875, by norm_num⟩, p := 761983, hp := Block60672.hp761983, r := 301898, t := 538036, hrt := by decide, hc1 := Block60672.hc1761983, hpExp := Block60672.hpExp761983, ht := by decide },
  { original := ⟨60876, by norm_num⟩, p := 761983, hp := Block60672.hp761983, r := 455967, t := 187144, hrt := by decide, hc1 := Block60672.hc1761983, hpExp := Block60672.hpExp761983, ht := by decide },
  { original := ⟨60877, by norm_num⟩, p := 761983, hp := Block60672.hp761983, r := 660613, t := 36803, hrt := by decide, hc1 := Block60672.hc1761983, hpExp := Block60672.hpExp761983, ht := by decide },
  { original := ⟨60878, by norm_num⟩, p := 762001, hp := Block60672.hp762001, r := 275395, t := 140889, hrt := by decide, hc1 := Block60672.hc1762001, hpExp := Block60672.hpExp762001, ht := by decide },
  { original := ⟨60879, by norm_num⟩, p := 762007, hp := Block60672.hp762007, r := 492767, t := 511131, hrt := by decide, hc1 := Block60672.hc1762007, hpExp := Block60672.hpExp762007, ht := by decide },
  { original := ⟨60880, by norm_num⟩, p := 762017, hp := Block60672.hp762017, r := 505627, t := 195847, hrt := by decide, hc1 := Block60672.hc1762017, hpExp := Block60672.hpExp762017, ht := by decide },
  { original := ⟨60881, by norm_num⟩, p := 762031, hp := Block60672.hp762031, r := 616196, t := 682050, hrt := by decide, hc1 := Block60672.hc1762031, hpExp := Block60672.hpExp762031, ht := by decide },
  { original := ⟨60882, by norm_num⟩, p := 762037, hp := Block60672.hp762037, r := 233662, t := 606769, hrt := by decide, hc1 := Block60672.hc1762037, hpExp := Block60672.hpExp762037, ht := by decide },
  { original := ⟨60883, by norm_num⟩, p := 762049, hp := Block60672.hp762049, r := 398737, t := 5569, hrt := by decide, hc1 := Block60672.hc1762049, hpExp := Block60672.hpExp762049, ht := by decide },
  { original := ⟨60884, by norm_num⟩, p := 762053, hp := Block60672.hp762053, r := 553205, t := 554385, hrt := by decide, hc1 := Block60672.hc1762053, hpExp := Block60672.hpExp762053, ht := by decide },
  { original := ⟨60885, by norm_num⟩, p := 762101, hp := Block60672.hp762101, r := 158604, t := 144819, hrt := by decide, hc1 := Block60672.hc1762101, hpExp := Block60672.hpExp762101, ht := by decide },
  { original := ⟨60886, by norm_num⟩, p := 762101, hp := Block60672.hp762101, r := 219751, t := 108889, hrt := by decide, hc1 := Block60672.hc1762101, hpExp := Block60672.hpExp762101, ht := by decide },
  { original := ⟨60887, by norm_num⟩, p := 762101, hp := Block60672.hp762101, r := 321857, t := 508393, hrt := by decide, hc1 := Block60672.hc1762101, hpExp := Block60672.hpExp762101, ht := by decide },
  { original := ⟨60888, by norm_num⟩, p := 762187, hp := Block60672.hp762187, r := 12215, t := 687266, hrt := by decide, hc1 := Block60672.hc1762187, hpExp := Block60672.hpExp762187, ht := by decide },
  { original := ⟨60889, by norm_num⟩, p := 762187, hp := Block60672.hp762187, r := 133261, t := 681093, hrt := by decide, hc1 := Block60672.hc1762187, hpExp := Block60672.hpExp762187, ht := by decide },
  { original := ⟨60890, by norm_num⟩, p := 762187, hp := Block60672.hp762187, r := 370049, t := 156015, hrt := by decide, hc1 := Block60672.hc1762187, hpExp := Block60672.hpExp762187, ht := by decide },
  { original := ⟨60891, by norm_num⟩, p := 762241, hp := Block60672.hp762241, r := 418367, t := 68970, hrt := by decide, hc1 := Block60672.hc1762241, hpExp := Block60672.hpExp762241, ht := by decide },
  { original := ⟨60892, by norm_num⟩, p := 762253, hp := Block60672.hp762253, r := 230434, t := 3921, hrt := by decide, hc1 := Block60672.hc1762253, hpExp := Block60672.hpExp762253, ht := by decide },
  { original := ⟨60893, by norm_num⟩, p := 762257, hp := Block60672.hp762257, r := 124666, t := 589848, hrt := by decide, hc1 := Block60672.hc1762257, hpExp := Block60672.hpExp762257, ht := by decide },
  { original := ⟨60894, by norm_num⟩, p := 762277, hp := Block60672.hp762277, r := 329842, t := 500775, hrt := by decide, hc1 := Block60672.hc1762277, hpExp := Block60672.hpExp762277, ht := by decide },
  { original := ⟨60895, by norm_num⟩, p := 762329, hp := Block60672.hp762329, r := 373737, t := 199004, hrt := by decide, hc1 := Block60672.hc1762329, hpExp := Block60672.hpExp762329, ht := by decide },
  { original := ⟨60896, by norm_num⟩, p := 762329, hp := Block60672.hp762329, r := 441571, t := 186208, hrt := by decide, hc1 := Block60672.hc1762329, hpExp := Block60672.hpExp762329, ht := by decide },
  { original := ⟨60897, by norm_num⟩, p := 762329, hp := Block60672.hp762329, r := 580884, t := 377117, hrt := by decide, hc1 := Block60672.hc1762329, hpExp := Block60672.hpExp762329, ht := by decide },
  { original := ⟨60898, by norm_num⟩, p := 762367, hp := Block60672.hp762367, r := 311283, t := 399459, hrt := by decide, hc1 := Block60672.hc1762367, hpExp := Block60672.hpExp762367, ht := by decide },
  { original := ⟨60899, by norm_num⟩, p := 762373, hp := Block60672.hp762373, r := 440132, t := 731500, hrt := by decide, hc1 := Block60672.hc1762373, hpExp := Block60672.hpExp762373, ht := by decide },
  { original := ⟨60900, by norm_num⟩, p := 762389, hp := Block60672.hp762389, r := 129592, t := 556598, hrt := by decide, hc1 := Block60672.hc1762389, hpExp := Block60672.hpExp762389, ht := by decide },
  { original := ⟨60901, by norm_num⟩, p := 762397, hp := Block60672.hp762397, r := 524231, t := 597216, hrt := by decide, hc1 := Block60672.hc1762397, hpExp := Block60672.hpExp762397, ht := by decide },
  { original := ⟨60902, by norm_num⟩, p := 762401, hp := Block60672.hp762401, r := 20642, t := 747028, hrt := by decide, hc1 := Block60672.hc1762401, hpExp := Block60672.hpExp762401, ht := by decide },
  { original := ⟨60903, by norm_num⟩, p := 762401, hp := Block60672.hp762401, r := 154824, t := 111415, hrt := by decide, hc1 := Block60672.hc1762401, hpExp := Block60672.hpExp762401, ht := by decide },
  { original := ⟨60904, by norm_num⟩, p := 762401, hp := Block60672.hp762401, r := 306872, t := 666359, hrt := by decide, hc1 := Block60672.hc1762401, hpExp := Block60672.hpExp762401, ht := by decide },
  { original := ⟨60905, by norm_num⟩, p := 762409, hp := Block60672.hp762409, r := 93901, t := 589177, hrt := by decide, hc1 := Block60672.hc1762409, hpExp := Block60672.hpExp762409, ht := by decide },
  { original := ⟨60906, by norm_num⟩, p := 762409, hp := Block60672.hp762409, r := 174382, t := 210577, hrt := by decide, hc1 := Block60672.hc1762409, hpExp := Block60672.hpExp762409, ht := by decide },
  { original := ⟨60907, by norm_num⟩, p := 762409, hp := Block60672.hp762409, r := 698509, t := 725064, hrt := by decide, hc1 := Block60672.hc1762409, hpExp := Block60672.hpExp762409, ht := by decide },
  { original := ⟨60908, by norm_num⟩, p := 762479, hp := Block60672.hp762479, r := 197847, t := 405123, hrt := by decide, hc1 := Block60672.hc1762479, hpExp := Block60672.hpExp762479, ht := by decide },
  { original := ⟨60909, by norm_num⟩, p := 762491, hp := Block60672.hp762491, r := 384295, t := 566838, hrt := by decide, hc1 := Block60672.hc1762491, hpExp := Block60672.hpExp762491, ht := by decide },
  { original := ⟨60910, by norm_num⟩, p := 762499, hp := Block60672.hp762499, r := 142076, t := 613220, hrt := by decide, hc1 := Block60672.hc1762499, hpExp := Block60672.hpExp762499, ht := by decide },
  { original := ⟨60911, by norm_num⟩, p := 762499, hp := Block60672.hp762499, r := 477987, t := 643897, hrt := by decide, hc1 := Block60672.hc1762499, hpExp := Block60672.hpExp762499, ht := by decide },
  { original := ⟨60912, by norm_num⟩, p := 762499, hp := Block60672.hp762499, r := 633312, t := 267881, hrt := by decide, hc1 := Block60672.hc1762499, hpExp := Block60672.hpExp762499, ht := by decide },
  { original := ⟨60913, by norm_num⟩, p := 762529, hp := Block60672.hp762529, r := 504373, t := 616785, hrt := by decide, hc1 := Block60672.hc1762529, hpExp := Block60672.hpExp762529, ht := by decide },
  { original := ⟨60914, by norm_num⟩, p := 762563, hp := Block60672.hp762563, r := 30788, t := 218858, hrt := by decide, hc1 := Block60672.hc1762563, hpExp := Block60672.hpExp762563, ht := by decide },
  { original := ⟨60915, by norm_num⟩, p := 762571, hp := Block60672.hp762571, r := 255600, t := 73452, hrt := by decide, hc1 := Block60672.hc1762571, hpExp := Block60672.hpExp762571, ht := by decide },
  { original := ⟨60916, by norm_num⟩, p := 762577, hp := Block60672.hp762577, r := 69711, t := 9686, hrt := by decide, hc1 := Block60672.hc1762577, hpExp := Block60672.hpExp762577, ht := by decide },
  { original := ⟨60917, by norm_num⟩, p := 762647, hp := Block60672.hp762647, r := 82110, t := 560264, hrt := by decide, hc1 := Block60672.hc1762647, hpExp := Block60672.hpExp762647, ht := by decide },
  { original := ⟨60918, by norm_num⟩, p := 762653, hp := Block60672.hp762653, r := 216679, t := 503349, hrt := by decide, hc1 := Block60672.hc1762653, hpExp := Block60672.hpExp762653, ht := by decide },
  { original := ⟨60919, by norm_num⟩, p := 762667, hp := Block60672.hp762667, r := 209376, t := 491583, hrt := by decide, hc1 := Block60672.hc1762667, hpExp := Block60672.hpExp762667, ht := by decide },
  { original := ⟨60920, by norm_num⟩, p := 762721, hp := Block60672.hp762721, r := 692184, t := 648802, hrt := by decide, hc1 := Block60672.hc1762721, hpExp := Block60672.hpExp762721, ht := by decide },
  { original := ⟨60921, by norm_num⟩, p := 762737, hp := Block60672.hp762737, r := 22578, t := 683357, hrt := by decide, hc1 := Block60672.hc1762737, hpExp := Block60672.hpExp762737, ht := by decide },
  { original := ⟨60922, by norm_num⟩, p := 762737, hp := Block60672.hp762737, r := 204796, t := 685760, hrt := by decide, hc1 := Block60672.hc1762737, hpExp := Block60672.hpExp762737, ht := by decide },
  { original := ⟨60923, by norm_num⟩, p := 762737, hp := Block60672.hp762737, r := 732501, t := 156357, hrt := by decide, hc1 := Block60672.hc1762737, hpExp := Block60672.hpExp762737, ht := by decide },
  { original := ⟨60924, by norm_num⟩, p := 762743, hp := Block60672.hp762743, r := 57132, t := 160949, hrt := by decide, hc1 := Block60672.hc1762743, hpExp := Block60672.hpExp762743, ht := by decide },
  { original := ⟨60925, by norm_num⟩, p := 762743, hp := Block60672.hp762743, r := 202272, t := 444715, hrt := by decide, hc1 := Block60672.hc1762743, hpExp := Block60672.hpExp762743, ht := by decide },
  { original := ⟨60926, by norm_num⟩, p := 762743, hp := Block60672.hp762743, r := 532631, t := 157079, hrt := by decide, hc1 := Block60672.hc1762743, hpExp := Block60672.hpExp762743, ht := by decide },
  { original := ⟨60927, by norm_num⟩, p := 762761, hp := Block60672.hp762761, r := 742174, t := 250615, hrt := by decide, hc1 := Block60672.hc1762761, hpExp := Block60672.hpExp762761, ht := by decide },
  { original := ⟨60928, by norm_num⟩, p := 762779, hp := Block60672.hp762779, r := 760517, t := 424909, hrt := by decide, hc1 := Block60672.hc1762779, hpExp := Block60672.hpExp762779, ht := by decide },
  { original := ⟨60929, by norm_num⟩, p := 762791, hp := Block60672.hp762791, r := 415421, t := 478089, hrt := by decide, hc1 := Block60672.hc1762791, hpExp := Block60672.hpExp762791, ht := by decide },
  { original := ⟨60930, by norm_num⟩, p := 762821, hp := Block60672.hp762821, r := 272464, t := 230544, hrt := by decide, hc1 := Block60672.hc1762821, hpExp := Block60672.hpExp762821, ht := by decide },
  { original := ⟨60931, by norm_num⟩, p := 762823, hp := Block60672.hp762823, r := 492900, t := 587632, hrt := by decide, hc1 := Block60672.hc1762823, hpExp := Block60672.hpExp762823, ht := by decide },
  { original := ⟨60932, by norm_num⟩, p := 762893, hp := Block60672.hp762893, r := 183371, t := 70028, hrt := by decide, hc1 := Block60672.hc1762893, hpExp := Block60672.hpExp762893, ht := by decide },
  { original := ⟨60933, by norm_num⟩, p := 762893, hp := Block60672.hp762893, r := 471440, t := 532612, hrt := by decide, hc1 := Block60672.hc1762893, hpExp := Block60672.hpExp762893, ht := by decide },
  { original := ⟨60934, by norm_num⟩, p := 762893, hp := Block60672.hp762893, r := 754515, t := 160253, hrt := by decide, hc1 := Block60672.hc1762893, hpExp := Block60672.hpExp762893, ht := by decide },
  { original := ⟨60935, by norm_num⟩, p := 762899, hp := Block60672.hp762899, r := 708811, t := 586099, hrt := by decide, hc1 := Block60672.hc1762899, hpExp := Block60672.hpExp762899, ht := by decide },
  { original := ⟨60936, by norm_num⟩, p := 762899, hp := Block60672.hp762899, r := 711608, t := 175460, hrt := by decide, hc1 := Block60672.hc1762899, hpExp := Block60672.hpExp762899, ht := by decide },
  { original := ⟨60937, by norm_num⟩, p := 762899, hp := Block60672.hp762899, r := 738943, t := 1340, hrt := by decide, hc1 := Block60672.hc1762899, hpExp := Block60672.hpExp762899, ht := by decide },
  { original := ⟨60938, by norm_num⟩, p := 762901, hp := Block60672.hp762901, r := 317536, t := 296850, hrt := by decide, hc1 := Block60672.hc1762901, hpExp := Block60672.hpExp762901, ht := by decide },
  { original := ⟨60939, by norm_num⟩, p := 762913, hp := Block60672.hp762913, r := 731384, t := 643801, hrt := by decide, hc1 := Block60672.hc1762913, hpExp := Block60672.hpExp762913, ht := by decide },
  { original := ⟨60940, by norm_num⟩, p := 762919, hp := Block60672.hp762919, r := 232485, t := 301626, hrt := by decide, hc1 := Block60672.hc1762919, hpExp := Block60672.hpExp762919, ht := by decide },
  { original := ⟨60941, by norm_num⟩, p := 762959, hp := Block60672.hp762959, r := 257479, t := 618786, hrt := by decide, hc1 := Block60672.hc1762959, hpExp := Block60672.hpExp762959, ht := by decide },
  { original := ⟨60942, by norm_num⟩, p := 762959, hp := Block60672.hp762959, r := 509603, t := 267566, hrt := by decide, hc1 := Block60672.hc1762959, hpExp := Block60672.hpExp762959, ht := by decide },
  { original := ⟨60943, by norm_num⟩, p := 762959, hp := Block60672.hp762959, r := 702223, t := 639566, hrt := by decide, hc1 := Block60672.hc1762959, hpExp := Block60672.hpExp762959, ht := by decide },
  { original := ⟨60944, by norm_num⟩, p := 762989, hp := Block60672.hp762989, r := 393134, t := 113003, hrt := by decide, hc1 := Block60672.hc1762989, hpExp := Block60672.hpExp762989, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime60672 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert60672 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert60672_original : CertSeq 60672 cert60672 := by intro i; fin_cases i <;> rfl

theorem cert60672_rawRoot (i : Fin 256) : rawEval (cert60672 i).p (cert60672 i).r = 0 := by
  exact cert_rawRoot (cert60672 i)

@[simp] theorem prime60672_absNorm (i : Fin 256) :
    (prime60672 i).asIdeal.absNorm = (cert60672 i).p := by
  simp [prime60672]

@[simp] theorem prime60672_inertiaDeg (i : Fin 256) :
    (prime60672 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime60672]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert60672_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert60672_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime60672_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime60672_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
