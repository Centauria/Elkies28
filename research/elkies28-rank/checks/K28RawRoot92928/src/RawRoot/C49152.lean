import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block49152
theorem hp602047 : Nat.Prime 602047 := by norm_num
theorem hc1602047 : (K28Cubic.c1 : ZMod 602047) ≠ 0 := by decide
theorem hpExp602047 : ¬ 602047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 602047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp602057 : Nat.Prime 602057 := by norm_num
theorem hc1602057 : (K28Cubic.c1 : ZMod 602057) ≠ 0 := by decide
theorem hpExp602057 : ¬ 602057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 602057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp602081 : Nat.Prime 602081 := by norm_num
theorem hc1602081 : (K28Cubic.c1 : ZMod 602081) ≠ 0 := by decide
theorem hpExp602081 : ¬ 602081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 602081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp602093 : Nat.Prime 602093 := by norm_num
theorem hc1602093 : (K28Cubic.c1 : ZMod 602093) ≠ 0 := by decide
theorem hpExp602093 : ¬ 602093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 602093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp602099 : Nat.Prime 602099 := by norm_num
theorem hc1602099 : (K28Cubic.c1 : ZMod 602099) ≠ 0 := by decide
theorem hpExp602099 : ¬ 602099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 602099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp602111 : Nat.Prime 602111 := by norm_num
theorem hc1602111 : (K28Cubic.c1 : ZMod 602111) ≠ 0 := by decide
theorem hpExp602111 : ¬ 602111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 602111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp602137 : Nat.Prime 602137 := by norm_num
theorem hc1602137 : (K28Cubic.c1 : ZMod 602137) ≠ 0 := by decide
theorem hpExp602137 : ¬ 602137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 602137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp602141 : Nat.Prime 602141 := by norm_num
theorem hc1602141 : (K28Cubic.c1 : ZMod 602141) ≠ 0 := by decide
theorem hpExp602141 : ¬ 602141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 602141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp602197 : Nat.Prime 602197 := by norm_num
theorem hc1602197 : (K28Cubic.c1 : ZMod 602197) ≠ 0 := by decide
theorem hpExp602197 : ¬ 602197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 602197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp602221 : Nat.Prime 602221 := by norm_num
theorem hc1602221 : (K28Cubic.c1 : ZMod 602221) ≠ 0 := by decide
theorem hpExp602221 : ¬ 602221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 602221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp602227 : Nat.Prime 602227 := by norm_num
theorem hc1602227 : (K28Cubic.c1 : ZMod 602227) ≠ 0 := by decide
theorem hpExp602227 : ¬ 602227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 602227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp602233 : Nat.Prime 602233 := by norm_num
theorem hc1602233 : (K28Cubic.c1 : ZMod 602233) ≠ 0 := by decide
theorem hpExp602233 : ¬ 602233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 602233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp602257 : Nat.Prime 602257 := by norm_num
theorem hc1602257 : (K28Cubic.c1 : ZMod 602257) ≠ 0 := by decide
theorem hpExp602257 : ¬ 602257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 602257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp602267 : Nat.Prime 602267 := by norm_num
theorem hc1602267 : (K28Cubic.c1 : ZMod 602267) ≠ 0 := by decide
theorem hpExp602267 : ¬ 602267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 602267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp602269 : Nat.Prime 602269 := by norm_num
theorem hc1602269 : (K28Cubic.c1 : ZMod 602269) ≠ 0 := by decide
theorem hpExp602269 : ¬ 602269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 602269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp602297 : Nat.Prime 602297 := by norm_num
theorem hc1602297 : (K28Cubic.c1 : ZMod 602297) ≠ 0 := by decide
theorem hpExp602297 : ¬ 602297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 602297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp602309 : Nat.Prime 602309 := by norm_num
theorem hc1602309 : (K28Cubic.c1 : ZMod 602309) ≠ 0 := by decide
theorem hpExp602309 : ¬ 602309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 602309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp602317 : Nat.Prime 602317 := by norm_num
theorem hc1602317 : (K28Cubic.c1 : ZMod 602317) ≠ 0 := by decide
theorem hpExp602317 : ¬ 602317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 602317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp602351 : Nat.Prime 602351 := by norm_num
theorem hc1602351 : (K28Cubic.c1 : ZMod 602351) ≠ 0 := by decide
theorem hpExp602351 : ¬ 602351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 602351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp602383 : Nat.Prime 602383 := by norm_num
theorem hc1602383 : (K28Cubic.c1 : ZMod 602383) ≠ 0 := by decide
theorem hpExp602383 : ¬ 602383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 602383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp602401 : Nat.Prime 602401 := by norm_num
theorem hc1602401 : (K28Cubic.c1 : ZMod 602401) ≠ 0 := by decide
theorem hpExp602401 : ¬ 602401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 602401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp602411 : Nat.Prime 602411 := by norm_num
theorem hc1602411 : (K28Cubic.c1 : ZMod 602411) ≠ 0 := by decide
theorem hpExp602411 : ¬ 602411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 602411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp602431 : Nat.Prime 602431 := by norm_num
theorem hc1602431 : (K28Cubic.c1 : ZMod 602431) ≠ 0 := by decide
theorem hpExp602431 : ¬ 602431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 602431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp602461 : Nat.Prime 602461 := by norm_num
theorem hc1602461 : (K28Cubic.c1 : ZMod 602461) ≠ 0 := by decide
theorem hpExp602461 : ¬ 602461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 602461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp602477 : Nat.Prime 602477 := by norm_num
theorem hc1602477 : (K28Cubic.c1 : ZMod 602477) ≠ 0 := by decide
theorem hpExp602477 : ¬ 602477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 602477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp602479 : Nat.Prime 602479 := by norm_num
theorem hc1602479 : (K28Cubic.c1 : ZMod 602479) ≠ 0 := by decide
theorem hpExp602479 : ¬ 602479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 602479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp602489 : Nat.Prime 602489 := by norm_num
theorem hc1602489 : (K28Cubic.c1 : ZMod 602489) ≠ 0 := by decide
theorem hpExp602489 : ¬ 602489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 602489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp602501 : Nat.Prime 602501 := by norm_num
theorem hc1602501 : (K28Cubic.c1 : ZMod 602501) ≠ 0 := by decide
theorem hpExp602501 : ¬ 602501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 602501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp602521 : Nat.Prime 602521 := by norm_num
theorem hc1602521 : (K28Cubic.c1 : ZMod 602521) ≠ 0 := by decide
theorem hpExp602521 : ¬ 602521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 602521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp602543 : Nat.Prime 602543 := by norm_num
theorem hc1602543 : (K28Cubic.c1 : ZMod 602543) ≠ 0 := by decide
theorem hpExp602543 : ¬ 602543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 602543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp602551 : Nat.Prime 602551 := by norm_num
theorem hc1602551 : (K28Cubic.c1 : ZMod 602551) ≠ 0 := by decide
theorem hpExp602551 : ¬ 602551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 602551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp602597 : Nat.Prime 602597 := by norm_num
theorem hc1602597 : (K28Cubic.c1 : ZMod 602597) ≠ 0 := by decide
theorem hpExp602597 : ¬ 602597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 602597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp602627 : Nat.Prime 602627 := by norm_num
theorem hc1602627 : (K28Cubic.c1 : ZMod 602627) ≠ 0 := by decide
theorem hpExp602627 : ¬ 602627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 602627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp602639 : Nat.Prime 602639 := by norm_num
theorem hc1602639 : (K28Cubic.c1 : ZMod 602639) ≠ 0 := by decide
theorem hpExp602639 : ¬ 602639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 602639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp602677 : Nat.Prime 602677 := by norm_num
theorem hc1602677 : (K28Cubic.c1 : ZMod 602677) ≠ 0 := by decide
theorem hpExp602677 : ¬ 602677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 602677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp602687 : Nat.Prime 602687 := by norm_num
theorem hc1602687 : (K28Cubic.c1 : ZMod 602687) ≠ 0 := by decide
theorem hpExp602687 : ¬ 602687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 602687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp602689 : Nat.Prime 602689 := by norm_num
theorem hc1602689 : (K28Cubic.c1 : ZMod 602689) ≠ 0 := by decide
theorem hpExp602689 : ¬ 602689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 602689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp602711 : Nat.Prime 602711 := by norm_num
theorem hc1602711 : (K28Cubic.c1 : ZMod 602711) ≠ 0 := by decide
theorem hpExp602711 : ¬ 602711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 602711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp602713 : Nat.Prime 602713 := by norm_num
theorem hc1602713 : (K28Cubic.c1 : ZMod 602713) ≠ 0 := by decide
theorem hpExp602713 : ¬ 602713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 602713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp602717 : Nat.Prime 602717 := by norm_num
theorem hc1602717 : (K28Cubic.c1 : ZMod 602717) ≠ 0 := by decide
theorem hpExp602717 : ¬ 602717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 602717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp602729 : Nat.Prime 602729 := by norm_num
theorem hc1602729 : (K28Cubic.c1 : ZMod 602729) ≠ 0 := by decide
theorem hpExp602729 : ¬ 602729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 602729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp602743 : Nat.Prime 602743 := by norm_num
theorem hc1602743 : (K28Cubic.c1 : ZMod 602743) ≠ 0 := by decide
theorem hpExp602743 : ¬ 602743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 602743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp602753 : Nat.Prime 602753 := by norm_num
theorem hc1602753 : (K28Cubic.c1 : ZMod 602753) ≠ 0 := by decide
theorem hpExp602753 : ¬ 602753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 602753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp602759 : Nat.Prime 602759 := by norm_num
theorem hc1602759 : (K28Cubic.c1 : ZMod 602759) ≠ 0 := by decide
theorem hpExp602759 : ¬ 602759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 602759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp602779 : Nat.Prime 602779 := by norm_num
theorem hc1602779 : (K28Cubic.c1 : ZMod 602779) ≠ 0 := by decide
theorem hpExp602779 : ¬ 602779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 602779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp602821 : Nat.Prime 602821 := by norm_num
theorem hc1602821 : (K28Cubic.c1 : ZMod 602821) ≠ 0 := by decide
theorem hpExp602821 : ¬ 602821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 602821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp602831 : Nat.Prime 602831 := by norm_num
theorem hc1602831 : (K28Cubic.c1 : ZMod 602831) ≠ 0 := by decide
theorem hpExp602831 : ¬ 602831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 602831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp602867 : Nat.Prime 602867 := by norm_num
theorem hc1602867 : (K28Cubic.c1 : ZMod 602867) ≠ 0 := by decide
theorem hpExp602867 : ¬ 602867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 602867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp602887 : Nat.Prime 602887 := by norm_num
theorem hc1602887 : (K28Cubic.c1 : ZMod 602887) ≠ 0 := by decide
theorem hpExp602887 : ¬ 602887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 602887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp602891 : Nat.Prime 602891 := by norm_num
theorem hc1602891 : (K28Cubic.c1 : ZMod 602891) ≠ 0 := by decide
theorem hpExp602891 : ¬ 602891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 602891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp602909 : Nat.Prime 602909 := by norm_num
theorem hc1602909 : (K28Cubic.c1 : ZMod 602909) ≠ 0 := by decide
theorem hpExp602909 : ¬ 602909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 602909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp602929 : Nat.Prime 602929 := by norm_num
theorem hc1602929 : (K28Cubic.c1 : ZMod 602929) ≠ 0 := by decide
theorem hpExp602929 : ¬ 602929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 602929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp602951 : Nat.Prime 602951 := by norm_num
theorem hc1602951 : (K28Cubic.c1 : ZMod 602951) ≠ 0 := by decide
theorem hpExp602951 : ¬ 602951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 602951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp602971 : Nat.Prime 602971 := by norm_num
theorem hc1602971 : (K28Cubic.c1 : ZMod 602971) ≠ 0 := by decide
theorem hpExp602971 : ¬ 602971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 602971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp602983 : Nat.Prime 602983 := by norm_num
theorem hc1602983 : (K28Cubic.c1 : ZMod 602983) ≠ 0 := by decide
theorem hpExp602983 : ¬ 602983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 602983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp603011 : Nat.Prime 603011 := by norm_num
theorem hc1603011 : (K28Cubic.c1 : ZMod 603011) ≠ 0 := by decide
theorem hpExp603011 : ¬ 603011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 603011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp603013 : Nat.Prime 603013 := by norm_num
theorem hc1603013 : (K28Cubic.c1 : ZMod 603013) ≠ 0 := by decide
theorem hpExp603013 : ¬ 603013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 603013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp603077 : Nat.Prime 603077 := by norm_num
theorem hc1603077 : (K28Cubic.c1 : ZMod 603077) ≠ 0 := by decide
theorem hpExp603077 : ¬ 603077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 603077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp603101 : Nat.Prime 603101 := by norm_num
theorem hc1603101 : (K28Cubic.c1 : ZMod 603101) ≠ 0 := by decide
theorem hpExp603101 : ¬ 603101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 603101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp603103 : Nat.Prime 603103 := by norm_num
theorem hc1603103 : (K28Cubic.c1 : ZMod 603103) ≠ 0 := by decide
theorem hpExp603103 : ¬ 603103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 603103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp603131 : Nat.Prime 603131 := by norm_num
theorem hc1603131 : (K28Cubic.c1 : ZMod 603131) ≠ 0 := by decide
theorem hpExp603131 : ¬ 603131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 603131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp603149 : Nat.Prime 603149 := by norm_num
theorem hc1603149 : (K28Cubic.c1 : ZMod 603149) ≠ 0 := by decide
theorem hpExp603149 : ¬ 603149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 603149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp603173 : Nat.Prime 603173 := by norm_num
theorem hc1603173 : (K28Cubic.c1 : ZMod 603173) ≠ 0 := by decide
theorem hpExp603173 : ¬ 603173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 603173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp603191 : Nat.Prime 603191 := by norm_num
theorem hc1603191 : (K28Cubic.c1 : ZMod 603191) ≠ 0 := by decide
theorem hpExp603191 : ¬ 603191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 603191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp603203 : Nat.Prime 603203 := by norm_num
theorem hc1603203 : (K28Cubic.c1 : ZMod 603203) ≠ 0 := by decide
theorem hpExp603203 : ¬ 603203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 603203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp603209 : Nat.Prime 603209 := by norm_num
theorem hc1603209 : (K28Cubic.c1 : ZMod 603209) ≠ 0 := by decide
theorem hpExp603209 : ¬ 603209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 603209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp603217 : Nat.Prime 603217 := by norm_num
theorem hc1603217 : (K28Cubic.c1 : ZMod 603217) ≠ 0 := by decide
theorem hpExp603217 : ¬ 603217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 603217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp603227 : Nat.Prime 603227 := by norm_num
theorem hc1603227 : (K28Cubic.c1 : ZMod 603227) ≠ 0 := by decide
theorem hpExp603227 : ¬ 603227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 603227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp603257 : Nat.Prime 603257 := by norm_num
theorem hc1603257 : (K28Cubic.c1 : ZMod 603257) ≠ 0 := by decide
theorem hpExp603257 : ¬ 603257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 603257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp603283 : Nat.Prime 603283 := by norm_num
theorem hc1603283 : (K28Cubic.c1 : ZMod 603283) ≠ 0 := by decide
theorem hpExp603283 : ¬ 603283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 603283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp603319 : Nat.Prime 603319 := by norm_num
theorem hc1603319 : (K28Cubic.c1 : ZMod 603319) ≠ 0 := by decide
theorem hpExp603319 : ¬ 603319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 603319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp603349 : Nat.Prime 603349 := by norm_num
theorem hc1603349 : (K28Cubic.c1 : ZMod 603349) ≠ 0 := by decide
theorem hpExp603349 : ¬ 603349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 603349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp603389 : Nat.Prime 603389 := by norm_num
theorem hc1603389 : (K28Cubic.c1 : ZMod 603389) ≠ 0 := by decide
theorem hpExp603389 : ¬ 603389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 603389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp603401 : Nat.Prime 603401 := by norm_num
theorem hc1603401 : (K28Cubic.c1 : ZMod 603401) ≠ 0 := by decide
theorem hpExp603401 : ¬ 603401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 603401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp603443 : Nat.Prime 603443 := by norm_num
theorem hc1603443 : (K28Cubic.c1 : ZMod 603443) ≠ 0 := by decide
theorem hpExp603443 : ¬ 603443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 603443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp603457 : Nat.Prime 603457 := by norm_num
theorem hc1603457 : (K28Cubic.c1 : ZMod 603457) ≠ 0 := by decide
theorem hpExp603457 : ¬ 603457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 603457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp603467 : Nat.Prime 603467 := by norm_num
theorem hc1603467 : (K28Cubic.c1 : ZMod 603467) ≠ 0 := by decide
theorem hpExp603467 : ¬ 603467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 603467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp603503 : Nat.Prime 603503 := by norm_num
theorem hc1603503 : (K28Cubic.c1 : ZMod 603503) ≠ 0 := by decide
theorem hpExp603503 : ¬ 603503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 603503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp603521 : Nat.Prime 603521 := by norm_num
theorem hc1603521 : (K28Cubic.c1 : ZMod 603521) ≠ 0 := by decide
theorem hpExp603521 : ¬ 603521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 603521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp603523 : Nat.Prime 603523 := by norm_num
theorem hc1603523 : (K28Cubic.c1 : ZMod 603523) ≠ 0 := by decide
theorem hpExp603523 : ¬ 603523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 603523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp603529 : Nat.Prime 603529 := by norm_num
theorem hc1603529 : (K28Cubic.c1 : ZMod 603529) ≠ 0 := by decide
theorem hpExp603529 : ¬ 603529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 603529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp603541 : Nat.Prime 603541 := by norm_num
theorem hc1603541 : (K28Cubic.c1 : ZMod 603541) ≠ 0 := by decide
theorem hpExp603541 : ¬ 603541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 603541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp603553 : Nat.Prime 603553 := by norm_num
theorem hc1603553 : (K28Cubic.c1 : ZMod 603553) ≠ 0 := by decide
theorem hpExp603553 : ¬ 603553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 603553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp603557 : Nat.Prime 603557 := by norm_num
theorem hc1603557 : (K28Cubic.c1 : ZMod 603557) ≠ 0 := by decide
theorem hpExp603557 : ¬ 603557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 603557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp603607 : Nat.Prime 603607 := by norm_num
theorem hc1603607 : (K28Cubic.c1 : ZMod 603607) ≠ 0 := by decide
theorem hpExp603607 : ¬ 603607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 603607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp603623 : Nat.Prime 603623 := by norm_num
theorem hc1603623 : (K28Cubic.c1 : ZMod 603623) ≠ 0 := by decide
theorem hpExp603623 : ¬ 603623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 603623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp603679 : Nat.Prime 603679 := by norm_num
theorem hc1603679 : (K28Cubic.c1 : ZMod 603679) ≠ 0 := by decide
theorem hpExp603679 : ¬ 603679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 603679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp603689 : Nat.Prime 603689 := by norm_num
theorem hc1603689 : (K28Cubic.c1 : ZMod 603689) ≠ 0 := by decide
theorem hpExp603689 : ¬ 603689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 603689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp603731 : Nat.Prime 603731 := by norm_num
theorem hc1603731 : (K28Cubic.c1 : ZMod 603731) ≠ 0 := by decide
theorem hpExp603731 : ¬ 603731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 603731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp603739 : Nat.Prime 603739 := by norm_num
theorem hc1603739 : (K28Cubic.c1 : ZMod 603739) ≠ 0 := by decide
theorem hpExp603739 : ¬ 603739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 603739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp603761 : Nat.Prime 603761 := by norm_num
theorem hc1603761 : (K28Cubic.c1 : ZMod 603761) ≠ 0 := by decide
theorem hpExp603761 : ¬ 603761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 603761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp603769 : Nat.Prime 603769 := by norm_num
theorem hc1603769 : (K28Cubic.c1 : ZMod 603769) ≠ 0 := by decide
theorem hpExp603769 : ¬ 603769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 603769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp603781 : Nat.Prime 603781 := by norm_num
theorem hc1603781 : (K28Cubic.c1 : ZMod 603781) ≠ 0 := by decide
theorem hpExp603781 : ¬ 603781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 603781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp603793 : Nat.Prime 603793 := by norm_num
theorem hc1603793 : (K28Cubic.c1 : ZMod 603793) ≠ 0 := by decide
theorem hpExp603793 : ¬ 603793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 603793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp603817 : Nat.Prime 603817 := by norm_num
theorem hc1603817 : (K28Cubic.c1 : ZMod 603817) ≠ 0 := by decide
theorem hpExp603817 : ¬ 603817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 603817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp603833 : Nat.Prime 603833 := by norm_num
theorem hc1603833 : (K28Cubic.c1 : ZMod 603833) ≠ 0 := by decide
theorem hpExp603833 : ¬ 603833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 603833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp603847 : Nat.Prime 603847 := by norm_num
theorem hc1603847 : (K28Cubic.c1 : ZMod 603847) ≠ 0 := by decide
theorem hpExp603847 : ¬ 603847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 603847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp603893 : Nat.Prime 603893 := by norm_num
theorem hc1603893 : (K28Cubic.c1 : ZMod 603893) ≠ 0 := by decide
theorem hpExp603893 : ¬ 603893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 603893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp603899 : Nat.Prime 603899 := by norm_num
theorem hc1603899 : (K28Cubic.c1 : ZMod 603899) ≠ 0 := by decide
theorem hpExp603899 : ¬ 603899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 603899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp603917 : Nat.Prime 603917 := by norm_num
theorem hc1603917 : (K28Cubic.c1 : ZMod 603917) ≠ 0 := by decide
theorem hpExp603917 : ¬ 603917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 603917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp603919 : Nat.Prime 603919 := by norm_num
theorem hc1603919 : (K28Cubic.c1 : ZMod 603919) ≠ 0 := by decide
theorem hpExp603919 : ¬ 603919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 603919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp603937 : Nat.Prime 603937 := by norm_num
theorem hc1603937 : (K28Cubic.c1 : ZMod 603937) ≠ 0 := by decide
theorem hpExp603937 : ¬ 603937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 603937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp603947 : Nat.Prime 603947 := by norm_num
theorem hc1603947 : (K28Cubic.c1 : ZMod 603947) ≠ 0 := by decide
theorem hpExp603947 : ¬ 603947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 603947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp603949 : Nat.Prime 603949 := by norm_num
theorem hc1603949 : (K28Cubic.c1 : ZMod 603949) ≠ 0 := by decide
theorem hpExp603949 : ¬ 603949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 603949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp603989 : Nat.Prime 603989 := by norm_num
theorem hc1603989 : (K28Cubic.c1 : ZMod 603989) ≠ 0 := by decide
theorem hpExp603989 : ¬ 603989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 603989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp604007 : Nat.Prime 604007 := by norm_num
theorem hc1604007 : (K28Cubic.c1 : ZMod 604007) ≠ 0 := by decide
theorem hpExp604007 : ¬ 604007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 604007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp604013 : Nat.Prime 604013 := by norm_num
theorem hc1604013 : (K28Cubic.c1 : ZMod 604013) ≠ 0 := by decide
theorem hpExp604013 : ¬ 604013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 604013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp604031 : Nat.Prime 604031 := by norm_num
theorem hc1604031 : (K28Cubic.c1 : ZMod 604031) ≠ 0 := by decide
theorem hpExp604031 : ¬ 604031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 604031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp604063 : Nat.Prime 604063 := by norm_num
theorem hc1604063 : (K28Cubic.c1 : ZMod 604063) ≠ 0 := by decide
theorem hpExp604063 : ¬ 604063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 604063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp604171 : Nat.Prime 604171 := by norm_num
theorem hc1604171 : (K28Cubic.c1 : ZMod 604171) ≠ 0 := by decide
theorem hpExp604171 : ¬ 604171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 604171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp604237 : Nat.Prime 604237 := by norm_num
theorem hc1604237 : (K28Cubic.c1 : ZMod 604237) ≠ 0 := by decide
theorem hpExp604237 : ¬ 604237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 604237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp604243 : Nat.Prime 604243 := by norm_num
theorem hc1604243 : (K28Cubic.c1 : ZMod 604243) ≠ 0 := by decide
theorem hpExp604243 : ¬ 604243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 604243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp604249 : Nat.Prime 604249 := by norm_num
theorem hc1604249 : (K28Cubic.c1 : ZMod 604249) ≠ 0 := by decide
theorem hpExp604249 : ¬ 604249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 604249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp604259 : Nat.Prime 604259 := by norm_num
theorem hc1604259 : (K28Cubic.c1 : ZMod 604259) ≠ 0 := by decide
theorem hpExp604259 : ¬ 604259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 604259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp604277 : Nat.Prime 604277 := by norm_num
theorem hc1604277 : (K28Cubic.c1 : ZMod 604277) ≠ 0 := by decide
theorem hpExp604277 : ¬ 604277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 604277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp604291 : Nat.Prime 604291 := by norm_num
theorem hc1604291 : (K28Cubic.c1 : ZMod 604291) ≠ 0 := by decide
theorem hpExp604291 : ¬ 604291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 604291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp604309 : Nat.Prime 604309 := by norm_num
theorem hc1604309 : (K28Cubic.c1 : ZMod 604309) ≠ 0 := by decide
theorem hpExp604309 : ¬ 604309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 604309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp604313 : Nat.Prime 604313 := by norm_num
theorem hc1604313 : (K28Cubic.c1 : ZMod 604313) ≠ 0 := by decide
theorem hpExp604313 : ¬ 604313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 604313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp604343 : Nat.Prime 604343 := by norm_num
theorem hc1604343 : (K28Cubic.c1 : ZMod 604343) ≠ 0 := by decide
theorem hpExp604343 : ¬ 604343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 604343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp604349 : Nat.Prime 604349 := by norm_num
theorem hc1604349 : (K28Cubic.c1 : ZMod 604349) ≠ 0 := by decide
theorem hpExp604349 : ¬ 604349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 604349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp604369 : Nat.Prime 604369 := by norm_num
theorem hc1604369 : (K28Cubic.c1 : ZMod 604369) ≠ 0 := by decide
theorem hpExp604369 : ¬ 604369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 604369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp604397 : Nat.Prime 604397 := by norm_num
theorem hc1604397 : (K28Cubic.c1 : ZMod 604397) ≠ 0 := by decide
theorem hpExp604397 : ¬ 604397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 604397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp604411 : Nat.Prime 604411 := by norm_num
theorem hc1604411 : (K28Cubic.c1 : ZMod 604411) ≠ 0 := by decide
theorem hpExp604411 : ¬ 604411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 604411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp604433 : Nat.Prime 604433 := by norm_num
theorem hc1604433 : (K28Cubic.c1 : ZMod 604433) ≠ 0 := by decide
theorem hpExp604433 : ¬ 604433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 604433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp604441 : Nat.Prime 604441 := by norm_num
theorem hc1604441 : (K28Cubic.c1 : ZMod 604441) ≠ 0 := by decide
theorem hpExp604441 : ¬ 604441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 604441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp604477 : Nat.Prime 604477 := by norm_num
theorem hc1604477 : (K28Cubic.c1 : ZMod 604477) ≠ 0 := by decide
theorem hpExp604477 : ¬ 604477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 604477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp604481 : Nat.Prime 604481 := by norm_num
theorem hc1604481 : (K28Cubic.c1 : ZMod 604481) ≠ 0 := by decide
theorem hpExp604481 : ¬ 604481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 604481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp604517 : Nat.Prime 604517 := by norm_num
theorem hc1604517 : (K28Cubic.c1 : ZMod 604517) ≠ 0 := by decide
theorem hpExp604517 : ¬ 604517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 604517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp604579 : Nat.Prime 604579 := by norm_num
theorem hc1604579 : (K28Cubic.c1 : ZMod 604579) ≠ 0 := by decide
theorem hpExp604579 : ¬ 604579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 604579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp604589 : Nat.Prime 604589 := by norm_num
theorem hc1604589 : (K28Cubic.c1 : ZMod 604589) ≠ 0 := by decide
theorem hpExp604589 : ¬ 604589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 604589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp604609 : Nat.Prime 604609 := by norm_num
theorem hc1604609 : (K28Cubic.c1 : ZMod 604609) ≠ 0 := by decide
theorem hpExp604609 : ¬ 604609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 604609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp604613 : Nat.Prime 604613 := by norm_num
theorem hc1604613 : (K28Cubic.c1 : ZMod 604613) ≠ 0 := by decide
theorem hpExp604613 : ¬ 604613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 604613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp604649 : Nat.Prime 604649 := by norm_num
theorem hc1604649 : (K28Cubic.c1 : ZMod 604649) ≠ 0 := by decide
theorem hpExp604649 : ¬ 604649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 604649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp604651 : Nat.Prime 604651 := by norm_num
theorem hc1604651 : (K28Cubic.c1 : ZMod 604651) ≠ 0 := by decide
theorem hpExp604651 : ¬ 604651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 604651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp604699 : Nat.Prime 604699 := by norm_num
theorem hc1604699 : (K28Cubic.c1 : ZMod 604699) ≠ 0 := by decide
theorem hpExp604699 : ¬ 604699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 604699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp604711 : Nat.Prime 604711 := by norm_num
theorem hc1604711 : (K28Cubic.c1 : ZMod 604711) ≠ 0 := by decide
theorem hpExp604711 : ¬ 604711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 604711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp604727 : Nat.Prime 604727 := by norm_num
theorem hc1604727 : (K28Cubic.c1 : ZMod 604727) ≠ 0 := by decide
theorem hpExp604727 : ¬ 604727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 604727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp604729 : Nat.Prime 604729 := by norm_num
theorem hc1604729 : (K28Cubic.c1 : ZMod 604729) ≠ 0 := by decide
theorem hpExp604729 : ¬ 604729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 604729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp604733 : Nat.Prime 604733 := by norm_num
theorem hc1604733 : (K28Cubic.c1 : ZMod 604733) ≠ 0 := by decide
theorem hpExp604733 : ¬ 604733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 604733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp604753 : Nat.Prime 604753 := by norm_num
theorem hc1604753 : (K28Cubic.c1 : ZMod 604753) ≠ 0 := by decide
theorem hpExp604753 : ¬ 604753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 604753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp604759 : Nat.Prime 604759 := by norm_num
theorem hc1604759 : (K28Cubic.c1 : ZMod 604759) ≠ 0 := by decide
theorem hpExp604759 : ¬ 604759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 604759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp604781 : Nat.Prime 604781 := by norm_num
theorem hc1604781 : (K28Cubic.c1 : ZMod 604781) ≠ 0 := by decide
theorem hpExp604781 : ¬ 604781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 604781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp604811 : Nat.Prime 604811 := by norm_num
theorem hc1604811 : (K28Cubic.c1 : ZMod 604811) ≠ 0 := by decide
theorem hpExp604811 : ¬ 604811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 604811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp604819 : Nat.Prime 604819 := by norm_num
theorem hc1604819 : (K28Cubic.c1 : ZMod 604819) ≠ 0 := by decide
theorem hpExp604819 : ¬ 604819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 604819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp604823 : Nat.Prime 604823 := by norm_num
theorem hc1604823 : (K28Cubic.c1 : ZMod 604823) ≠ 0 := by decide
theorem hpExp604823 : ¬ 604823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 604823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp604829 : Nat.Prime 604829 := by norm_num
theorem hc1604829 : (K28Cubic.c1 : ZMod 604829) ≠ 0 := by decide
theorem hpExp604829 : ¬ 604829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 604829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp604837 : Nat.Prime 604837 := by norm_num
theorem hc1604837 : (K28Cubic.c1 : ZMod 604837) ≠ 0 := by decide
theorem hpExp604837 : ¬ 604837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 604837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp604861 : Nat.Prime 604861 := by norm_num
theorem hc1604861 : (K28Cubic.c1 : ZMod 604861) ≠ 0 := by decide
theorem hpExp604861 : ¬ 604861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 604861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp604867 : Nat.Prime 604867 := by norm_num
theorem hc1604867 : (K28Cubic.c1 : ZMod 604867) ≠ 0 := by decide
theorem hpExp604867 : ¬ 604867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 604867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp604883 : Nat.Prime 604883 := by norm_num
theorem hc1604883 : (K28Cubic.c1 : ZMod 604883) ≠ 0 := by decide
theorem hpExp604883 : ¬ 604883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 604883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp604907 : Nat.Prime 604907 := by norm_num
theorem hc1604907 : (K28Cubic.c1 : ZMod 604907) ≠ 0 := by decide
theorem hpExp604907 : ¬ 604907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 604907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp604931 : Nat.Prime 604931 := by norm_num
theorem hc1604931 : (K28Cubic.c1 : ZMod 604931) ≠ 0 := by decide
theorem hpExp604931 : ¬ 604931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 604931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp604939 : Nat.Prime 604939 := by norm_num
theorem hc1604939 : (K28Cubic.c1 : ZMod 604939) ≠ 0 := by decide
theorem hpExp604939 : ¬ 604939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 604939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp604957 : Nat.Prime 604957 := by norm_num
theorem hc1604957 : (K28Cubic.c1 : ZMod 604957) ≠ 0 := by decide
theorem hpExp604957 : ¬ 604957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 604957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp605009 : Nat.Prime 605009 := by norm_num
theorem hc1605009 : (K28Cubic.c1 : ZMod 605009) ≠ 0 := by decide
theorem hpExp605009 : ¬ 605009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 605009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp605023 : Nat.Prime 605023 := by norm_num
theorem hc1605023 : (K28Cubic.c1 : ZMod 605023) ≠ 0 := by decide
theorem hpExp605023 : ¬ 605023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 605023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp605039 : Nat.Prime 605039 := by norm_num
theorem hc1605039 : (K28Cubic.c1 : ZMod 605039) ≠ 0 := by decide
theorem hpExp605039 : ¬ 605039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 605039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp605069 : Nat.Prime 605069 := by norm_num
theorem hc1605069 : (K28Cubic.c1 : ZMod 605069) ≠ 0 := by decide
theorem hpExp605069 : ¬ 605069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 605069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp605113 : Nat.Prime 605113 := by norm_num
theorem hc1605113 : (K28Cubic.c1 : ZMod 605113) ≠ 0 := by decide
theorem hpExp605113 : ¬ 605113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 605113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp605147 : Nat.Prime 605147 := by norm_num
theorem hc1605147 : (K28Cubic.c1 : ZMod 605147) ≠ 0 := by decide
theorem hpExp605147 : ¬ 605147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 605147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp605167 : Nat.Prime 605167 := by norm_num
theorem hc1605167 : (K28Cubic.c1 : ZMod 605167) ≠ 0 := by decide
theorem hpExp605167 : ¬ 605167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 605167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp605191 : Nat.Prime 605191 := by norm_num
theorem hc1605191 : (K28Cubic.c1 : ZMod 605191) ≠ 0 := by decide
theorem hpExp605191 : ¬ 605191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 605191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp605221 : Nat.Prime 605221 := by norm_num
theorem hc1605221 : (K28Cubic.c1 : ZMod 605221) ≠ 0 := by decide
theorem hpExp605221 : ¬ 605221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 605221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp605233 : Nat.Prime 605233 := by norm_num
theorem hc1605233 : (K28Cubic.c1 : ZMod 605233) ≠ 0 := by decide
theorem hpExp605233 : ¬ 605233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 605233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp605239 : Nat.Prime 605239 := by norm_num
theorem hc1605239 : (K28Cubic.c1 : ZMod 605239) ≠ 0 := by decide
theorem hpExp605239 : ¬ 605239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 605239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp605249 : Nat.Prime 605249 := by norm_num
theorem hc1605249 : (K28Cubic.c1 : ZMod 605249) ≠ 0 := by decide
theorem hpExp605249 : ¬ 605249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 605249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp605261 : Nat.Prime 605261 := by norm_num
theorem hc1605261 : (K28Cubic.c1 : ZMod 605261) ≠ 0 := by decide
theorem hpExp605261 : ¬ 605261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 605261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp605309 : Nat.Prime 605309 := by norm_num
theorem hc1605309 : (K28Cubic.c1 : ZMod 605309) ≠ 0 := by decide
theorem hpExp605309 : ¬ 605309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 605309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp605323 : Nat.Prime 605323 := by norm_num
theorem hc1605323 : (K28Cubic.c1 : ZMod 605323) ≠ 0 := by decide
theorem hpExp605323 : ¬ 605323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 605323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp605329 : Nat.Prime 605329 := by norm_num
theorem hc1605329 : (K28Cubic.c1 : ZMod 605329) ≠ 0 := by decide
theorem hpExp605329 : ¬ 605329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 605329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block49152

/-- Raw-root certificates 49152 through 49407; original columns are stored explicitly. -/
def cert49152 : Fin 256 → RootCert := ![
  { original := ⟨49169, by norm_num⟩, p := 602047, hp := Block49152.hp602047, r := 31059, t := 594063, hrt := by decide, hc1 := Block49152.hc1602047, hpExp := Block49152.hpExp602047, ht := by decide },
  { original := ⟨49170, by norm_num⟩, p := 602057, hp := Block49152.hp602057, r := 344091, t := 199156, hrt := by decide, hc1 := Block49152.hc1602057, hpExp := Block49152.hpExp602057, ht := by decide },
  { original := ⟨49171, by norm_num⟩, p := 602081, hp := Block49152.hp602081, r := 160950, t := 229425, hrt := by decide, hc1 := Block49152.hc1602081, hpExp := Block49152.hpExp602081, ht := by decide },
  { original := ⟨49172, by norm_num⟩, p := 602093, hp := Block49152.hp602093, r := 110795, t := 167223, hrt := by decide, hc1 := Block49152.hc1602093, hpExp := Block49152.hpExp602093, ht := by decide },
  { original := ⟨49173, by norm_num⟩, p := 602093, hp := Block49152.hp602093, r := 492154, t := 327101, hrt := by decide, hc1 := Block49152.hc1602093, hpExp := Block49152.hpExp602093, ht := by decide },
  { original := ⟨49174, by norm_num⟩, p := 602093, hp := Block49152.hp602093, r := 562425, t := 107769, hrt := by decide, hc1 := Block49152.hc1602093, hpExp := Block49152.hpExp602093, ht := by decide },
  { original := ⟨49175, by norm_num⟩, p := 602099, hp := Block49152.hp602099, r := 508273, t := 127785, hrt := by decide, hc1 := Block49152.hc1602099, hpExp := Block49152.hpExp602099, ht := by decide },
  { original := ⟨49176, by norm_num⟩, p := 602111, hp := Block49152.hp602111, r := 440408, t := 181368, hrt := by decide, hc1 := Block49152.hc1602111, hpExp := Block49152.hpExp602111, ht := by decide },
  { original := ⟨49177, by norm_num⟩, p := 602137, hp := Block49152.hp602137, r := 326413, t := 54470, hrt := by decide, hc1 := Block49152.hc1602137, hpExp := Block49152.hpExp602137, ht := by decide },
  { original := ⟨49178, by norm_num⟩, p := 602137, hp := Block49152.hp602137, r := 473323, t := 148903, hrt := by decide, hc1 := Block49152.hc1602137, hpExp := Block49152.hpExp602137, ht := by decide },
  { original := ⟨49179, by norm_num⟩, p := 602137, hp := Block49152.hp602137, r := 510512, t := 398764, hrt := by decide, hc1 := Block49152.hc1602137, hpExp := Block49152.hpExp602137, ht := by decide },
  { original := ⟨49180, by norm_num⟩, p := 602141, hp := Block49152.hp602141, r := 118765, t := 513789, hrt := by decide, hc1 := Block49152.hc1602141, hpExp := Block49152.hpExp602141, ht := by decide },
  { original := ⟨49181, by norm_num⟩, p := 602141, hp := Block49152.hp602141, r := 183054, t := 7615, hrt := by decide, hc1 := Block49152.hc1602141, hpExp := Block49152.hpExp602141, ht := by decide },
  { original := ⟨49182, by norm_num⟩, p := 602141, hp := Block49152.hp602141, r := 227879, t := 80737, hrt := by decide, hc1 := Block49152.hc1602141, hpExp := Block49152.hpExp602141, ht := by decide },
  { original := ⟨49183, by norm_num⟩, p := 602197, hp := Block49152.hp602197, r := 123644, t := 392267, hrt := by decide, hc1 := Block49152.hc1602197, hpExp := Block49152.hpExp602197, ht := by decide },
  { original := ⟨49184, by norm_num⟩, p := 602197, hp := Block49152.hp602197, r := 158105, t := 61832, hrt := by decide, hc1 := Block49152.hc1602197, hpExp := Block49152.hpExp602197, ht := by decide },
  { original := ⟨49185, by norm_num⟩, p := 602197, hp := Block49152.hp602197, r := 478738, t := 148098, hrt := by decide, hc1 := Block49152.hc1602197, hpExp := Block49152.hpExp602197, ht := by decide },
  { original := ⟨49186, by norm_num⟩, p := 602221, hp := Block49152.hp602221, r := 234182, t := 240335, hrt := by decide, hc1 := Block49152.hc1602221, hpExp := Block49152.hpExp602221, ht := by decide },
  { original := ⟨49187, by norm_num⟩, p := 602221, hp := Block49152.hp602221, r := 508559, t := 541957, hrt := by decide, hc1 := Block49152.hc1602221, hpExp := Block49152.hpExp602221, ht := by decide },
  { original := ⟨49188, by norm_num⟩, p := 602221, hp := Block49152.hp602221, r := 531416, t := 422150, hrt := by decide, hc1 := Block49152.hc1602221, hpExp := Block49152.hpExp602221, ht := by decide },
  { original := ⟨49189, by norm_num⟩, p := 602227, hp := Block49152.hp602227, r := 310978, t := 148384, hrt := by decide, hc1 := Block49152.hc1602227, hpExp := Block49152.hpExp602227, ht := by decide },
  { original := ⟨49190, by norm_num⟩, p := 602233, hp := Block49152.hp602233, r := 490901, t := 102782, hrt := by decide, hc1 := Block49152.hc1602233, hpExp := Block49152.hpExp602233, ht := by decide },
  { original := ⟨49191, by norm_num⟩, p := 602257, hp := Block49152.hp602257, r := 593522, t := 72909, hrt := by decide, hc1 := Block49152.hc1602257, hpExp := Block49152.hpExp602257, ht := by decide },
  { original := ⟨49192, by norm_num⟩, p := 602267, hp := Block49152.hp602267, r := 450501, t := 193036, hrt := by decide, hc1 := Block49152.hc1602267, hpExp := Block49152.hpExp602267, ht := by decide },
  { original := ⟨49193, by norm_num⟩, p := 602269, hp := Block49152.hp602269, r := 292464, t := 415155, hrt := by decide, hc1 := Block49152.hc1602269, hpExp := Block49152.hpExp602269, ht := by decide },
  { original := ⟨49194, by norm_num⟩, p := 602297, hp := Block49152.hp602297, r := 567410, t := 353147, hrt := by decide, hc1 := Block49152.hc1602297, hpExp := Block49152.hpExp602297, ht := by decide },
  { original := ⟨49195, by norm_num⟩, p := 602309, hp := Block49152.hp602309, r := 201416, t := 362720, hrt := by decide, hc1 := Block49152.hc1602309, hpExp := Block49152.hpExp602309, ht := by decide },
  { original := ⟨49196, by norm_num⟩, p := 602317, hp := Block49152.hp602317, r := 79750, t := 116260, hrt := by decide, hc1 := Block49152.hc1602317, hpExp := Block49152.hpExp602317, ht := by decide },
  { original := ⟨49197, by norm_num⟩, p := 602351, hp := Block49152.hp602351, r := 528435, t := 547757, hrt := by decide, hc1 := Block49152.hc1602351, hpExp := Block49152.hpExp602351, ht := by decide },
  { original := ⟨49198, by norm_num⟩, p := 602383, hp := Block49152.hp602383, r := 70020, t := 592019, hrt := by decide, hc1 := Block49152.hc1602383, hpExp := Block49152.hpExp602383, ht := by decide },
  { original := ⟨49199, by norm_num⟩, p := 602401, hp := Block49152.hp602401, r := 407838, t := 122193, hrt := by decide, hc1 := Block49152.hc1602401, hpExp := Block49152.hpExp602401, ht := by decide },
  { original := ⟨49200, by norm_num⟩, p := 602411, hp := Block49152.hp602411, r := 360795, t := 135459, hrt := by decide, hc1 := Block49152.hc1602411, hpExp := Block49152.hpExp602411, ht := by decide },
  { original := ⟨49201, by norm_num⟩, p := 602431, hp := Block49152.hp602431, r := 17717, t := 199591, hrt := by decide, hc1 := Block49152.hc1602431, hpExp := Block49152.hpExp602431, ht := by decide },
  { original := ⟨49202, by norm_num⟩, p := 602461, hp := Block49152.hp602461, r := 216019, t := 508175, hrt := by decide, hc1 := Block49152.hc1602461, hpExp := Block49152.hpExp602461, ht := by decide },
  { original := ⟨49203, by norm_num⟩, p := 602477, hp := Block49152.hp602477, r := 121782, t := 279902, hrt := by decide, hc1 := Block49152.hc1602477, hpExp := Block49152.hpExp602477, ht := by decide },
  { original := ⟨49204, by norm_num⟩, p := 602479, hp := Block49152.hp602479, r := 455368, t := 222460, hrt := by decide, hc1 := Block49152.hc1602479, hpExp := Block49152.hpExp602479, ht := by decide },
  { original := ⟨49205, by norm_num⟩, p := 602489, hp := Block49152.hp602489, r := 481358, t := 334357, hrt := by decide, hc1 := Block49152.hc1602489, hpExp := Block49152.hpExp602489, ht := by decide },
  { original := ⟨49206, by norm_num⟩, p := 602501, hp := Block49152.hp602501, r := 90252, t := 455390, hrt := by decide, hc1 := Block49152.hc1602501, hpExp := Block49152.hpExp602501, ht := by decide },
  { original := ⟨49207, by norm_num⟩, p := 602521, hp := Block49152.hp602521, r := 295090, t := 366955, hrt := by decide, hc1 := Block49152.hc1602521, hpExp := Block49152.hpExp602521, ht := by decide },
  { original := ⟨49208, by norm_num⟩, p := 602521, hp := Block49152.hp602521, r := 488223, t := 212887, hrt := by decide, hc1 := Block49152.hc1602521, hpExp := Block49152.hpExp602521, ht := by decide },
  { original := ⟨49209, by norm_num⟩, p := 602521, hp := Block49152.hp602521, r := 500634, t := 22679, hrt := by decide, hc1 := Block49152.hc1602521, hpExp := Block49152.hpExp602521, ht := by decide },
  { original := ⟨49210, by norm_num⟩, p := 602543, hp := Block49152.hp602543, r := 122455, t := 47342, hrt := by decide, hc1 := Block49152.hc1602543, hpExp := Block49152.hpExp602543, ht := by decide },
  { original := ⟨49211, by norm_num⟩, p := 602543, hp := Block49152.hp602543, r := 471548, t := 175057, hrt := by decide, hc1 := Block49152.hc1602543, hpExp := Block49152.hpExp602543, ht := by decide },
  { original := ⟨49212, by norm_num⟩, p := 602543, hp := Block49152.hp602543, r := 529028, t := 380144, hrt := by decide, hc1 := Block49152.hc1602543, hpExp := Block49152.hpExp602543, ht := by decide },
  { original := ⟨49213, by norm_num⟩, p := 602551, hp := Block49152.hp602551, r := 43251, t := 14376, hrt := by decide, hc1 := Block49152.hc1602551, hpExp := Block49152.hpExp602551, ht := by decide },
  { original := ⟨49214, by norm_num⟩, p := 602551, hp := Block49152.hp602551, r := 102363, t := 20022, hrt := by decide, hc1 := Block49152.hc1602551, hpExp := Block49152.hpExp602551, ht := by decide },
  { original := ⟨49215, by norm_num⟩, p := 602551, hp := Block49152.hp602551, r := 334295, t := 568153, hrt := by decide, hc1 := Block49152.hc1602551, hpExp := Block49152.hpExp602551, ht := by decide },
  { original := ⟨49216, by norm_num⟩, p := 602597, hp := Block49152.hp602597, r := 472340, t := 295019, hrt := by decide, hc1 := Block49152.hc1602597, hpExp := Block49152.hpExp602597, ht := by decide },
  { original := ⟨49217, by norm_num⟩, p := 602627, hp := Block49152.hp602627, r := 463477, t := 105698, hrt := by decide, hc1 := Block49152.hc1602627, hpExp := Block49152.hpExp602627, ht := by decide },
  { original := ⟨49218, by norm_num⟩, p := 602639, hp := Block49152.hp602639, r := 387872, t := 128198, hrt := by decide, hc1 := Block49152.hc1602639, hpExp := Block49152.hpExp602639, ht := by decide },
  { original := ⟨49219, by norm_num⟩, p := 602639, hp := Block49152.hp602639, r := 389723, t := 141116, hrt := by decide, hc1 := Block49152.hc1602639, hpExp := Block49152.hpExp602639, ht := by decide },
  { original := ⟨49220, by norm_num⟩, p := 602639, hp := Block49152.hp602639, r := 418244, t := 333325, hrt := by decide, hc1 := Block49152.hc1602639, hpExp := Block49152.hpExp602639, ht := by decide },
  { original := ⟨49221, by norm_num⟩, p := 602677, hp := Block49152.hp602677, r := 43231, t := 254286, hrt := by decide, hc1 := Block49152.hc1602677, hpExp := Block49152.hpExp602677, ht := by decide },
  { original := ⟨49222, by norm_num⟩, p := 602677, hp := Block49152.hp602677, r := 296303, t := 448107, hrt := by decide, hc1 := Block49152.hc1602677, hpExp := Block49152.hpExp602677, ht := by decide },
  { original := ⟨49223, by norm_num⟩, p := 602677, hp := Block49152.hp602677, r := 366595, t := 502961, hrt := by decide, hc1 := Block49152.hc1602677, hpExp := Block49152.hpExp602677, ht := by decide },
  { original := ⟨49224, by norm_num⟩, p := 602687, hp := Block49152.hp602687, r := 150876, t := 394949, hrt := by decide, hc1 := Block49152.hc1602687, hpExp := Block49152.hpExp602687, ht := by decide },
  { original := ⟨49225, by norm_num⟩, p := 602689, hp := Block49152.hp602689, r := 306824, t := 146520, hrt := by decide, hc1 := Block49152.hc1602689, hpExp := Block49152.hpExp602689, ht := by decide },
  { original := ⟨49226, by norm_num⟩, p := 602711, hp := Block49152.hp602711, r := 434384, t := 558823, hrt := by decide, hc1 := Block49152.hc1602711, hpExp := Block49152.hpExp602711, ht := by decide },
  { original := ⟨49227, by norm_num⟩, p := 602713, hp := Block49152.hp602713, r := 314166, t := 334406, hrt := by decide, hc1 := Block49152.hc1602713, hpExp := Block49152.hpExp602713, ht := by decide },
  { original := ⟨49228, by norm_num⟩, p := 602717, hp := Block49152.hp602717, r := 371175, t := 132811, hrt := by decide, hc1 := Block49152.hc1602717, hpExp := Block49152.hpExp602717, ht := by decide },
  { original := ⟨49229, by norm_num⟩, p := 602729, hp := Block49152.hp602729, r := 521468, t := 546156, hrt := by decide, hc1 := Block49152.hc1602729, hpExp := Block49152.hpExp602729, ht := by decide },
  { original := ⟨49230, by norm_num⟩, p := 602743, hp := Block49152.hp602743, r := 60934, t := 266153, hrt := by decide, hc1 := Block49152.hc1602743, hpExp := Block49152.hpExp602743, ht := by decide },
  { original := ⟨49231, by norm_num⟩, p := 602743, hp := Block49152.hp602743, r := 78993, t := 237852, hrt := by decide, hc1 := Block49152.hc1602743, hpExp := Block49152.hpExp602743, ht := by decide },
  { original := ⟨49232, by norm_num⟩, p := 602743, hp := Block49152.hp602743, r := 508332, t := 98738, hrt := by decide, hc1 := Block49152.hc1602743, hpExp := Block49152.hpExp602743, ht := by decide },
  { original := ⟨49233, by norm_num⟩, p := 602753, hp := Block49152.hp602753, r := 442369, t := 580786, hrt := by decide, hc1 := Block49152.hc1602753, hpExp := Block49152.hpExp602753, ht := by decide },
  { original := ⟨49234, by norm_num⟩, p := 602759, hp := Block49152.hp602759, r := 356453, t := 362002, hrt := by decide, hc1 := Block49152.hc1602759, hpExp := Block49152.hpExp602759, ht := by decide },
  { original := ⟨49235, by norm_num⟩, p := 602779, hp := Block49152.hp602779, r := 263412, t := 387505, hrt := by decide, hc1 := Block49152.hc1602779, hpExp := Block49152.hpExp602779, ht := by decide },
  { original := ⟨49236, by norm_num⟩, p := 602821, hp := Block49152.hp602821, r := 125593, t := 255338, hrt := by decide, hc1 := Block49152.hc1602821, hpExp := Block49152.hpExp602821, ht := by decide },
  { original := ⟨49237, by norm_num⟩, p := 602831, hp := Block49152.hp602831, r := 166161, t := 369149, hrt := by decide, hc1 := Block49152.hc1602831, hpExp := Block49152.hpExp602831, ht := by decide },
  { original := ⟨49238, by norm_num⟩, p := 602867, hp := Block49152.hp602867, r := 35845, t := 479675, hrt := by decide, hc1 := Block49152.hc1602867, hpExp := Block49152.hpExp602867, ht := by decide },
  { original := ⟨49239, by norm_num⟩, p := 602887, hp := Block49152.hp602887, r := 257872, t := 247536, hrt := by decide, hc1 := Block49152.hc1602887, hpExp := Block49152.hpExp602887, ht := by decide },
  { original := ⟨49240, by norm_num⟩, p := 602891, hp := Block49152.hp602891, r := 296934, t := 373470, hrt := by decide, hc1 := Block49152.hc1602891, hpExp := Block49152.hpExp602891, ht := by decide },
  { original := ⟨49241, by norm_num⟩, p := 602909, hp := Block49152.hp602909, r := 555953, t := 318762, hrt := by decide, hc1 := Block49152.hc1602909, hpExp := Block49152.hpExp602909, ht := by decide },
  { original := ⟨49242, by norm_num⟩, p := 602929, hp := Block49152.hp602929, r := 454735, t := 494359, hrt := by decide, hc1 := Block49152.hc1602929, hpExp := Block49152.hpExp602929, ht := by decide },
  { original := ⟨49243, by norm_num⟩, p := 602951, hp := Block49152.hp602951, r := 328533, t := 77967, hrt := by decide, hc1 := Block49152.hc1602951, hpExp := Block49152.hpExp602951, ht := by decide },
  { original := ⟨49244, by norm_num⟩, p := 602971, hp := Block49152.hp602971, r := 535321, t := 431255, hrt := by decide, hc1 := Block49152.hc1602971, hpExp := Block49152.hpExp602971, ht := by decide },
  { original := ⟨49245, by norm_num⟩, p := 602983, hp := Block49152.hp602983, r := 201241, t := 504655, hrt := by decide, hc1 := Block49152.hc1602983, hpExp := Block49152.hpExp602983, ht := by decide },
  { original := ⟨49246, by norm_num⟩, p := 603011, hp := Block49152.hp603011, r := 149953, t := 552951, hrt := by decide, hc1 := Block49152.hc1603011, hpExp := Block49152.hpExp603011, ht := by decide },
  { original := ⟨49247, by norm_num⟩, p := 603013, hp := Block49152.hp603013, r := 122830, t := 169139, hrt := by decide, hc1 := Block49152.hc1603013, hpExp := Block49152.hpExp603013, ht := by decide },
  { original := ⟨49248, by norm_num⟩, p := 603077, hp := Block49152.hp603077, r := 505299, t := 476128, hrt := by decide, hc1 := Block49152.hc1603077, hpExp := Block49152.hpExp603077, ht := by decide },
  { original := ⟨49249, by norm_num⟩, p := 603077, hp := Block49152.hp603077, r := 523915, t := 535516, hrt := by decide, hc1 := Block49152.hc1603077, hpExp := Block49152.hpExp603077, ht := by decide },
  { original := ⟨49250, by norm_num⟩, p := 603077, hp := Block49152.hp603077, r := 566339, t := 194510, hrt := by decide, hc1 := Block49152.hc1603077, hpExp := Block49152.hpExp603077, ht := by decide },
  { original := ⟨49251, by norm_num⟩, p := 603101, hp := Block49152.hp603101, r := 16472, t := 379461, hrt := by decide, hc1 := Block49152.hc1603101, hpExp := Block49152.hpExp603101, ht := by decide },
  { original := ⟨49252, by norm_num⟩, p := 603101, hp := Block49152.hp603101, r := 253503, t := 200362, hrt := by decide, hc1 := Block49152.hc1603101, hpExp := Block49152.hpExp603101, ht := by decide },
  { original := ⟨49253, by norm_num⟩, p := 603101, hp := Block49152.hp603101, r := 363293, t := 23278, hrt := by decide, hc1 := Block49152.hc1603101, hpExp := Block49152.hpExp603101, ht := by decide },
  { original := ⟨49254, by norm_num⟩, p := 603103, hp := Block49152.hp603103, r := 141491, t := 530481, hrt := by decide, hc1 := Block49152.hc1603103, hpExp := Block49152.hpExp603103, ht := by decide },
  { original := ⟨49255, by norm_num⟩, p := 603131, hp := Block49152.hp603131, r := 104301, t := 263261, hrt := by decide, hc1 := Block49152.hc1603131, hpExp := Block49152.hpExp603131, ht := by decide },
  { original := ⟨49256, by norm_num⟩, p := 603149, hp := Block49152.hp603149, r := 21254, t := 101456, hrt := by decide, hc1 := Block49152.hc1603149, hpExp := Block49152.hpExp603149, ht := by decide },
  { original := ⟨49257, by norm_num⟩, p := 603173, hp := Block49152.hp603173, r := 250935, t := 508129, hrt := by decide, hc1 := Block49152.hc1603173, hpExp := Block49152.hpExp603173, ht := by decide },
  { original := ⟨49258, by norm_num⟩, p := 603191, hp := Block49152.hp603191, r := 159497, t := 331937, hrt := by decide, hc1 := Block49152.hc1603191, hpExp := Block49152.hpExp603191, ht := by decide },
  { original := ⟨49259, by norm_num⟩, p := 603203, hp := Block49152.hp603203, r := 361920, t := 500052, hrt := by decide, hc1 := Block49152.hc1603203, hpExp := Block49152.hpExp603203, ht := by decide },
  { original := ⟨49260, by norm_num⟩, p := 603209, hp := Block49152.hp603209, r := 208661, t := 30770, hrt := by decide, hc1 := Block49152.hc1603209, hpExp := Block49152.hpExp603209, ht := by decide },
  { original := ⟨49261, by norm_num⟩, p := 603209, hp := Block49152.hp603209, r := 511031, t := 468118, hrt := by decide, hc1 := Block49152.hc1603209, hpExp := Block49152.hpExp603209, ht := by decide },
  { original := ⟨49262, by norm_num⟩, p := 603209, hp := Block49152.hp603209, r := 546138, t := 104321, hrt := by decide, hc1 := Block49152.hc1603209, hpExp := Block49152.hpExp603209, ht := by decide },
  { original := ⟨49263, by norm_num⟩, p := 603217, hp := Block49152.hp603217, r := 358235, t := 38101, hrt := by decide, hc1 := Block49152.hc1603217, hpExp := Block49152.hpExp603217, ht := by decide },
  { original := ⟨49264, by norm_num⟩, p := 603227, hp := Block49152.hp603227, r := 52819, t := 135698, hrt := by decide, hc1 := Block49152.hc1603227, hpExp := Block49152.hpExp603227, ht := by decide },
  { original := ⟨49265, by norm_num⟩, p := 603227, hp := Block49152.hp603227, r := 153378, t := 350016, hrt := by decide, hc1 := Block49152.hc1603227, hpExp := Block49152.hpExp603227, ht := by decide },
  { original := ⟨49266, by norm_num⟩, p := 603227, hp := Block49152.hp603227, r := 286894, t := 117513, hrt := by decide, hc1 := Block49152.hc1603227, hpExp := Block49152.hpExp603227, ht := by decide },
  { original := ⟨49267, by norm_num⟩, p := 603257, hp := Block49152.hp603257, r := 435049, t := 427038, hrt := by decide, hc1 := Block49152.hc1603257, hpExp := Block49152.hpExp603257, ht := by decide },
  { original := ⟨49268, by norm_num⟩, p := 603283, hp := Block49152.hp603283, r := 65286, t := 442281, hrt := by decide, hc1 := Block49152.hc1603283, hpExp := Block49152.hpExp603283, ht := by decide },
  { original := ⟨49269, by norm_num⟩, p := 603319, hp := Block49152.hp603319, r := 392296, t := 322092, hrt := by decide, hc1 := Block49152.hc1603319, hpExp := Block49152.hpExp603319, ht := by decide },
  { original := ⟨49270, by norm_num⟩, p := 603349, hp := Block49152.hp603349, r := 593495, t := 195162, hrt := by decide, hc1 := Block49152.hc1603349, hpExp := Block49152.hpExp603349, ht := by decide },
  { original := ⟨49271, by norm_num⟩, p := 603389, hp := Block49152.hp603389, r := 63125, t := 102859, hrt := by decide, hc1 := Block49152.hc1603389, hpExp := Block49152.hpExp603389, ht := by decide },
  { original := ⟨49272, by norm_num⟩, p := 603389, hp := Block49152.hp603389, r := 340861, t := 449665, hrt := by decide, hc1 := Block49152.hc1603389, hpExp := Block49152.hpExp603389, ht := by decide },
  { original := ⟨49273, by norm_num⟩, p := 603389, hp := Block49152.hp603389, r := 569127, t := 50865, hrt := by decide, hc1 := Block49152.hc1603389, hpExp := Block49152.hpExp603389, ht := by decide },
  { original := ⟨49274, by norm_num⟩, p := 603401, hp := Block49152.hp603401, r := 272577, t := 220001, hrt := by decide, hc1 := Block49152.hc1603401, hpExp := Block49152.hpExp603401, ht := by decide },
  { original := ⟨49275, by norm_num⟩, p := 603401, hp := Block49152.hp603401, r := 384052, t := 538508, hrt := by decide, hc1 := Block49152.hc1603401, hpExp := Block49152.hpExp603401, ht := by decide },
  { original := ⟨49276, by norm_num⟩, p := 603401, hp := Block49152.hp603401, r := 580253, t := 448293, hrt := by decide, hc1 := Block49152.hc1603401, hpExp := Block49152.hpExp603401, ht := by decide },
  { original := ⟨49277, by norm_num⟩, p := 603443, hp := Block49152.hp603443, r := 374574, t := 540206, hrt := by decide, hc1 := Block49152.hc1603443, hpExp := Block49152.hpExp603443, ht := by decide },
  { original := ⟨49278, by norm_num⟩, p := 603457, hp := Block49152.hp603457, r := 409758, t := 441600, hrt := by decide, hc1 := Block49152.hc1603457, hpExp := Block49152.hpExp603457, ht := by decide },
  { original := ⟨49279, by norm_num⟩, p := 603467, hp := Block49152.hp603467, r := 383742, t := 235124, hrt := by decide, hc1 := Block49152.hc1603467, hpExp := Block49152.hpExp603467, ht := by decide },
  { original := ⟨49280, by norm_num⟩, p := 603503, hp := Block49152.hp603503, r := 137511, t := 313081, hrt := by decide, hc1 := Block49152.hc1603503, hpExp := Block49152.hpExp603503, ht := by decide },
  { original := ⟨49281, by norm_num⟩, p := 603503, hp := Block49152.hp603503, r := 175014, t := 52556, hrt := by decide, hc1 := Block49152.hc1603503, hpExp := Block49152.hpExp603503, ht := by decide },
  { original := ⟨49282, by norm_num⟩, p := 603503, hp := Block49152.hp603503, r := 374914, t := 237866, hrt := by decide, hc1 := Block49152.hc1603503, hpExp := Block49152.hpExp603503, ht := by decide },
  { original := ⟨49283, by norm_num⟩, p := 603521, hp := Block49152.hp603521, r := 308937, t := 525375, hrt := by decide, hc1 := Block49152.hc1603521, hpExp := Block49152.hpExp603521, ht := by decide },
  { original := ⟨49284, by norm_num⟩, p := 603521, hp := Block49152.hp603521, r := 420952, t := 320459, hrt := by decide, hc1 := Block49152.hc1603521, hpExp := Block49152.hpExp603521, ht := by decide },
  { original := ⟨49285, by norm_num⟩, p := 603521, hp := Block49152.hp603521, r := 465766, t := 361208, hrt := by decide, hc1 := Block49152.hc1603521, hpExp := Block49152.hpExp603521, ht := by decide },
  { original := ⟨49286, by norm_num⟩, p := 603523, hp := Block49152.hp603523, r := 9722, t := 513766, hrt := by decide, hc1 := Block49152.hc1603523, hpExp := Block49152.hpExp603523, ht := by decide },
  { original := ⟨49287, by norm_num⟩, p := 603529, hp := Block49152.hp603529, r := 228412, t := 389272, hrt := by decide, hc1 := Block49152.hc1603529, hpExp := Block49152.hpExp603529, ht := by decide },
  { original := ⟨49288, by norm_num⟩, p := 603529, hp := Block49152.hp603529, r := 280096, t := 562679, hrt := by decide, hc1 := Block49152.hc1603529, hpExp := Block49152.hpExp603529, ht := by decide },
  { original := ⟨49289, by norm_num⟩, p := 603529, hp := Block49152.hp603529, r := 302018, t := 255107, hrt := by decide, hc1 := Block49152.hc1603529, hpExp := Block49152.hpExp603529, ht := by decide },
  { original := ⟨49290, by norm_num⟩, p := 603541, hp := Block49152.hp603541, r := 343594, t := 128294, hrt := by decide, hc1 := Block49152.hc1603541, hpExp := Block49152.hpExp603541, ht := by decide },
  { original := ⟨49291, by norm_num⟩, p := 603553, hp := Block49152.hp603553, r := 422704, t := 407521, hrt := by decide, hc1 := Block49152.hc1603553, hpExp := Block49152.hpExp603553, ht := by decide },
  { original := ⟨49292, by norm_num⟩, p := 603557, hp := Block49152.hp603557, r := 197796, t := 570699, hrt := by decide, hc1 := Block49152.hc1603557, hpExp := Block49152.hpExp603557, ht := by decide },
  { original := ⟨49293, by norm_num⟩, p := 603557, hp := Block49152.hp603557, r := 298914, t := 585380, hrt := by decide, hc1 := Block49152.hc1603557, hpExp := Block49152.hpExp603557, ht := by decide },
  { original := ⟨49294, by norm_num⟩, p := 603557, hp := Block49152.hp603557, r := 330716, t := 51035, hrt := by decide, hc1 := Block49152.hc1603557, hpExp := Block49152.hpExp603557, ht := by decide },
  { original := ⟨49295, by norm_num⟩, p := 603607, hp := Block49152.hp603607, r := 487354, t := 527605, hrt := by decide, hc1 := Block49152.hc1603607, hpExp := Block49152.hpExp603607, ht := by decide },
  { original := ⟨49296, by norm_num⟩, p := 603623, hp := Block49152.hp603623, r := 128624, t := 128868, hrt := by decide, hc1 := Block49152.hc1603623, hpExp := Block49152.hpExp603623, ht := by decide },
  { original := ⟨49297, by norm_num⟩, p := 603623, hp := Block49152.hp603623, r := 222878, t := 322825, hrt := by decide, hc1 := Block49152.hc1603623, hpExp := Block49152.hpExp603623, ht := by decide },
  { original := ⟨49298, by norm_num⟩, p := 603623, hp := Block49152.hp603623, r := 330668, t := 151930, hrt := by decide, hc1 := Block49152.hc1603623, hpExp := Block49152.hpExp603623, ht := by decide },
  { original := ⟨49299, by norm_num⟩, p := 603679, hp := Block49152.hp603679, r := 220869, t := 205360, hrt := by decide, hc1 := Block49152.hc1603679, hpExp := Block49152.hpExp603679, ht := by decide },
  { original := ⟨49300, by norm_num⟩, p := 603689, hp := Block49152.hp603689, r := 74079, t := 244147, hrt := by decide, hc1 := Block49152.hc1603689, hpExp := Block49152.hpExp603689, ht := by decide },
  { original := ⟨49301, by norm_num⟩, p := 603731, hp := Block49152.hp603731, r := 235719, t := 220204, hrt := by decide, hc1 := Block49152.hc1603731, hpExp := Block49152.hpExp603731, ht := by decide },
  { original := ⟨49302, by norm_num⟩, p := 603739, hp := Block49152.hp603739, r := 24531, t := 77832, hrt := by decide, hc1 := Block49152.hc1603739, hpExp := Block49152.hpExp603739, ht := by decide },
  { original := ⟨49303, by norm_num⟩, p := 603739, hp := Block49152.hp603739, r := 566417, t := 360446, hrt := by decide, hc1 := Block49152.hc1603739, hpExp := Block49152.hpExp603739, ht := by decide },
  { original := ⟨49304, by norm_num⟩, p := 603739, hp := Block49152.hp603739, r := 582621, t := 165461, hrt := by decide, hc1 := Block49152.hc1603739, hpExp := Block49152.hpExp603739, ht := by decide },
  { original := ⟨49305, by norm_num⟩, p := 603761, hp := Block49152.hp603761, r := 286120, t := 511202, hrt := by decide, hc1 := Block49152.hc1603761, hpExp := Block49152.hpExp603761, ht := by decide },
  { original := ⟨49306, by norm_num⟩, p := 603761, hp := Block49152.hp603761, r := 488151, t := 93579, hrt := by decide, hc1 := Block49152.hc1603761, hpExp := Block49152.hpExp603761, ht := by decide },
  { original := ⟨49307, by norm_num⟩, p := 603761, hp := Block49152.hp603761, r := 534503, t := 602741, hrt := by decide, hc1 := Block49152.hc1603761, hpExp := Block49152.hpExp603761, ht := by decide },
  { original := ⟨49308, by norm_num⟩, p := 603769, hp := Block49152.hp603769, r := 126315, t := 554700, hrt := by decide, hc1 := Block49152.hc1603769, hpExp := Block49152.hpExp603769, ht := by decide },
  { original := ⟨49309, by norm_num⟩, p := 603781, hp := Block49152.hp603781, r := 427758, t := 100875, hrt := by decide, hc1 := Block49152.hc1603781, hpExp := Block49152.hpExp603781, ht := by decide },
  { original := ⟨49310, by norm_num⟩, p := 603793, hp := Block49152.hp603793, r := 521025, t := 185919, hrt := by decide, hc1 := Block49152.hc1603793, hpExp := Block49152.hpExp603793, ht := by decide },
  { original := ⟨49311, by norm_num⟩, p := 603817, hp := Block49152.hp603817, r := 391359, t := 19546, hrt := by decide, hc1 := Block49152.hc1603817, hpExp := Block49152.hpExp603817, ht := by decide },
  { original := ⟨49312, by norm_num⟩, p := 603833, hp := Block49152.hp603833, r := 349821, t := 413988, hrt := by decide, hc1 := Block49152.hc1603833, hpExp := Block49152.hpExp603833, ht := by decide },
  { original := ⟨49313, by norm_num⟩, p := 603847, hp := Block49152.hp603847, r := 35940, t := 72496, hrt := by decide, hc1 := Block49152.hc1603847, hpExp := Block49152.hpExp603847, ht := by decide },
  { original := ⟨49314, by norm_num⟩, p := 603847, hp := Block49152.hp603847, r := 235807, t := 238010, hrt := by decide, hc1 := Block49152.hc1603847, hpExp := Block49152.hpExp603847, ht := by decide },
  { original := ⟨49315, by norm_num⟩, p := 603847, hp := Block49152.hp603847, r := 420729, t := 293341, hrt := by decide, hc1 := Block49152.hc1603847, hpExp := Block49152.hpExp603847, ht := by decide },
  { original := ⟨49316, by norm_num⟩, p := 603893, hp := Block49152.hp603893, r := 17901, t := 152272, hrt := by decide, hc1 := Block49152.hc1603893, hpExp := Block49152.hpExp603893, ht := by decide },
  { original := ⟨49317, by norm_num⟩, p := 603893, hp := Block49152.hp603893, r := 298135, t := 549238, hrt := by decide, hc1 := Block49152.hc1603893, hpExp := Block49152.hpExp603893, ht := by decide },
  { original := ⟨49318, by norm_num⟩, p := 603893, hp := Block49152.hp603893, r := 372406, t := 506276, hrt := by decide, hc1 := Block49152.hc1603893, hpExp := Block49152.hpExp603893, ht := by decide },
  { original := ⟨49319, by norm_num⟩, p := 603899, hp := Block49152.hp603899, r := 151027, t := 186889, hrt := by decide, hc1 := Block49152.hc1603899, hpExp := Block49152.hpExp603899, ht := by decide },
  { original := ⟨49320, by norm_num⟩, p := 603917, hp := Block49152.hp603917, r := 479460, t := 518124, hrt := by decide, hc1 := Block49152.hc1603917, hpExp := Block49152.hpExp603917, ht := by decide },
  { original := ⟨49321, by norm_num⟩, p := 603919, hp := Block49152.hp603919, r := 33387, t := 546083, hrt := by decide, hc1 := Block49152.hc1603919, hpExp := Block49152.hpExp603919, ht := by decide },
  { original := ⟨49322, by norm_num⟩, p := 603919, hp := Block49152.hp603919, r := 311208, t := 464069, hrt := by decide, hc1 := Block49152.hc1603919, hpExp := Block49152.hpExp603919, ht := by decide },
  { original := ⟨49323, by norm_num⟩, p := 603919, hp := Block49152.hp603919, r := 334869, t := 197686, hrt := by decide, hc1 := Block49152.hc1603919, hpExp := Block49152.hpExp603919, ht := by decide },
  { original := ⟨49324, by norm_num⟩, p := 603937, hp := Block49152.hp603937, r := 239769, t := 251644, hrt := by decide, hc1 := Block49152.hc1603937, hpExp := Block49152.hpExp603937, ht := by decide },
  { original := ⟨49325, by norm_num⟩, p := 603947, hp := Block49152.hp603947, r := 135576, t := 336184, hrt := by decide, hc1 := Block49152.hc1603947, hpExp := Block49152.hpExp603947, ht := by decide },
  { original := ⟨49326, by norm_num⟩, p := 603949, hp := Block49152.hp603949, r := 261120, t := 470851, hrt := by decide, hc1 := Block49152.hc1603949, hpExp := Block49152.hpExp603949, ht := by decide },
  { original := ⟨49327, by norm_num⟩, p := 603989, hp := Block49152.hp603989, r := 177555, t := 304182, hrt := by decide, hc1 := Block49152.hc1603989, hpExp := Block49152.hpExp603989, ht := by decide },
  { original := ⟨49328, by norm_num⟩, p := 603989, hp := Block49152.hp603989, r := 252032, t := 184895, hrt := by decide, hc1 := Block49152.hc1603989, hpExp := Block49152.hpExp603989, ht := by decide },
  { original := ⟨49329, by norm_num⟩, p := 603989, hp := Block49152.hp603989, r := 437170, t := 114912, hrt := by decide, hc1 := Block49152.hc1603989, hpExp := Block49152.hpExp603989, ht := by decide },
  { original := ⟨49330, by norm_num⟩, p := 604007, hp := Block49152.hp604007, r := 94158, t := 436256, hrt := by decide, hc1 := Block49152.hc1604007, hpExp := Block49152.hpExp604007, ht := by decide },
  { original := ⟨49331, by norm_num⟩, p := 604007, hp := Block49152.hp604007, r := 269614, t := 545730, hrt := by decide, hc1 := Block49152.hc1604007, hpExp := Block49152.hpExp604007, ht := by decide },
  { original := ⟨49332, by norm_num⟩, p := 604007, hp := Block49152.hp604007, r := 585123, t := 226028, hrt := by decide, hc1 := Block49152.hc1604007, hpExp := Block49152.hpExp604007, ht := by decide },
  { original := ⟨49333, by norm_num⟩, p := 604013, hp := Block49152.hp604013, r := 81689, t := 41707, hrt := by decide, hc1 := Block49152.hc1604013, hpExp := Block49152.hpExp604013, ht := by decide },
  { original := ⟨49334, by norm_num⟩, p := 604031, hp := Block49152.hp604031, r := 18174, t := 443070, hrt := by decide, hc1 := Block49152.hc1604031, hpExp := Block49152.hpExp604031, ht := by decide },
  { original := ⟨49335, by norm_num⟩, p := 604063, hp := Block49152.hp604063, r := 129447, t := 304315, hrt := by decide, hc1 := Block49152.hc1604063, hpExp := Block49152.hpExp604063, ht := by decide },
  { original := ⟨49336, by norm_num⟩, p := 604171, hp := Block49152.hp604171, r := 222614, t := 432597, hrt := by decide, hc1 := Block49152.hc1604171, hpExp := Block49152.hpExp604171, ht := by decide },
  { original := ⟨49337, by norm_num⟩, p := 604237, hp := Block49152.hp604237, r := 558380, t := 427397, hrt := by decide, hc1 := Block49152.hc1604237, hpExp := Block49152.hpExp604237, ht := by decide },
  { original := ⟨49338, by norm_num⟩, p := 604243, hp := Block49152.hp604243, r := 37354, t := 99776, hrt := by decide, hc1 := Block49152.hc1604243, hpExp := Block49152.hpExp604243, ht := by decide },
  { original := ⟨49339, by norm_num⟩, p := 604249, hp := Block49152.hp604249, r := 570627, t := 145232, hrt := by decide, hc1 := Block49152.hc1604249, hpExp := Block49152.hpExp604249, ht := by decide },
  { original := ⟨49340, by norm_num⟩, p := 604259, hp := Block49152.hp604259, r := 122241, t := 518451, hrt := by decide, hc1 := Block49152.hc1604259, hpExp := Block49152.hpExp604259, ht := by decide },
  { original := ⟨49341, by norm_num⟩, p := 604277, hp := Block49152.hp604277, r := 532694, t := 155425, hrt := by decide, hc1 := Block49152.hc1604277, hpExp := Block49152.hpExp604277, ht := by decide },
  { original := ⟨49342, by norm_num⟩, p := 604291, hp := Block49152.hp604291, r := 276175, t := 212044, hrt := by decide, hc1 := Block49152.hc1604291, hpExp := Block49152.hpExp604291, ht := by decide },
  { original := ⟨49343, by norm_num⟩, p := 604309, hp := Block49152.hp604309, r := 459646, t := 278599, hrt := by decide, hc1 := Block49152.hc1604309, hpExp := Block49152.hpExp604309, ht := by decide },
  { original := ⟨49344, by norm_num⟩, p := 604313, hp := Block49152.hp604313, r := 118749, t := 426369, hrt := by decide, hc1 := Block49152.hc1604313, hpExp := Block49152.hpExp604313, ht := by decide },
  { original := ⟨49345, by norm_num⟩, p := 604343, hp := Block49152.hp604343, r := 285900, t := 208415, hrt := by decide, hc1 := Block49152.hc1604343, hpExp := Block49152.hpExp604343, ht := by decide },
  { original := ⟨49346, by norm_num⟩, p := 604349, hp := Block49152.hp604349, r := 195010, t := 30931, hrt := by decide, hc1 := Block49152.hc1604349, hpExp := Block49152.hpExp604349, ht := by decide },
  { original := ⟨49347, by norm_num⟩, p := 604369, hp := Block49152.hp604369, r := 88742, t := 112041, hrt := by decide, hc1 := Block49152.hc1604369, hpExp := Block49152.hpExp604369, ht := by decide },
  { original := ⟨49348, by norm_num⟩, p := 604397, hp := Block49152.hp604397, r := 128711, t := 547387, hrt := by decide, hc1 := Block49152.hc1604397, hpExp := Block49152.hpExp604397, ht := by decide },
  { original := ⟨49349, by norm_num⟩, p := 604411, hp := Block49152.hp604411, r := 155478, t := 234124, hrt := by decide, hc1 := Block49152.hc1604411, hpExp := Block49152.hpExp604411, ht := by decide },
  { original := ⟨49350, by norm_num⟩, p := 604433, hp := Block49152.hp604433, r := 39484, t := 429194, hrt := by decide, hc1 := Block49152.hc1604433, hpExp := Block49152.hpExp604433, ht := by decide },
  { original := ⟨49351, by norm_num⟩, p := 604433, hp := Block49152.hp604433, r := 77433, t := 245117, hrt := by decide, hc1 := Block49152.hc1604433, hpExp := Block49152.hpExp604433, ht := by decide },
  { original := ⟨49352, by norm_num⟩, p := 604433, hp := Block49152.hp604433, r := 536537, t := 534555, hrt := by decide, hc1 := Block49152.hc1604433, hpExp := Block49152.hpExp604433, ht := by decide },
  { original := ⟨49353, by norm_num⟩, p := 604441, hp := Block49152.hp604441, r := 118403, t := 6330, hrt := by decide, hc1 := Block49152.hc1604441, hpExp := Block49152.hpExp604441, ht := by decide },
  { original := ⟨49354, by norm_num⟩, p := 604477, hp := Block49152.hp604477, r := 435775, t := 341261, hrt := by decide, hc1 := Block49152.hc1604477, hpExp := Block49152.hpExp604477, ht := by decide },
  { original := ⟨49355, by norm_num⟩, p := 604481, hp := Block49152.hp604481, r := 492798, t := 100112, hrt := by decide, hc1 := Block49152.hc1604481, hpExp := Block49152.hpExp604481, ht := by decide },
  { original := ⟨49356, by norm_num⟩, p := 604517, hp := Block49152.hp604517, r := 506807, t := 35071, hrt := by decide, hc1 := Block49152.hc1604517, hpExp := Block49152.hpExp604517, ht := by decide },
  { original := ⟨49357, by norm_num⟩, p := 604579, hp := Block49152.hp604579, r := 528385, t := 335886, hrt := by decide, hc1 := Block49152.hc1604579, hpExp := Block49152.hpExp604579, ht := by decide },
  { original := ⟨49358, by norm_num⟩, p := 604589, hp := Block49152.hp604589, r := 176044, t := 133901, hrt := by decide, hc1 := Block49152.hc1604589, hpExp := Block49152.hpExp604589, ht := by decide },
  { original := ⟨49359, by norm_num⟩, p := 604589, hp := Block49152.hp604589, r := 434393, t := 425035, hrt := by decide, hc1 := Block49152.hc1604589, hpExp := Block49152.hpExp604589, ht := by decide },
  { original := ⟨49360, by norm_num⟩, p := 604589, hp := Block49152.hp604589, r := 578682, t := 45653, hrt := by decide, hc1 := Block49152.hc1604589, hpExp := Block49152.hpExp604589, ht := by decide },
  { original := ⟨49361, by norm_num⟩, p := 604609, hp := Block49152.hp604609, r := 579629, t := 332911, hrt := by decide, hc1 := Block49152.hc1604609, hpExp := Block49152.hpExp604609, ht := by decide },
  { original := ⟨49362, by norm_num⟩, p := 604613, hp := Block49152.hp604613, r := 517582, t := 542768, hrt := by decide, hc1 := Block49152.hc1604613, hpExp := Block49152.hpExp604613, ht := by decide },
  { original := ⟨49363, by norm_num⟩, p := 604649, hp := Block49152.hp604649, r := 516910, t := 53007, hrt := by decide, hc1 := Block49152.hc1604649, hpExp := Block49152.hpExp604649, ht := by decide },
  { original := ⟨49364, by norm_num⟩, p := 604651, hp := Block49152.hp604651, r := 522833, t := 77279, hrt := by decide, hc1 := Block49152.hc1604651, hpExp := Block49152.hpExp604651, ht := by decide },
  { original := ⟨49365, by norm_num⟩, p := 604699, hp := Block49152.hp604699, r := 360261, t := 212030, hrt := by decide, hc1 := Block49152.hc1604699, hpExp := Block49152.hpExp604699, ht := by decide },
  { original := ⟨49366, by norm_num⟩, p := 604711, hp := Block49152.hp604711, r := 260217, t := 467654, hrt := by decide, hc1 := Block49152.hc1604711, hpExp := Block49152.hpExp604711, ht := by decide },
  { original := ⟨49367, by norm_num⟩, p := 604727, hp := Block49152.hp604727, r := 29677, t := 85510, hrt := by decide, hc1 := Block49152.hc1604727, hpExp := Block49152.hpExp604727, ht := by decide },
  { original := ⟨49368, by norm_num⟩, p := 604729, hp := Block49152.hp604729, r := 364745, t := 129085, hrt := by decide, hc1 := Block49152.hc1604729, hpExp := Block49152.hpExp604729, ht := by decide },
  { original := ⟨49369, by norm_num⟩, p := 604733, hp := Block49152.hp604733, r := 362542, t := 554947, hrt := by decide, hc1 := Block49152.hc1604733, hpExp := Block49152.hpExp604733, ht := by decide },
  { original := ⟨49370, by norm_num⟩, p := 604753, hp := Block49152.hp604753, r := 166493, t := 192623, hrt := by decide, hc1 := Block49152.hc1604753, hpExp := Block49152.hpExp604753, ht := by decide },
  { original := ⟨49371, by norm_num⟩, p := 604753, hp := Block49152.hp604753, r := 220569, t := 457623, hrt := by decide, hc1 := Block49152.hc1604753, hpExp := Block49152.hpExp604753, ht := by decide },
  { original := ⟨49372, by norm_num⟩, p := 604753, hp := Block49152.hp604753, r := 600044, t := 559260, hrt := by decide, hc1 := Block49152.hc1604753, hpExp := Block49152.hpExp604753, ht := by decide },
  { original := ⟨49373, by norm_num⟩, p := 604759, hp := Block49152.hp604759, r := 72300, t := 591036, hrt := by decide, hc1 := Block49152.hc1604759, hpExp := Block49152.hpExp604759, ht := by decide },
  { original := ⟨49374, by norm_num⟩, p := 604781, hp := Block49152.hp604781, r := 571603, t := 370318, hrt := by decide, hc1 := Block49152.hc1604781, hpExp := Block49152.hpExp604781, ht := by decide },
  { original := ⟨49375, by norm_num⟩, p := 604811, hp := Block49152.hp604811, r := 326872, t := 71956, hrt := by decide, hc1 := Block49152.hc1604811, hpExp := Block49152.hpExp604811, ht := by decide },
  { original := ⟨49376, by norm_num⟩, p := 604819, hp := Block49152.hp604819, r := 33225, t := 438070, hrt := by decide, hc1 := Block49152.hc1604819, hpExp := Block49152.hpExp604819, ht := by decide },
  { original := ⟨49377, by norm_num⟩, p := 604823, hp := Block49152.hp604823, r := 431738, t := 449925, hrt := by decide, hc1 := Block49152.hc1604823, hpExp := Block49152.hpExp604823, ht := by decide },
  { original := ⟨49378, by norm_num⟩, p := 604823, hp := Block49152.hp604823, r := 456790, t := 531176, hrt := by decide, hc1 := Block49152.hc1604823, hpExp := Block49152.hpExp604823, ht := by decide },
  { original := ⟨49379, by norm_num⟩, p := 604823, hp := Block49152.hp604823, r := 511152, t := 228545, hrt := by decide, hc1 := Block49152.hc1604823, hpExp := Block49152.hpExp604823, ht := by decide },
  { original := ⟨49380, by norm_num⟩, p := 604829, hp := Block49152.hp604829, r := 347086, t := 602642, hrt := by decide, hc1 := Block49152.hc1604829, hpExp := Block49152.hpExp604829, ht := by decide },
  { original := ⟨49381, by norm_num⟩, p := 604829, hp := Block49152.hp604829, r := 587959, t := 288237, hrt := by decide, hc1 := Block49152.hc1604829, hpExp := Block49152.hpExp604829, ht := by decide },
  { original := ⟨49382, by norm_num⟩, p := 604829, hp := Block49152.hp604829, r := 592885, t := 318779, hrt := by decide, hc1 := Block49152.hc1604829, hpExp := Block49152.hpExp604829, ht := by decide },
  { original := ⟨49383, by norm_num⟩, p := 604837, hp := Block49152.hp604837, r := 277244, t := 165880, hrt := by decide, hc1 := Block49152.hc1604837, hpExp := Block49152.hpExp604837, ht := by decide },
  { original := ⟨49384, by norm_num⟩, p := 604861, hp := Block49152.hp604861, r := 404570, t := 57593, hrt := by decide, hc1 := Block49152.hc1604861, hpExp := Block49152.hpExp604861, ht := by decide },
  { original := ⟨49385, by norm_num⟩, p := 604867, hp := Block49152.hp604867, r := 53307, t := 226359, hrt := by decide, hc1 := Block49152.hc1604867, hpExp := Block49152.hpExp604867, ht := by decide },
  { original := ⟨49386, by norm_num⟩, p := 604867, hp := Block49152.hp604867, r := 98964, t := 551464, hrt := by decide, hc1 := Block49152.hc1604867, hpExp := Block49152.hpExp604867, ht := by decide },
  { original := ⟨49387, by norm_num⟩, p := 604867, hp := Block49152.hp604867, r := 118702, t := 431911, hrt := by decide, hc1 := Block49152.hc1604867, hpExp := Block49152.hpExp604867, ht := by decide },
  { original := ⟨49388, by norm_num⟩, p := 604883, hp := Block49152.hp604883, r := 397960, t := 594012, hrt := by decide, hc1 := Block49152.hc1604883, hpExp := Block49152.hpExp604883, ht := by decide },
  { original := ⟨49389, by norm_num⟩, p := 604907, hp := Block49152.hp604907, r := 578087, t := 278072, hrt := by decide, hc1 := Block49152.hc1604907, hpExp := Block49152.hpExp604907, ht := by decide },
  { original := ⟨49390, by norm_num⟩, p := 604931, hp := Block49152.hp604931, r := 40463, t := 579723, hrt := by decide, hc1 := Block49152.hc1604931, hpExp := Block49152.hpExp604931, ht := by decide },
  { original := ⟨49391, by norm_num⟩, p := 604931, hp := Block49152.hp604931, r := 92677, t := 80746, hrt := by decide, hc1 := Block49152.hc1604931, hpExp := Block49152.hpExp604931, ht := by decide },
  { original := ⟨49392, by norm_num⟩, p := 604931, hp := Block49152.hp604931, r := 94577, t := 549393, hrt := by decide, hc1 := Block49152.hc1604931, hpExp := Block49152.hpExp604931, ht := by decide },
  { original := ⟨49393, by norm_num⟩, p := 604939, hp := Block49152.hp604939, r := 339475, t := 418089, hrt := by decide, hc1 := Block49152.hc1604939, hpExp := Block49152.hpExp604939, ht := by decide },
  { original := ⟨49394, by norm_num⟩, p := 604957, hp := Block49152.hp604957, r := 295697, t := 206822, hrt := by decide, hc1 := Block49152.hc1604957, hpExp := Block49152.hpExp604957, ht := by decide },
  { original := ⟨49395, by norm_num⟩, p := 605009, hp := Block49152.hp605009, r := 274825, t := 495598, hrt := by decide, hc1 := Block49152.hc1605009, hpExp := Block49152.hpExp605009, ht := by decide },
  { original := ⟨49396, by norm_num⟩, p := 605023, hp := Block49152.hp605023, r := 385805, t := 215877, hrt := by decide, hc1 := Block49152.hc1605023, hpExp := Block49152.hpExp605023, ht := by decide },
  { original := ⟨49397, by norm_num⟩, p := 605039, hp := Block49152.hp605039, r := 73702, t := 571629, hrt := by decide, hc1 := Block49152.hc1605039, hpExp := Block49152.hpExp605039, ht := by decide },
  { original := ⟨49398, by norm_num⟩, p := 605039, hp := Block49152.hp605039, r := 370343, t := 30781, hrt := by decide, hc1 := Block49152.hc1605039, hpExp := Block49152.hpExp605039, ht := by decide },
  { original := ⟨49399, by norm_num⟩, p := 605039, hp := Block49152.hp605039, r := 518066, t := 2629, hrt := by decide, hc1 := Block49152.hc1605039, hpExp := Block49152.hpExp605039, ht := by decide },
  { original := ⟨49400, by norm_num⟩, p := 605069, hp := Block49152.hp605069, r := 349800, t := 247500, hrt := by decide, hc1 := Block49152.hc1605069, hpExp := Block49152.hpExp605069, ht := by decide },
  { original := ⟨49401, by norm_num⟩, p := 605113, hp := Block49152.hp605113, r := 293747, t := 85477, hrt := by decide, hc1 := Block49152.hc1605113, hpExp := Block49152.hpExp605113, ht := by decide },
  { original := ⟨49402, by norm_num⟩, p := 605113, hp := Block49152.hp605113, r := 315603, t := 72459, hrt := by decide, hc1 := Block49152.hc1605113, hpExp := Block49152.hpExp605113, ht := by decide },
  { original := ⟨49403, by norm_num⟩, p := 605113, hp := Block49152.hp605113, r := 387912, t := 447177, hrt := by decide, hc1 := Block49152.hc1605113, hpExp := Block49152.hpExp605113, ht := by decide },
  { original := ⟨49404, by norm_num⟩, p := 605147, hp := Block49152.hp605147, r := 79033, t := 122559, hrt := by decide, hc1 := Block49152.hc1605147, hpExp := Block49152.hpExp605147, ht := by decide },
  { original := ⟨49405, by norm_num⟩, p := 605147, hp := Block49152.hp605147, r := 186937, t := 452432, hrt := by decide, hc1 := Block49152.hc1605147, hpExp := Block49152.hpExp605147, ht := by decide },
  { original := ⟨49406, by norm_num⟩, p := 605147, hp := Block49152.hp605147, r := 325332, t := 30156, hrt := by decide, hc1 := Block49152.hc1605147, hpExp := Block49152.hpExp605147, ht := by decide },
  { original := ⟨49407, by norm_num⟩, p := 605167, hp := Block49152.hp605167, r := 91917, t := 148195, hrt := by decide, hc1 := Block49152.hc1605167, hpExp := Block49152.hpExp605167, ht := by decide },
  { original := ⟨49408, by norm_num⟩, p := 605191, hp := Block49152.hp605191, r := 154788, t := 599767, hrt := by decide, hc1 := Block49152.hc1605191, hpExp := Block49152.hpExp605191, ht := by decide },
  { original := ⟨49409, by norm_num⟩, p := 605221, hp := Block49152.hp605221, r := 13767, t := 374704, hrt := by decide, hc1 := Block49152.hc1605221, hpExp := Block49152.hpExp605221, ht := by decide },
  { original := ⟨49410, by norm_num⟩, p := 605221, hp := Block49152.hp605221, r := 286613, t := 521636, hrt := by decide, hc1 := Block49152.hc1605221, hpExp := Block49152.hpExp605221, ht := by decide },
  { original := ⟨49411, by norm_num⟩, p := 605221, hp := Block49152.hp605221, r := 400000, t := 314102, hrt := by decide, hc1 := Block49152.hc1605221, hpExp := Block49152.hpExp605221, ht := by decide },
  { original := ⟨49412, by norm_num⟩, p := 605233, hp := Block49152.hp605233, r := 225860, t := 415193, hrt := by decide, hc1 := Block49152.hc1605233, hpExp := Block49152.hpExp605233, ht := by decide },
  { original := ⟨49413, by norm_num⟩, p := 605239, hp := Block49152.hp605239, r := 69520, t := 216469, hrt := by decide, hc1 := Block49152.hc1605239, hpExp := Block49152.hpExp605239, ht := by decide },
  { original := ⟨49414, by norm_num⟩, p := 605239, hp := Block49152.hp605239, r := 266541, t := 546793, hrt := by decide, hc1 := Block49152.hc1605239, hpExp := Block49152.hpExp605239, ht := by decide },
  { original := ⟨49415, by norm_num⟩, p := 605239, hp := Block49152.hp605239, r := 556126, t := 447216, hrt := by decide, hc1 := Block49152.hc1605239, hpExp := Block49152.hpExp605239, ht := by decide },
  { original := ⟨49416, by norm_num⟩, p := 605249, hp := Block49152.hp605249, r := 9934, t := 449236, hrt := by decide, hc1 := Block49152.hc1605249, hpExp := Block49152.hpExp605249, ht := by decide },
  { original := ⟨49417, by norm_num⟩, p := 605249, hp := Block49152.hp605249, r := 109647, t := 330725, hrt := by decide, hc1 := Block49152.hc1605249, hpExp := Block49152.hpExp605249, ht := by decide },
  { original := ⟨49418, by norm_num⟩, p := 605249, hp := Block49152.hp605249, r := 229165, t := 430537, hrt := by decide, hc1 := Block49152.hc1605249, hpExp := Block49152.hpExp605249, ht := by decide },
  { original := ⟨49419, by norm_num⟩, p := 605261, hp := Block49152.hp605261, r := 241249, t := 226339, hrt := by decide, hc1 := Block49152.hc1605261, hpExp := Block49152.hpExp605261, ht := by decide },
  { original := ⟨49420, by norm_num⟩, p := 605309, hp := Block49152.hp605309, r := 288067, t := 529835, hrt := by decide, hc1 := Block49152.hc1605309, hpExp := Block49152.hpExp605309, ht := by decide },
  { original := ⟨49421, by norm_num⟩, p := 605309, hp := Block49152.hp605309, r := 368135, t := 324878, hrt := by decide, hc1 := Block49152.hc1605309, hpExp := Block49152.hpExp605309, ht := by decide },
  { original := ⟨49422, by norm_num⟩, p := 605309, hp := Block49152.hp605309, r := 516493, t := 355905, hrt := by decide, hc1 := Block49152.hc1605309, hpExp := Block49152.hpExp605309, ht := by decide },
  { original := ⟨49423, by norm_num⟩, p := 605323, hp := Block49152.hp605323, r := 458085, t := 321424, hrt := by decide, hc1 := Block49152.hc1605323, hpExp := Block49152.hpExp605323, ht := by decide },
  { original := ⟨49424, by norm_num⟩, p := 605329, hp := Block49152.hp605329, r := 176649, t := 262146, hrt := by decide, hc1 := Block49152.hc1605329, hpExp := Block49152.hpExp605329, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime49152 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert49152 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert49152_original : CertSeq 49152 cert49152 := by intro i; fin_cases i <;> rfl

theorem cert49152_rawRoot (i : Fin 256) : rawEval (cert49152 i).p (cert49152 i).r = 0 := by
  exact cert_rawRoot (cert49152 i)

@[simp] theorem prime49152_absNorm (i : Fin 256) :
    (prime49152 i).asIdeal.absNorm = (cert49152 i).p := by
  simp [prime49152]

@[simp] theorem prime49152_inertiaDeg (i : Fin 256) :
    (prime49152 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime49152]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert49152_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert49152_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime49152_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime49152_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
