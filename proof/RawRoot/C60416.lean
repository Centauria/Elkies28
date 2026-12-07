import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block60416
theorem hp755899 : Nat.Prime 755899 := by norm_num
theorem hc1755899 : (K28Cubic.c1 : ZMod 755899) ≠ 0 := by decide
theorem hpExp755899 : ¬ 755899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 755899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp755903 : Nat.Prime 755903 := by norm_num
theorem hc1755903 : (K28Cubic.c1 : ZMod 755903) ≠ 0 := by decide
theorem hpExp755903 : ¬ 755903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 755903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp755959 : Nat.Prime 755959 := by norm_num
theorem hc1755959 : (K28Cubic.c1 : ZMod 755959) ≠ 0 := by decide
theorem hpExp755959 : ¬ 755959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 755959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp755969 : Nat.Prime 755969 := by norm_num
theorem hc1755969 : (K28Cubic.c1 : ZMod 755969) ≠ 0 := by decide
theorem hpExp755969 : ¬ 755969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 755969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp755977 : Nat.Prime 755977 := by norm_num
theorem hc1755977 : (K28Cubic.c1 : ZMod 755977) ≠ 0 := by decide
theorem hpExp755977 : ¬ 755977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 755977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp756011 : Nat.Prime 756011 := by norm_num
theorem hc1756011 : (K28Cubic.c1 : ZMod 756011) ≠ 0 := by decide
theorem hpExp756011 : ¬ 756011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 756011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp756023 : Nat.Prime 756023 := by norm_num
theorem hc1756023 : (K28Cubic.c1 : ZMod 756023) ≠ 0 := by decide
theorem hpExp756023 : ¬ 756023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 756023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp756043 : Nat.Prime 756043 := by norm_num
theorem hc1756043 : (K28Cubic.c1 : ZMod 756043) ≠ 0 := by decide
theorem hpExp756043 : ¬ 756043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 756043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp756053 : Nat.Prime 756053 := by norm_num
theorem hc1756053 : (K28Cubic.c1 : ZMod 756053) ≠ 0 := by decide
theorem hpExp756053 : ¬ 756053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 756053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp756097 : Nat.Prime 756097 := by norm_num
theorem hc1756097 : (K28Cubic.c1 : ZMod 756097) ≠ 0 := by decide
theorem hpExp756097 : ¬ 756097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 756097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp756131 : Nat.Prime 756131 := by norm_num
theorem hc1756131 : (K28Cubic.c1 : ZMod 756131) ≠ 0 := by decide
theorem hpExp756131 : ¬ 756131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 756131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp756149 : Nat.Prime 756149 := by norm_num
theorem hc1756149 : (K28Cubic.c1 : ZMod 756149) ≠ 0 := by decide
theorem hpExp756149 : ¬ 756149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 756149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp756179 : Nat.Prime 756179 := by norm_num
theorem hc1756179 : (K28Cubic.c1 : ZMod 756179) ≠ 0 := by decide
theorem hpExp756179 : ¬ 756179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 756179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp756247 : Nat.Prime 756247 := by norm_num
theorem hc1756247 : (K28Cubic.c1 : ZMod 756247) ≠ 0 := by decide
theorem hpExp756247 : ¬ 756247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 756247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp756251 : Nat.Prime 756251 := by norm_num
theorem hc1756251 : (K28Cubic.c1 : ZMod 756251) ≠ 0 := by decide
theorem hpExp756251 : ¬ 756251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 756251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp756253 : Nat.Prime 756253 := by norm_num
theorem hc1756253 : (K28Cubic.c1 : ZMod 756253) ≠ 0 := by decide
theorem hpExp756253 : ¬ 756253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 756253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp756271 : Nat.Prime 756271 := by norm_num
theorem hc1756271 : (K28Cubic.c1 : ZMod 756271) ≠ 0 := by decide
theorem hpExp756271 : ¬ 756271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 756271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp756319 : Nat.Prime 756319 := by norm_num
theorem hc1756319 : (K28Cubic.c1 : ZMod 756319) ≠ 0 := by decide
theorem hpExp756319 : ¬ 756319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 756319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp756323 : Nat.Prime 756323 := by norm_num
theorem hc1756323 : (K28Cubic.c1 : ZMod 756323) ≠ 0 := by decide
theorem hpExp756323 : ¬ 756323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 756323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp756403 : Nat.Prime 756403 := by norm_num
theorem hc1756403 : (K28Cubic.c1 : ZMod 756403) ≠ 0 := by decide
theorem hpExp756403 : ¬ 756403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 756403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp756419 : Nat.Prime 756419 := by norm_num
theorem hc1756419 : (K28Cubic.c1 : ZMod 756419) ≠ 0 := by decide
theorem hpExp756419 : ¬ 756419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 756419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp756467 : Nat.Prime 756467 := by norm_num
theorem hc1756467 : (K28Cubic.c1 : ZMod 756467) ≠ 0 := by decide
theorem hpExp756467 : ¬ 756467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 756467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp756533 : Nat.Prime 756533 := by norm_num
theorem hc1756533 : (K28Cubic.c1 : ZMod 756533) ≠ 0 := by decide
theorem hpExp756533 : ¬ 756533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 756533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp756541 : Nat.Prime 756541 := by norm_num
theorem hc1756541 : (K28Cubic.c1 : ZMod 756541) ≠ 0 := by decide
theorem hpExp756541 : ¬ 756541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 756541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp756571 : Nat.Prime 756571 := by norm_num
theorem hc1756571 : (K28Cubic.c1 : ZMod 756571) ≠ 0 := by decide
theorem hpExp756571 : ¬ 756571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 756571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp756601 : Nat.Prime 756601 := by norm_num
theorem hc1756601 : (K28Cubic.c1 : ZMod 756601) ≠ 0 := by decide
theorem hpExp756601 : ¬ 756601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 756601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp756607 : Nat.Prime 756607 := by norm_num
theorem hc1756607 : (K28Cubic.c1 : ZMod 756607) ≠ 0 := by decide
theorem hpExp756607 : ¬ 756607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 756607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp756629 : Nat.Prime 756629 := by norm_num
theorem hc1756629 : (K28Cubic.c1 : ZMod 756629) ≠ 0 := by decide
theorem hpExp756629 : ¬ 756629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 756629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp756641 : Nat.Prime 756641 := by norm_num
theorem hc1756641 : (K28Cubic.c1 : ZMod 756641) ≠ 0 := by decide
theorem hpExp756641 : ¬ 756641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 756641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp756649 : Nat.Prime 756649 := by norm_num
theorem hc1756649 : (K28Cubic.c1 : ZMod 756649) ≠ 0 := by decide
theorem hpExp756649 : ¬ 756649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 756649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp756667 : Nat.Prime 756667 := by norm_num
theorem hc1756667 : (K28Cubic.c1 : ZMod 756667) ≠ 0 := by decide
theorem hpExp756667 : ¬ 756667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 756667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp756673 : Nat.Prime 756673 := by norm_num
theorem hc1756673 : (K28Cubic.c1 : ZMod 756673) ≠ 0 := by decide
theorem hpExp756673 : ¬ 756673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 756673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp756703 : Nat.Prime 756703 := by norm_num
theorem hc1756703 : (K28Cubic.c1 : ZMod 756703) ≠ 0 := by decide
theorem hpExp756703 : ¬ 756703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 756703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp756709 : Nat.Prime 756709 := by norm_num
theorem hc1756709 : (K28Cubic.c1 : ZMod 756709) ≠ 0 := by decide
theorem hpExp756709 : ¬ 756709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 756709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp756719 : Nat.Prime 756719 := by norm_num
theorem hc1756719 : (K28Cubic.c1 : ZMod 756719) ≠ 0 := by decide
theorem hpExp756719 : ¬ 756719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 756719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp756727 : Nat.Prime 756727 := by norm_num
theorem hc1756727 : (K28Cubic.c1 : ZMod 756727) ≠ 0 := by decide
theorem hpExp756727 : ¬ 756727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 756727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp756739 : Nat.Prime 756739 := by norm_num
theorem hc1756739 : (K28Cubic.c1 : ZMod 756739) ≠ 0 := by decide
theorem hpExp756739 : ¬ 756739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 756739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp756799 : Nat.Prime 756799 := by norm_num
theorem hc1756799 : (K28Cubic.c1 : ZMod 756799) ≠ 0 := by decide
theorem hpExp756799 : ¬ 756799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 756799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp756839 : Nat.Prime 756839 := by norm_num
theorem hc1756839 : (K28Cubic.c1 : ZMod 756839) ≠ 0 := by decide
theorem hpExp756839 : ¬ 756839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 756839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp756853 : Nat.Prime 756853 := by norm_num
theorem hc1756853 : (K28Cubic.c1 : ZMod 756853) ≠ 0 := by decide
theorem hpExp756853 : ¬ 756853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 756853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp756869 : Nat.Prime 756869 := by norm_num
theorem hc1756869 : (K28Cubic.c1 : ZMod 756869) ≠ 0 := by decide
theorem hpExp756869 : ¬ 756869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 756869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp756881 : Nat.Prime 756881 := by norm_num
theorem hc1756881 : (K28Cubic.c1 : ZMod 756881) ≠ 0 := by decide
theorem hpExp756881 : ¬ 756881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 756881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp756887 : Nat.Prime 756887 := by norm_num
theorem hc1756887 : (K28Cubic.c1 : ZMod 756887) ≠ 0 := by decide
theorem hpExp756887 : ¬ 756887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 756887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp756919 : Nat.Prime 756919 := by norm_num
theorem hc1756919 : (K28Cubic.c1 : ZMod 756919) ≠ 0 := by decide
theorem hpExp756919 : ¬ 756919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 756919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp756967 : Nat.Prime 756967 := by norm_num
theorem hc1756967 : (K28Cubic.c1 : ZMod 756967) ≠ 0 := by decide
theorem hpExp756967 : ¬ 756967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 756967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp756971 : Nat.Prime 756971 := by norm_num
theorem hc1756971 : (K28Cubic.c1 : ZMod 756971) ≠ 0 := by decide
theorem hpExp756971 : ¬ 756971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 756971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp757019 : Nat.Prime 757019 := by norm_num
theorem hc1757019 : (K28Cubic.c1 : ZMod 757019) ≠ 0 := by decide
theorem hpExp757019 : ¬ 757019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 757019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp757039 : Nat.Prime 757039 := by norm_num
theorem hc1757039 : (K28Cubic.c1 : ZMod 757039) ≠ 0 := by decide
theorem hpExp757039 : ¬ 757039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 757039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp757063 : Nat.Prime 757063 := by norm_num
theorem hc1757063 : (K28Cubic.c1 : ZMod 757063) ≠ 0 := by decide
theorem hpExp757063 : ¬ 757063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 757063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp757109 : Nat.Prime 757109 := by norm_num
theorem hc1757109 : (K28Cubic.c1 : ZMod 757109) ≠ 0 := by decide
theorem hpExp757109 : ¬ 757109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 757109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp757111 : Nat.Prime 757111 := by norm_num
theorem hc1757111 : (K28Cubic.c1 : ZMod 757111) ≠ 0 := by decide
theorem hpExp757111 : ¬ 757111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 757111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp757151 : Nat.Prime 757151 := by norm_num
theorem hc1757151 : (K28Cubic.c1 : ZMod 757151) ≠ 0 := by decide
theorem hpExp757151 : ¬ 757151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 757151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp757181 : Nat.Prime 757181 := by norm_num
theorem hc1757181 : (K28Cubic.c1 : ZMod 757181) ≠ 0 := by decide
theorem hpExp757181 : ¬ 757181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 757181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp757241 : Nat.Prime 757241 := by norm_num
theorem hc1757241 : (K28Cubic.c1 : ZMod 757241) ≠ 0 := by decide
theorem hpExp757241 : ¬ 757241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 757241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp757259 : Nat.Prime 757259 := by norm_num
theorem hc1757259 : (K28Cubic.c1 : ZMod 757259) ≠ 0 := by decide
theorem hpExp757259 : ¬ 757259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 757259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp757271 : Nat.Prime 757271 := by norm_num
theorem hc1757271 : (K28Cubic.c1 : ZMod 757271) ≠ 0 := by decide
theorem hpExp757271 : ¬ 757271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 757271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp757291 : Nat.Prime 757291 := by norm_num
theorem hc1757291 : (K28Cubic.c1 : ZMod 757291) ≠ 0 := by decide
theorem hpExp757291 : ¬ 757291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 757291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp757307 : Nat.Prime 757307 := by norm_num
theorem hc1757307 : (K28Cubic.c1 : ZMod 757307) ≠ 0 := by decide
theorem hpExp757307 : ¬ 757307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 757307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp757319 : Nat.Prime 757319 := by norm_num
theorem hc1757319 : (K28Cubic.c1 : ZMod 757319) ≠ 0 := by decide
theorem hpExp757319 : ¬ 757319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 757319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp757327 : Nat.Prime 757327 := by norm_num
theorem hc1757327 : (K28Cubic.c1 : ZMod 757327) ≠ 0 := by decide
theorem hpExp757327 : ¬ 757327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 757327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp757331 : Nat.Prime 757331 := by norm_num
theorem hc1757331 : (K28Cubic.c1 : ZMod 757331) ≠ 0 := by decide
theorem hpExp757331 : ¬ 757331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 757331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp757343 : Nat.Prime 757343 := by norm_num
theorem hc1757343 : (K28Cubic.c1 : ZMod 757343) ≠ 0 := by decide
theorem hpExp757343 : ¬ 757343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 757343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp757363 : Nat.Prime 757363 := by norm_num
theorem hc1757363 : (K28Cubic.c1 : ZMod 757363) ≠ 0 := by decide
theorem hpExp757363 : ¬ 757363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 757363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp757381 : Nat.Prime 757381 := by norm_num
theorem hc1757381 : (K28Cubic.c1 : ZMod 757381) ≠ 0 := by decide
theorem hpExp757381 : ¬ 757381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 757381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp757387 : Nat.Prime 757387 := by norm_num
theorem hc1757387 : (K28Cubic.c1 : ZMod 757387) ≠ 0 := by decide
theorem hpExp757387 : ¬ 757387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 757387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp757417 : Nat.Prime 757417 := by norm_num
theorem hc1757417 : (K28Cubic.c1 : ZMod 757417) ≠ 0 := by decide
theorem hpExp757417 : ¬ 757417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 757417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp757433 : Nat.Prime 757433 := by norm_num
theorem hc1757433 : (K28Cubic.c1 : ZMod 757433) ≠ 0 := by decide
theorem hpExp757433 : ¬ 757433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 757433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp757457 : Nat.Prime 757457 := by norm_num
theorem hc1757457 : (K28Cubic.c1 : ZMod 757457) ≠ 0 := by decide
theorem hpExp757457 : ¬ 757457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 757457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp757481 : Nat.Prime 757481 := by norm_num
theorem hc1757481 : (K28Cubic.c1 : ZMod 757481) ≠ 0 := by decide
theorem hpExp757481 : ¬ 757481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 757481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp757487 : Nat.Prime 757487 := by norm_num
theorem hc1757487 : (K28Cubic.c1 : ZMod 757487) ≠ 0 := by decide
theorem hpExp757487 : ¬ 757487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 757487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp757513 : Nat.Prime 757513 := by norm_num
theorem hc1757513 : (K28Cubic.c1 : ZMod 757513) ≠ 0 := by decide
theorem hpExp757513 : ¬ 757513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 757513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp757517 : Nat.Prime 757517 := by norm_num
theorem hc1757517 : (K28Cubic.c1 : ZMod 757517) ≠ 0 := by decide
theorem hpExp757517 : ¬ 757517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 757517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp757543 : Nat.Prime 757543 := by norm_num
theorem hc1757543 : (K28Cubic.c1 : ZMod 757543) ≠ 0 := by decide
theorem hpExp757543 : ¬ 757543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 757543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp757553 : Nat.Prime 757553 := by norm_num
theorem hc1757553 : (K28Cubic.c1 : ZMod 757553) ≠ 0 := by decide
theorem hpExp757553 : ¬ 757553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 757553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp757577 : Nat.Prime 757577 := by norm_num
theorem hc1757577 : (K28Cubic.c1 : ZMod 757577) ≠ 0 := by decide
theorem hpExp757577 : ¬ 757577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 757577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp757579 : Nat.Prime 757579 := by norm_num
theorem hc1757579 : (K28Cubic.c1 : ZMod 757579) ≠ 0 := by decide
theorem hpExp757579 : ¬ 757579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 757579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp757583 : Nat.Prime 757583 := by norm_num
theorem hc1757583 : (K28Cubic.c1 : ZMod 757583) ≠ 0 := by decide
theorem hpExp757583 : ¬ 757583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 757583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp757651 : Nat.Prime 757651 := by norm_num
theorem hc1757651 : (K28Cubic.c1 : ZMod 757651) ≠ 0 := by decide
theorem hpExp757651 : ¬ 757651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 757651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp757693 : Nat.Prime 757693 := by norm_num
theorem hc1757693 : (K28Cubic.c1 : ZMod 757693) ≠ 0 := by decide
theorem hpExp757693 : ¬ 757693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 757693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp757711 : Nat.Prime 757711 := by norm_num
theorem hc1757711 : (K28Cubic.c1 : ZMod 757711) ≠ 0 := by decide
theorem hpExp757711 : ¬ 757711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 757711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp757751 : Nat.Prime 757751 := by norm_num
theorem hc1757751 : (K28Cubic.c1 : ZMod 757751) ≠ 0 := by decide
theorem hpExp757751 : ¬ 757751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 757751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp757793 : Nat.Prime 757793 := by norm_num
theorem hc1757793 : (K28Cubic.c1 : ZMod 757793) ≠ 0 := by decide
theorem hpExp757793 : ¬ 757793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 757793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp757811 : Nat.Prime 757811 := by norm_num
theorem hc1757811 : (K28Cubic.c1 : ZMod 757811) ≠ 0 := by decide
theorem hpExp757811 : ¬ 757811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 757811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp757819 : Nat.Prime 757819 := by norm_num
theorem hc1757819 : (K28Cubic.c1 : ZMod 757819) ≠ 0 := by decide
theorem hpExp757819 : ¬ 757819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 757819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp757829 : Nat.Prime 757829 := by norm_num
theorem hc1757829 : (K28Cubic.c1 : ZMod 757829) ≠ 0 := by decide
theorem hpExp757829 : ¬ 757829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 757829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp757879 : Nat.Prime 757879 := by norm_num
theorem hc1757879 : (K28Cubic.c1 : ZMod 757879) ≠ 0 := by decide
theorem hpExp757879 : ¬ 757879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 757879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp757909 : Nat.Prime 757909 := by norm_num
theorem hc1757909 : (K28Cubic.c1 : ZMod 757909) ≠ 0 := by decide
theorem hpExp757909 : ¬ 757909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 757909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp757927 : Nat.Prime 757927 := by norm_num
theorem hc1757927 : (K28Cubic.c1 : ZMod 757927) ≠ 0 := by decide
theorem hpExp757927 : ¬ 757927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 757927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp757943 : Nat.Prime 757943 := by norm_num
theorem hc1757943 : (K28Cubic.c1 : ZMod 757943) ≠ 0 := by decide
theorem hpExp757943 : ¬ 757943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 757943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp757951 : Nat.Prime 757951 := by norm_num
theorem hc1757951 : (K28Cubic.c1 : ZMod 757951) ≠ 0 := by decide
theorem hpExp757951 : ¬ 757951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 757951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp757997 : Nat.Prime 757997 := by norm_num
theorem hc1757997 : (K28Cubic.c1 : ZMod 757997) ≠ 0 := by decide
theorem hpExp757997 : ¬ 757997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 757997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp758003 : Nat.Prime 758003 := by norm_num
theorem hc1758003 : (K28Cubic.c1 : ZMod 758003) ≠ 0 := by decide
theorem hpExp758003 : ¬ 758003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 758003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp758053 : Nat.Prime 758053 := by norm_num
theorem hc1758053 : (K28Cubic.c1 : ZMod 758053) ≠ 0 := by decide
theorem hpExp758053 : ¬ 758053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 758053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp758071 : Nat.Prime 758071 := by norm_num
theorem hc1758071 : (K28Cubic.c1 : ZMod 758071) ≠ 0 := by decide
theorem hpExp758071 : ¬ 758071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 758071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp758083 : Nat.Prime 758083 := by norm_num
theorem hc1758083 : (K28Cubic.c1 : ZMod 758083) ≠ 0 := by decide
theorem hpExp758083 : ¬ 758083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 758083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp758101 : Nat.Prime 758101 := by norm_num
theorem hc1758101 : (K28Cubic.c1 : ZMod 758101) ≠ 0 := by decide
theorem hpExp758101 : ¬ 758101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 758101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp758111 : Nat.Prime 758111 := by norm_num
theorem hc1758111 : (K28Cubic.c1 : ZMod 758111) ≠ 0 := by decide
theorem hpExp758111 : ¬ 758111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 758111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp758137 : Nat.Prime 758137 := by norm_num
theorem hc1758137 : (K28Cubic.c1 : ZMod 758137) ≠ 0 := by decide
theorem hpExp758137 : ¬ 758137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 758137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp758141 : Nat.Prime 758141 := by norm_num
theorem hc1758141 : (K28Cubic.c1 : ZMod 758141) ≠ 0 := by decide
theorem hpExp758141 : ¬ 758141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 758141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp758159 : Nat.Prime 758159 := by norm_num
theorem hc1758159 : (K28Cubic.c1 : ZMod 758159) ≠ 0 := by decide
theorem hpExp758159 : ¬ 758159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 758159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp758179 : Nat.Prime 758179 := by norm_num
theorem hc1758179 : (K28Cubic.c1 : ZMod 758179) ≠ 0 := by decide
theorem hpExp758179 : ¬ 758179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 758179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp758227 : Nat.Prime 758227 := by norm_num
theorem hc1758227 : (K28Cubic.c1 : ZMod 758227) ≠ 0 := by decide
theorem hpExp758227 : ¬ 758227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 758227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp758231 : Nat.Prime 758231 := by norm_num
theorem hc1758231 : (K28Cubic.c1 : ZMod 758231) ≠ 0 := by decide
theorem hpExp758231 : ¬ 758231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 758231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp758243 : Nat.Prime 758243 := by norm_num
theorem hc1758243 : (K28Cubic.c1 : ZMod 758243) ≠ 0 := by decide
theorem hpExp758243 : ¬ 758243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 758243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp758267 : Nat.Prime 758267 := by norm_num
theorem hc1758267 : (K28Cubic.c1 : ZMod 758267) ≠ 0 := by decide
theorem hpExp758267 : ¬ 758267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 758267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp758269 : Nat.Prime 758269 := by norm_num
theorem hc1758269 : (K28Cubic.c1 : ZMod 758269) ≠ 0 := by decide
theorem hpExp758269 : ¬ 758269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 758269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp758273 : Nat.Prime 758273 := by norm_num
theorem hc1758273 : (K28Cubic.c1 : ZMod 758273) ≠ 0 := by decide
theorem hpExp758273 : ¬ 758273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 758273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp758279 : Nat.Prime 758279 := by norm_num
theorem hc1758279 : (K28Cubic.c1 : ZMod 758279) ≠ 0 := by decide
theorem hpExp758279 : ¬ 758279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 758279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp758339 : Nat.Prime 758339 := by norm_num
theorem hc1758339 : (K28Cubic.c1 : ZMod 758339) ≠ 0 := by decide
theorem hpExp758339 : ¬ 758339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 758339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp758363 : Nat.Prime 758363 := by norm_num
theorem hc1758363 : (K28Cubic.c1 : ZMod 758363) ≠ 0 := by decide
theorem hpExp758363 : ¬ 758363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 758363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp758393 : Nat.Prime 758393 := by norm_num
theorem hc1758393 : (K28Cubic.c1 : ZMod 758393) ≠ 0 := by decide
theorem hpExp758393 : ¬ 758393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 758393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp758431 : Nat.Prime 758431 := by norm_num
theorem hc1758431 : (K28Cubic.c1 : ZMod 758431) ≠ 0 := by decide
theorem hpExp758431 : ¬ 758431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 758431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp758441 : Nat.Prime 758441 := by norm_num
theorem hc1758441 : (K28Cubic.c1 : ZMod 758441) ≠ 0 := by decide
theorem hpExp758441 : ¬ 758441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 758441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp758453 : Nat.Prime 758453 := by norm_num
theorem hc1758453 : (K28Cubic.c1 : ZMod 758453) ≠ 0 := by decide
theorem hpExp758453 : ¬ 758453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 758453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp758501 : Nat.Prime 758501 := by norm_num
theorem hc1758501 : (K28Cubic.c1 : ZMod 758501) ≠ 0 := by decide
theorem hpExp758501 : ¬ 758501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 758501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp758503 : Nat.Prime 758503 := by norm_num
theorem hc1758503 : (K28Cubic.c1 : ZMod 758503) ≠ 0 := by decide
theorem hpExp758503 : ¬ 758503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 758503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp758519 : Nat.Prime 758519 := by norm_num
theorem hc1758519 : (K28Cubic.c1 : ZMod 758519) ≠ 0 := by decide
theorem hpExp758519 : ¬ 758519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 758519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp758561 : Nat.Prime 758561 := by norm_num
theorem hc1758561 : (K28Cubic.c1 : ZMod 758561) ≠ 0 := by decide
theorem hpExp758561 : ¬ 758561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 758561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp758617 : Nat.Prime 758617 := by norm_num
theorem hc1758617 : (K28Cubic.c1 : ZMod 758617) ≠ 0 := by decide
theorem hpExp758617 : ¬ 758617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 758617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp758629 : Nat.Prime 758629 := by norm_num
theorem hc1758629 : (K28Cubic.c1 : ZMod 758629) ≠ 0 := by decide
theorem hpExp758629 : ¬ 758629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 758629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp758633 : Nat.Prime 758633 := by norm_num
theorem hc1758633 : (K28Cubic.c1 : ZMod 758633) ≠ 0 := by decide
theorem hpExp758633 : ¬ 758633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 758633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp758671 : Nat.Prime 758671 := by norm_num
theorem hc1758671 : (K28Cubic.c1 : ZMod 758671) ≠ 0 := by decide
theorem hpExp758671 : ¬ 758671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 758671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp758687 : Nat.Prime 758687 := by norm_num
theorem hc1758687 : (K28Cubic.c1 : ZMod 758687) ≠ 0 := by decide
theorem hpExp758687 : ¬ 758687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 758687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp758707 : Nat.Prime 758707 := by norm_num
theorem hc1758707 : (K28Cubic.c1 : ZMod 758707) ≠ 0 := by decide
theorem hpExp758707 : ¬ 758707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 758707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp758711 : Nat.Prime 758711 := by norm_num
theorem hc1758711 : (K28Cubic.c1 : ZMod 758711) ≠ 0 := by decide
theorem hpExp758711 : ¬ 758711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 758711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp758713 : Nat.Prime 758713 := by norm_num
theorem hc1758713 : (K28Cubic.c1 : ZMod 758713) ≠ 0 := by decide
theorem hpExp758713 : ¬ 758713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 758713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp758729 : Nat.Prime 758729 := by norm_num
theorem hc1758729 : (K28Cubic.c1 : ZMod 758729) ≠ 0 := by decide
theorem hpExp758729 : ¬ 758729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 758729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp758731 : Nat.Prime 758731 := by norm_num
theorem hc1758731 : (K28Cubic.c1 : ZMod 758731) ≠ 0 := by decide
theorem hpExp758731 : ¬ 758731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 758731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp758741 : Nat.Prime 758741 := by norm_num
theorem hc1758741 : (K28Cubic.c1 : ZMod 758741) ≠ 0 := by decide
theorem hpExp758741 : ¬ 758741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 758741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp758743 : Nat.Prime 758743 := by norm_num
theorem hc1758743 : (K28Cubic.c1 : ZMod 758743) ≠ 0 := by decide
theorem hpExp758743 : ¬ 758743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 758743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp758753 : Nat.Prime 758753 := by norm_num
theorem hc1758753 : (K28Cubic.c1 : ZMod 758753) ≠ 0 := by decide
theorem hpExp758753 : ¬ 758753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 758753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp758767 : Nat.Prime 758767 := by norm_num
theorem hc1758767 : (K28Cubic.c1 : ZMod 758767) ≠ 0 := by decide
theorem hpExp758767 : ¬ 758767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 758767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp758789 : Nat.Prime 758789 := by norm_num
theorem hc1758789 : (K28Cubic.c1 : ZMod 758789) ≠ 0 := by decide
theorem hpExp758789 : ¬ 758789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 758789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp758851 : Nat.Prime 758851 := by norm_num
theorem hc1758851 : (K28Cubic.c1 : ZMod 758851) ≠ 0 := by decide
theorem hpExp758851 : ¬ 758851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 758851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp758887 : Nat.Prime 758887 := by norm_num
theorem hc1758887 : (K28Cubic.c1 : ZMod 758887) ≠ 0 := by decide
theorem hpExp758887 : ¬ 758887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 758887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp758893 : Nat.Prime 758893 := by norm_num
theorem hc1758893 : (K28Cubic.c1 : ZMod 758893) ≠ 0 := by decide
theorem hpExp758893 : ¬ 758893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 758893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp758899 : Nat.Prime 758899 := by norm_num
theorem hc1758899 : (K28Cubic.c1 : ZMod 758899) ≠ 0 := by decide
theorem hpExp758899 : ¬ 758899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 758899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp758929 : Nat.Prime 758929 := by norm_num
theorem hc1758929 : (K28Cubic.c1 : ZMod 758929) ≠ 0 := by decide
theorem hpExp758929 : ¬ 758929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 758929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp758957 : Nat.Prime 758957 := by norm_num
theorem hc1758957 : (K28Cubic.c1 : ZMod 758957) ≠ 0 := by decide
theorem hpExp758957 : ¬ 758957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 758957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp758969 : Nat.Prime 758969 := by norm_num
theorem hc1758969 : (K28Cubic.c1 : ZMod 758969) ≠ 0 := by decide
theorem hpExp758969 : ¬ 758969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 758969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp758971 : Nat.Prime 758971 := by norm_num
theorem hc1758971 : (K28Cubic.c1 : ZMod 758971) ≠ 0 := by decide
theorem hpExp758971 : ¬ 758971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 758971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp758987 : Nat.Prime 758987 := by norm_num
theorem hc1758987 : (K28Cubic.c1 : ZMod 758987) ≠ 0 := by decide
theorem hpExp758987 : ¬ 758987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 758987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp759001 : Nat.Prime 759001 := by norm_num
theorem hc1759001 : (K28Cubic.c1 : ZMod 759001) ≠ 0 := by decide
theorem hpExp759001 : ¬ 759001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 759001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp759029 : Nat.Prime 759029 := by norm_num
theorem hc1759029 : (K28Cubic.c1 : ZMod 759029) ≠ 0 := by decide
theorem hpExp759029 : ¬ 759029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 759029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp759047 : Nat.Prime 759047 := by norm_num
theorem hc1759047 : (K28Cubic.c1 : ZMod 759047) ≠ 0 := by decide
theorem hpExp759047 : ¬ 759047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 759047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp759089 : Nat.Prime 759089 := by norm_num
theorem hc1759089 : (K28Cubic.c1 : ZMod 759089) ≠ 0 := by decide
theorem hpExp759089 : ¬ 759089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 759089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp759131 : Nat.Prime 759131 := by norm_num
theorem hc1759131 : (K28Cubic.c1 : ZMod 759131) ≠ 0 := by decide
theorem hpExp759131 : ¬ 759131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 759131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp759173 : Nat.Prime 759173 := by norm_num
theorem hc1759173 : (K28Cubic.c1 : ZMod 759173) ≠ 0 := by decide
theorem hpExp759173 : ¬ 759173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 759173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp759181 : Nat.Prime 759181 := by norm_num
theorem hc1759181 : (K28Cubic.c1 : ZMod 759181) ≠ 0 := by decide
theorem hpExp759181 : ¬ 759181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 759181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp759193 : Nat.Prime 759193 := by norm_num
theorem hc1759193 : (K28Cubic.c1 : ZMod 759193) ≠ 0 := by decide
theorem hpExp759193 : ¬ 759193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 759193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp759223 : Nat.Prime 759223 := by norm_num
theorem hc1759223 : (K28Cubic.c1 : ZMod 759223) ≠ 0 := by decide
theorem hpExp759223 : ¬ 759223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 759223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp759229 : Nat.Prime 759229 := by norm_num
theorem hc1759229 : (K28Cubic.c1 : ZMod 759229) ≠ 0 := by decide
theorem hpExp759229 : ¬ 759229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 759229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp759263 : Nat.Prime 759263 := by norm_num
theorem hc1759263 : (K28Cubic.c1 : ZMod 759263) ≠ 0 := by decide
theorem hpExp759263 : ¬ 759263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 759263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp759293 : Nat.Prime 759293 := by norm_num
theorem hc1759293 : (K28Cubic.c1 : ZMod 759293) ≠ 0 := by decide
theorem hpExp759293 : ¬ 759293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 759293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp759313 : Nat.Prime 759313 := by norm_num
theorem hc1759313 : (K28Cubic.c1 : ZMod 759313) ≠ 0 := by decide
theorem hpExp759313 : ¬ 759313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 759313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp759329 : Nat.Prime 759329 := by norm_num
theorem hc1759329 : (K28Cubic.c1 : ZMod 759329) ≠ 0 := by decide
theorem hpExp759329 : ¬ 759329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 759329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp759371 : Nat.Prime 759371 := by norm_num
theorem hc1759371 : (K28Cubic.c1 : ZMod 759371) ≠ 0 := by decide
theorem hpExp759371 : ¬ 759371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 759371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp759377 : Nat.Prime 759377 := by norm_num
theorem hc1759377 : (K28Cubic.c1 : ZMod 759377) ≠ 0 := by decide
theorem hpExp759377 : ¬ 759377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 759377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp759397 : Nat.Prime 759397 := by norm_num
theorem hc1759397 : (K28Cubic.c1 : ZMod 759397) ≠ 0 := by decide
theorem hpExp759397 : ¬ 759397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 759397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp759401 : Nat.Prime 759401 := by norm_num
theorem hc1759401 : (K28Cubic.c1 : ZMod 759401) ≠ 0 := by decide
theorem hpExp759401 : ¬ 759401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 759401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp759463 : Nat.Prime 759463 := by norm_num
theorem hc1759463 : (K28Cubic.c1 : ZMod 759463) ≠ 0 := by decide
theorem hpExp759463 : ¬ 759463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 759463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp759467 : Nat.Prime 759467 := by norm_num
theorem hc1759467 : (K28Cubic.c1 : ZMod 759467) ≠ 0 := by decide
theorem hpExp759467 : ¬ 759467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 759467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp759491 : Nat.Prime 759491 := by norm_num
theorem hc1759491 : (K28Cubic.c1 : ZMod 759491) ≠ 0 := by decide
theorem hpExp759491 : ¬ 759491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 759491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp759503 : Nat.Prime 759503 := by norm_num
theorem hc1759503 : (K28Cubic.c1 : ZMod 759503) ≠ 0 := by decide
theorem hpExp759503 : ¬ 759503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 759503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp759547 : Nat.Prime 759547 := by norm_num
theorem hc1759547 : (K28Cubic.c1 : ZMod 759547) ≠ 0 := by decide
theorem hpExp759547 : ¬ 759547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 759547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp759559 : Nat.Prime 759559 := by norm_num
theorem hc1759559 : (K28Cubic.c1 : ZMod 759559) ≠ 0 := by decide
theorem hpExp759559 : ¬ 759559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 759559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp759569 : Nat.Prime 759569 := by norm_num
theorem hc1759569 : (K28Cubic.c1 : ZMod 759569) ≠ 0 := by decide
theorem hpExp759569 : ¬ 759569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 759569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp759571 : Nat.Prime 759571 := by norm_num
theorem hc1759571 : (K28Cubic.c1 : ZMod 759571) ≠ 0 := by decide
theorem hpExp759571 : ¬ 759571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 759571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp759589 : Nat.Prime 759589 := by norm_num
theorem hc1759589 : (K28Cubic.c1 : ZMod 759589) ≠ 0 := by decide
theorem hpExp759589 : ¬ 759589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 759589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp759599 : Nat.Prime 759599 := by norm_num
theorem hc1759599 : (K28Cubic.c1 : ZMod 759599) ≠ 0 := by decide
theorem hpExp759599 : ¬ 759599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 759599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp759617 : Nat.Prime 759617 := by norm_num
theorem hc1759617 : (K28Cubic.c1 : ZMod 759617) ≠ 0 := by decide
theorem hpExp759617 : ¬ 759617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 759617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp759623 : Nat.Prime 759623 := by norm_num
theorem hc1759623 : (K28Cubic.c1 : ZMod 759623) ≠ 0 := by decide
theorem hpExp759623 : ¬ 759623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 759623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp759631 : Nat.Prime 759631 := by norm_num
theorem hc1759631 : (K28Cubic.c1 : ZMod 759631) ≠ 0 := by decide
theorem hpExp759631 : ¬ 759631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 759631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block60416

/-- Raw-root certificates 60416 through 60671; original columns are stored explicitly. -/
def cert60416 : Fin 256 → RootCert := ![
  { original := ⟨60433, by norm_num⟩, p := 755899, hp := Block60416.hp755899, r := 201281, t := 386348, hrt := by decide, hc1 := Block60416.hc1755899, hpExp := Block60416.hpExp755899, ht := by decide },
  { original := ⟨60434, by norm_num⟩, p := 755899, hp := Block60416.hp755899, r := 545506, t := 413556, hrt := by decide, hc1 := Block60416.hc1755899, hpExp := Block60416.hpExp755899, ht := by decide },
  { original := ⟨60435, by norm_num⟩, p := 755903, hp := Block60416.hp755903, r := 266379, t := 106257, hrt := by decide, hc1 := Block60416.hc1755903, hpExp := Block60416.hpExp755903, ht := by decide },
  { original := ⟨60436, by norm_num⟩, p := 755903, hp := Block60416.hp755903, r := 274371, t := 137728, hrt := by decide, hc1 := Block60416.hc1755903, hpExp := Block60416.hpExp755903, ht := by decide },
  { original := ⟨60437, by norm_num⟩, p := 755903, hp := Block60416.hp755903, r := 632092, t := 511918, hrt := by decide, hc1 := Block60416.hc1755903, hpExp := Block60416.hpExp755903, ht := by decide },
  { original := ⟨60438, by norm_num⟩, p := 755959, hp := Block60416.hp755959, r := 449385, t := 516300, hrt := by decide, hc1 := Block60416.hc1755959, hpExp := Block60416.hpExp755959, ht := by decide },
  { original := ⟨60439, by norm_num⟩, p := 755969, hp := Block60416.hp755969, r := 208341, t := 20714, hrt := by decide, hc1 := Block60416.hc1755969, hpExp := Block60416.hpExp755969, ht := by decide },
  { original := ⟨60440, by norm_num⟩, p := 755977, hp := Block60416.hp755977, r := 515484, t := 68107, hrt := by decide, hc1 := Block60416.hc1755977, hpExp := Block60416.hpExp755977, ht := by decide },
  { original := ⟨60441, by norm_num⟩, p := 756011, hp := Block60416.hp756011, r := 509963, t := 469826, hrt := by decide, hc1 := Block60416.hc1756011, hpExp := Block60416.hpExp756011, ht := by decide },
  { original := ⟨60442, by norm_num⟩, p := 756023, hp := Block60416.hp756023, r := 404704, t := 120652, hrt := by decide, hc1 := Block60416.hc1756023, hpExp := Block60416.hpExp756023, ht := by decide },
  { original := ⟨60443, by norm_num⟩, p := 756023, hp := Block60416.hp756023, r := 504248, t := 408244, hrt := by decide, hc1 := Block60416.hc1756023, hpExp := Block60416.hpExp756023, ht := by decide },
  { original := ⟨60444, by norm_num⟩, p := 756023, hp := Block60416.hp756023, r := 522336, t := 227127, hrt := by decide, hc1 := Block60416.hc1756023, hpExp := Block60416.hpExp756023, ht := by decide },
  { original := ⟨60445, by norm_num⟩, p := 756043, hp := Block60416.hp756043, r := 592645, t := 411955, hrt := by decide, hc1 := Block60416.hc1756043, hpExp := Block60416.hpExp756043, ht := by decide },
  { original := ⟨60446, by norm_num⟩, p := 756053, hp := Block60416.hp756053, r := 31820, t := 642710, hrt := by decide, hc1 := Block60416.hc1756053, hpExp := Block60416.hpExp756053, ht := by decide },
  { original := ⟨60447, by norm_num⟩, p := 756053, hp := Block60416.hp756053, r := 53176, t := 495217, hrt := by decide, hc1 := Block60416.hc1756053, hpExp := Block60416.hpExp756053, ht := by decide },
  { original := ⟨60448, by norm_num⟩, p := 756053, hp := Block60416.hp756053, r := 525867, t := 374179, hrt := by decide, hc1 := Block60416.hc1756053, hpExp := Block60416.hpExp756053, ht := by decide },
  { original := ⟨60449, by norm_num⟩, p := 756097, hp := Block60416.hp756097, r := 229429, t := 610585, hrt := by decide, hc1 := Block60416.hc1756097, hpExp := Block60416.hpExp756097, ht := by decide },
  { original := ⟨60450, by norm_num⟩, p := 756131, hp := Block60416.hp756131, r := 360767, t := 301237, hrt := by decide, hc1 := Block60416.hc1756131, hpExp := Block60416.hpExp756131, ht := by decide },
  { original := ⟨60451, by norm_num⟩, p := 756149, hp := Block60416.hp756149, r := 229621, t := 675306, hrt := by decide, hc1 := Block60416.hc1756149, hpExp := Block60416.hpExp756149, ht := by decide },
  { original := ⟨60452, by norm_num⟩, p := 756179, hp := Block60416.hp756179, r := 275658, t := 618301, hrt := by decide, hc1 := Block60416.hc1756179, hpExp := Block60416.hpExp756179, ht := by decide },
  { original := ⟨60453, by norm_num⟩, p := 756247, hp := Block60416.hp756247, r := 56628, t := 665210, hrt := by decide, hc1 := Block60416.hc1756247, hpExp := Block60416.hpExp756247, ht := by decide },
  { original := ⟨60454, by norm_num⟩, p := 756251, hp := Block60416.hp756251, r := 101128, t := 344932, hrt := by decide, hc1 := Block60416.hc1756251, hpExp := Block60416.hpExp756251, ht := by decide },
  { original := ⟨60455, by norm_num⟩, p := 756253, hp := Block60416.hp756253, r := 444254, t := 705339, hrt := by decide, hc1 := Block60416.hc1756253, hpExp := Block60416.hpExp756253, ht := by decide },
  { original := ⟨60456, by norm_num⟩, p := 756253, hp := Block60416.hp756253, r := 565259, t := 610633, hrt := by decide, hc1 := Block60416.hc1756253, hpExp := Block60416.hpExp756253, ht := by decide },
  { original := ⟨60457, by norm_num⟩, p := 756253, hp := Block60416.hp756253, r := 742271, t := 196534, hrt := by decide, hc1 := Block60416.hc1756253, hpExp := Block60416.hpExp756253, ht := by decide },
  { original := ⟨60458, by norm_num⟩, p := 756271, hp := Block60416.hp756271, r := 83857, t := 700799, hrt := by decide, hc1 := Block60416.hc1756271, hpExp := Block60416.hpExp756271, ht := by decide },
  { original := ⟨60459, by norm_num⟩, p := 756319, hp := Block60416.hp756319, r := 223901, t := 351915, hrt := by decide, hc1 := Block60416.hc1756319, hpExp := Block60416.hpExp756319, ht := by decide },
  { original := ⟨60460, by norm_num⟩, p := 756319, hp := Block60416.hp756319, r := 284744, t := 651257, hrt := by decide, hc1 := Block60416.hc1756319, hpExp := Block60416.hpExp756319, ht := by decide },
  { original := ⟨60461, by norm_num⟩, p := 756319, hp := Block60416.hp756319, r := 293184, t := 509466, hrt := by decide, hc1 := Block60416.hc1756319, hpExp := Block60416.hpExp756319, ht := by decide },
  { original := ⟨60462, by norm_num⟩, p := 756323, hp := Block60416.hp756323, r := 552361, t := 497901, hrt := by decide, hc1 := Block60416.hc1756323, hpExp := Block60416.hpExp756323, ht := by decide },
  { original := ⟨60463, by norm_num⟩, p := 756403, hp := Block60416.hp756403, r := 458473, t := 542287, hrt := by decide, hc1 := Block60416.hc1756403, hpExp := Block60416.hpExp756403, ht := by decide },
  { original := ⟨60464, by norm_num⟩, p := 756419, hp := Block60416.hp756419, r := 645922, t := 253075, hrt := by decide, hc1 := Block60416.hc1756419, hpExp := Block60416.hpExp756419, ht := by decide },
  { original := ⟨60465, by norm_num⟩, p := 756467, hp := Block60416.hp756467, r := 190470, t := 350237, hrt := by decide, hc1 := Block60416.hc1756467, hpExp := Block60416.hpExp756467, ht := by decide },
  { original := ⟨60466, by norm_num⟩, p := 756533, hp := Block60416.hp756533, r := 386022, t := 740588, hrt := by decide, hc1 := Block60416.hc1756533, hpExp := Block60416.hpExp756533, ht := by decide },
  { original := ⟨60467, by norm_num⟩, p := 756541, hp := Block60416.hp756541, r := 390829, t := 83111, hrt := by decide, hc1 := Block60416.hc1756541, hpExp := Block60416.hpExp756541, ht := by decide },
  { original := ⟨60468, by norm_num⟩, p := 756571, hp := Block60416.hp756571, r := 376145, t := 644599, hrt := by decide, hc1 := Block60416.hc1756571, hpExp := Block60416.hpExp756571, ht := by decide },
  { original := ⟨60469, by norm_num⟩, p := 756571, hp := Block60416.hp756571, r := 515085, t := 310204, hrt := by decide, hc1 := Block60416.hc1756571, hpExp := Block60416.hpExp756571, ht := by decide },
  { original := ⟨60470, by norm_num⟩, p := 756571, hp := Block60416.hp756571, r := 701383, t := 558339, hrt := by decide, hc1 := Block60416.hc1756571, hpExp := Block60416.hpExp756571, ht := by decide },
  { original := ⟨60471, by norm_num⟩, p := 756601, hp := Block60416.hp756601, r := 652923, t := 751290, hrt := by decide, hc1 := Block60416.hc1756601, hpExp := Block60416.hpExp756601, ht := by decide },
  { original := ⟨60472, by norm_num⟩, p := 756607, hp := Block60416.hp756607, r := 507229, t := 543961, hrt := by decide, hc1 := Block60416.hc1756607, hpExp := Block60416.hpExp756607, ht := by decide },
  { original := ⟨60473, by norm_num⟩, p := 756629, hp := Block60416.hp756629, r := 21306, t := 94222, hrt := by decide, hc1 := Block60416.hc1756629, hpExp := Block60416.hpExp756629, ht := by decide },
  { original := ⟨60474, by norm_num⟩, p := 756641, hp := Block60416.hp756641, r := 157424, t := 153303, hrt := by decide, hc1 := Block60416.hc1756641, hpExp := Block60416.hpExp756641, ht := by decide },
  { original := ⟨60475, by norm_num⟩, p := 756641, hp := Block60416.hp756641, r := 273996, t := 224420, hrt := by decide, hc1 := Block60416.hc1756641, hpExp := Block60416.hpExp756641, ht := by decide },
  { original := ⟨60476, by norm_num⟩, p := 756641, hp := Block60416.hp756641, r := 398155, t := 378918, hrt := by decide, hc1 := Block60416.hc1756641, hpExp := Block60416.hpExp756641, ht := by decide },
  { original := ⟨60477, by norm_num⟩, p := 756649, hp := Block60416.hp756649, r := 82737, t := 180953, hrt := by decide, hc1 := Block60416.hc1756649, hpExp := Block60416.hpExp756649, ht := by decide },
  { original := ⟨60478, by norm_num⟩, p := 756649, hp := Block60416.hp756649, r := 310875, t := 461364, hrt := by decide, hc1 := Block60416.hc1756649, hpExp := Block60416.hpExp756649, ht := by decide },
  { original := ⟨60479, by norm_num⟩, p := 756649, hp := Block60416.hp756649, r := 707002, t := 114332, hrt := by decide, hc1 := Block60416.hc1756649, hpExp := Block60416.hpExp756649, ht := by decide },
  { original := ⟨60480, by norm_num⟩, p := 756667, hp := Block60416.hp756667, r := 73085, t := 482899, hrt := by decide, hc1 := Block60416.hc1756667, hpExp := Block60416.hpExp756667, ht := by decide },
  { original := ⟨60481, by norm_num⟩, p := 756673, hp := Block60416.hp756673, r := 225557, t := 355907, hrt := by decide, hc1 := Block60416.hc1756673, hpExp := Block60416.hpExp756673, ht := by decide },
  { original := ⟨60482, by norm_num⟩, p := 756703, hp := Block60416.hp756703, r := 225922, t := 149774, hrt := by decide, hc1 := Block60416.hc1756703, hpExp := Block60416.hpExp756703, ht := by decide },
  { original := ⟨60483, by norm_num⟩, p := 756709, hp := Block60416.hp756709, r := 473232, t := 735642, hrt := by decide, hc1 := Block60416.hc1756709, hpExp := Block60416.hpExp756709, ht := by decide },
  { original := ⟨60484, by norm_num⟩, p := 756719, hp := Block60416.hp756719, r := 63230, t := 186580, hrt := by decide, hc1 := Block60416.hc1756719, hpExp := Block60416.hpExp756719, ht := by decide },
  { original := ⟨60485, by norm_num⟩, p := 756727, hp := Block60416.hp756727, r := 167304, t := 169340, hrt := by decide, hc1 := Block60416.hc1756727, hpExp := Block60416.hpExp756727, ht := by decide },
  { original := ⟨60486, by norm_num⟩, p := 756739, hp := Block60416.hp756739, r := 62455, t := 266299, hrt := by decide, hc1 := Block60416.hc1756739, hpExp := Block60416.hpExp756739, ht := by decide },
  { original := ⟨60487, by norm_num⟩, p := 756799, hp := Block60416.hp756799, r := 26211, t := 13584, hrt := by decide, hc1 := Block60416.hc1756799, hpExp := Block60416.hpExp756799, ht := by decide },
  { original := ⟨60488, by norm_num⟩, p := 756799, hp := Block60416.hp756799, r := 135962, t := 233413, hrt := by decide, hc1 := Block60416.hc1756799, hpExp := Block60416.hpExp756799, ht := by decide },
  { original := ⟨60489, by norm_num⟩, p := 756799, hp := Block60416.hp756799, r := 742829, t := 509802, hrt := by decide, hc1 := Block60416.hc1756799, hpExp := Block60416.hpExp756799, ht := by decide },
  { original := ⟨60490, by norm_num⟩, p := 756839, hp := Block60416.hp756839, r := 18851, t := 426601, hrt := by decide, hc1 := Block60416.hc1756839, hpExp := Block60416.hpExp756839, ht := by decide },
  { original := ⟨60491, by norm_num⟩, p := 756853, hp := Block60416.hp756853, r := 285993, t := 324046, hrt := by decide, hc1 := Block60416.hc1756853, hpExp := Block60416.hpExp756853, ht := by decide },
  { original := ⟨60492, by norm_num⟩, p := 756869, hp := Block60416.hp756869, r := 735350, t := 150619, hrt := by decide, hc1 := Block60416.hc1756869, hpExp := Block60416.hpExp756869, ht := by decide },
  { original := ⟨60493, by norm_num⟩, p := 756881, hp := Block60416.hp756881, r := 452529, t := 195977, hrt := by decide, hc1 := Block60416.hc1756881, hpExp := Block60416.hpExp756881, ht := by decide },
  { original := ⟨60494, by norm_num⟩, p := 756887, hp := Block60416.hp756887, r := 247512, t := 510948, hrt := by decide, hc1 := Block60416.hc1756887, hpExp := Block60416.hpExp756887, ht := by decide },
  { original := ⟨60495, by norm_num⟩, p := 756919, hp := Block60416.hp756919, r := 202798, t := 330753, hrt := by decide, hc1 := Block60416.hc1756919, hpExp := Block60416.hpExp756919, ht := by decide },
  { original := ⟨60496, by norm_num⟩, p := 756919, hp := Block60416.hp756919, r := 681121, t := 75362, hrt := by decide, hc1 := Block60416.hc1756919, hpExp := Block60416.hpExp756919, ht := by decide },
  { original := ⟨60497, by norm_num⟩, p := 756919, hp := Block60416.hp756919, r := 731534, t := 350804, hrt := by decide, hc1 := Block60416.hc1756919, hpExp := Block60416.hpExp756919, ht := by decide },
  { original := ⟨60498, by norm_num⟩, p := 756967, hp := Block60416.hp756967, r := 216872, t := 615183, hrt := by decide, hc1 := Block60416.hc1756967, hpExp := Block60416.hpExp756967, ht := by decide },
  { original := ⟨60499, by norm_num⟩, p := 756971, hp := Block60416.hp756971, r := 10240, t := 734643, hrt := by decide, hc1 := Block60416.hc1756971, hpExp := Block60416.hpExp756971, ht := by decide },
  { original := ⟨60500, by norm_num⟩, p := 757019, hp := Block60416.hp757019, r := 723170, t := 412679, hrt := by decide, hc1 := Block60416.hc1757019, hpExp := Block60416.hpExp757019, ht := by decide },
  { original := ⟨60501, by norm_num⟩, p := 757039, hp := Block60416.hp757039, r := 189022, t := 469658, hrt := by decide, hc1 := Block60416.hc1757039, hpExp := Block60416.hpExp757039, ht := by decide },
  { original := ⟨60502, by norm_num⟩, p := 757063, hp := Block60416.hp757063, r := 265142, t := 344402, hrt := by decide, hc1 := Block60416.hc1757063, hpExp := Block60416.hpExp757063, ht := by decide },
  { original := ⟨60503, by norm_num⟩, p := 757109, hp := Block60416.hp757109, r := 192924, t := 414365, hrt := by decide, hc1 := Block60416.hc1757109, hpExp := Block60416.hpExp757109, ht := by decide },
  { original := ⟨60504, by norm_num⟩, p := 757111, hp := Block60416.hp757111, r := 505294, t := 11162, hrt := by decide, hc1 := Block60416.hc1757111, hpExp := Block60416.hpExp757111, ht := by decide },
  { original := ⟨60505, by norm_num⟩, p := 757151, hp := Block60416.hp757151, r := 191456, t := 460224, hrt := by decide, hc1 := Block60416.hc1757151, hpExp := Block60416.hpExp757151, ht := by decide },
  { original := ⟨60506, by norm_num⟩, p := 757181, hp := Block60416.hp757181, r := 13853, t := 264890, hrt := by decide, hc1 := Block60416.hc1757181, hpExp := Block60416.hpExp757181, ht := by decide },
  { original := ⟨60507, by norm_num⟩, p := 757241, hp := Block60416.hp757241, r := 437303, t := 280812, hrt := by decide, hc1 := Block60416.hc1757241, hpExp := Block60416.hpExp757241, ht := by decide },
  { original := ⟨60508, by norm_num⟩, p := 757259, hp := Block60416.hp757259, r := 285536, t := 170014, hrt := by decide, hc1 := Block60416.hc1757259, hpExp := Block60416.hpExp757259, ht := by decide },
  { original := ⟨60509, by norm_num⟩, p := 757271, hp := Block60416.hp757271, r := 47027, t := 620117, hrt := by decide, hc1 := Block60416.hc1757271, hpExp := Block60416.hpExp757271, ht := by decide },
  { original := ⟨60510, by norm_num⟩, p := 757271, hp := Block60416.hp757271, r := 437831, t := 532678, hrt := by decide, hc1 := Block60416.hc1757271, hpExp := Block60416.hpExp757271, ht := by decide },
  { original := ⟨60511, by norm_num⟩, p := 757271, hp := Block60416.hp757271, r := 481551, t := 361747, hrt := by decide, hc1 := Block60416.hc1757271, hpExp := Block60416.hpExp757271, ht := by decide },
  { original := ⟨60512, by norm_num⟩, p := 757291, hp := Block60416.hp757291, r := 363523, t := 314511, hrt := by decide, hc1 := Block60416.hc1757291, hpExp := Block60416.hpExp757291, ht := by decide },
  { original := ⟨60513, by norm_num⟩, p := 757307, hp := Block60416.hp757307, r := 624538, t := 60963, hrt := by decide, hc1 := Block60416.hc1757307, hpExp := Block60416.hpExp757307, ht := by decide },
  { original := ⟨60514, by norm_num⟩, p := 757319, hp := Block60416.hp757319, r := 676637, t := 637173, hrt := by decide, hc1 := Block60416.hc1757319, hpExp := Block60416.hpExp757319, ht := by decide },
  { original := ⟨60515, by norm_num⟩, p := 757327, hp := Block60416.hp757327, r := 370771, t := 669649, hrt := by decide, hc1 := Block60416.hc1757327, hpExp := Block60416.hpExp757327, ht := by decide },
  { original := ⟨60516, by norm_num⟩, p := 757331, hp := Block60416.hp757331, r := 274212, t := 219154, hrt := by decide, hc1 := Block60416.hc1757331, hpExp := Block60416.hpExp757331, ht := by decide },
  { original := ⟨60517, by norm_num⟩, p := 757343, hp := Block60416.hp757343, r := 381069, t := 95429, hrt := by decide, hc1 := Block60416.hc1757343, hpExp := Block60416.hpExp757343, ht := by decide },
  { original := ⟨60518, by norm_num⟩, p := 757363, hp := Block60416.hp757363, r := 21321, t := 570796, hrt := by decide, hc1 := Block60416.hc1757363, hpExp := Block60416.hpExp757363, ht := by decide },
  { original := ⟨60519, by norm_num⟩, p := 757363, hp := Block60416.hp757363, r := 531313, t := 276017, hrt := by decide, hc1 := Block60416.hc1757363, hpExp := Block60416.hpExp757363, ht := by decide },
  { original := ⟨60520, by norm_num⟩, p := 757363, hp := Block60416.hp757363, r := 631287, t := 667913, hrt := by decide, hc1 := Block60416.hc1757363, hpExp := Block60416.hpExp757363, ht := by decide },
  { original := ⟨60521, by norm_num⟩, p := 757381, hp := Block60416.hp757381, r := 407528, t := 601877, hrt := by decide, hc1 := Block60416.hc1757381, hpExp := Block60416.hpExp757381, ht := by decide },
  { original := ⟨60522, by norm_num⟩, p := 757387, hp := Block60416.hp757387, r := 156657, t := 379241, hrt := by decide, hc1 := Block60416.hc1757387, hpExp := Block60416.hpExp757387, ht := by decide },
  { original := ⟨60523, by norm_num⟩, p := 757387, hp := Block60416.hp757387, r := 187881, t := 271360, hrt := by decide, hc1 := Block60416.hc1757387, hpExp := Block60416.hpExp757387, ht := by decide },
  { original := ⟨60524, by norm_num⟩, p := 757387, hp := Block60416.hp757387, r := 270771, t := 106786, hrt := by decide, hc1 := Block60416.hc1757387, hpExp := Block60416.hpExp757387, ht := by decide },
  { original := ⟨60525, by norm_num⟩, p := 757417, hp := Block60416.hp757417, r := 410261, t := 315150, hrt := by decide, hc1 := Block60416.hc1757417, hpExp := Block60416.hpExp757417, ht := by decide },
  { original := ⟨60526, by norm_num⟩, p := 757417, hp := Block60416.hp757417, r := 700343, t := 753094, hrt := by decide, hc1 := Block60416.hc1757417, hpExp := Block60416.hpExp757417, ht := by decide },
  { original := ⟨60527, by norm_num⟩, p := 757417, hp := Block60416.hp757417, r := 706148, t := 446590, hrt := by decide, hc1 := Block60416.hc1757417, hpExp := Block60416.hpExp757417, ht := by decide },
  { original := ⟨60528, by norm_num⟩, p := 757433, hp := Block60416.hp757433, r := 44272, t := 461497, hrt := by decide, hc1 := Block60416.hc1757433, hpExp := Block60416.hpExp757433, ht := by decide },
  { original := ⟨60529, by norm_num⟩, p := 757457, hp := Block60416.hp757457, r := 130146, t := 289673, hrt := by decide, hc1 := Block60416.hc1757457, hpExp := Block60416.hpExp757457, ht := by decide },
  { original := ⟨60530, by norm_num⟩, p := 757457, hp := Block60416.hp757457, r := 145740, t := 147965, hrt := by decide, hc1 := Block60416.hc1757457, hpExp := Block60416.hpExp757457, ht := by decide },
  { original := ⟨60531, by norm_num⟩, p := 757457, hp := Block60416.hp757457, r := 658248, t := 319819, hrt := by decide, hc1 := Block60416.hc1757457, hpExp := Block60416.hpExp757457, ht := by decide },
  { original := ⟨60532, by norm_num⟩, p := 757481, hp := Block60416.hp757481, r := 684923, t := 386275, hrt := by decide, hc1 := Block60416.hc1757481, hpExp := Block60416.hpExp757481, ht := by decide },
  { original := ⟨60533, by norm_num⟩, p := 757487, hp := Block60416.hp757487, r := 101044, t := 308849, hrt := by decide, hc1 := Block60416.hc1757487, hpExp := Block60416.hpExp757487, ht := by decide },
  { original := ⟨60534, by norm_num⟩, p := 757487, hp := Block60416.hp757487, r := 130962, t := 648622, hrt := by decide, hc1 := Block60416.hc1757487, hpExp := Block60416.hpExp757487, ht := by decide },
  { original := ⟨60535, by norm_num⟩, p := 757487, hp := Block60416.hp757487, r := 537552, t := 557503, hrt := by decide, hc1 := Block60416.hc1757487, hpExp := Block60416.hpExp757487, ht := by decide },
  { original := ⟨60536, by norm_num⟩, p := 757513, hp := Block60416.hp757513, r := 354203, t := 521173, hrt := by decide, hc1 := Block60416.hc1757513, hpExp := Block60416.hpExp757513, ht := by decide },
  { original := ⟨60537, by norm_num⟩, p := 757517, hp := Block60416.hp757517, r := 2794, t := 497322, hrt := by decide, hc1 := Block60416.hc1757517, hpExp := Block60416.hpExp757517, ht := by decide },
  { original := ⟨60538, by norm_num⟩, p := 757543, hp := Block60416.hp757543, r := 117454, t := 269277, hrt := by decide, hc1 := Block60416.hc1757543, hpExp := Block60416.hpExp757543, ht := by decide },
  { original := ⟨60539, by norm_num⟩, p := 757543, hp := Block60416.hp757543, r := 134081, t := 347499, hrt := by decide, hc1 := Block60416.hc1757543, hpExp := Block60416.hpExp757543, ht := by decide },
  { original := ⟨60540, by norm_num⟩, p := 757543, hp := Block60416.hp757543, r := 562975, t := 140767, hrt := by decide, hc1 := Block60416.hc1757543, hpExp := Block60416.hpExp757543, ht := by decide },
  { original := ⟨60541, by norm_num⟩, p := 757553, hp := Block60416.hp757553, r := 302602, t := 476265, hrt := by decide, hc1 := Block60416.hc1757553, hpExp := Block60416.hpExp757553, ht := by decide },
  { original := ⟨60542, by norm_num⟩, p := 757553, hp := Block60416.hp757553, r := 634419, t := 136276, hrt := by decide, hc1 := Block60416.hc1757553, hpExp := Block60416.hpExp757553, ht := by decide },
  { original := ⟨60543, by norm_num⟩, p := 757553, hp := Block60416.hp757553, r := 692718, t := 145012, hrt := by decide, hc1 := Block60416.hc1757553, hpExp := Block60416.hpExp757553, ht := by decide },
  { original := ⟨60544, by norm_num⟩, p := 757577, hp := Block60416.hp757577, r := 692268, t := 332539, hrt := by decide, hc1 := Block60416.hc1757577, hpExp := Block60416.hpExp757577, ht := by decide },
  { original := ⟨60545, by norm_num⟩, p := 757579, hp := Block60416.hp757579, r := 25620, t := 523154, hrt := by decide, hc1 := Block60416.hc1757579, hpExp := Block60416.hpExp757579, ht := by decide },
  { original := ⟨60546, by norm_num⟩, p := 757579, hp := Block60416.hp757579, r := 576200, t := 32386, hrt := by decide, hc1 := Block60416.hc1757579, hpExp := Block60416.hpExp757579, ht := by decide },
  { original := ⟨60547, by norm_num⟩, p := 757579, hp := Block60416.hp757579, r := 677678, t := 202039, hrt := by decide, hc1 := Block60416.hc1757579, hpExp := Block60416.hpExp757579, ht := by decide },
  { original := ⟨60548, by norm_num⟩, p := 757583, hp := Block60416.hp757583, r := 449519, t := 188842, hrt := by decide, hc1 := Block60416.hc1757583, hpExp := Block60416.hpExp757583, ht := by decide },
  { original := ⟨60549, by norm_num⟩, p := 757651, hp := Block60416.hp757651, r := 595494, t := 309345, hrt := by decide, hc1 := Block60416.hc1757651, hpExp := Block60416.hpExp757651, ht := by decide },
  { original := ⟨60550, by norm_num⟩, p := 757693, hp := Block60416.hp757693, r := 591517, t := 511278, hrt := by decide, hc1 := Block60416.hc1757693, hpExp := Block60416.hpExp757693, ht := by decide },
  { original := ⟨60551, by norm_num⟩, p := 757711, hp := Block60416.hp757711, r := 593198, t := 505845, hrt := by decide, hc1 := Block60416.hc1757711, hpExp := Block60416.hpExp757711, ht := by decide },
  { original := ⟨60552, by norm_num⟩, p := 757751, hp := Block60416.hp757751, r := 319272, t := 498464, hrt := by decide, hc1 := Block60416.hc1757751, hpExp := Block60416.hpExp757751, ht := by decide },
  { original := ⟨60553, by norm_num⟩, p := 757793, hp := Block60416.hp757793, r := 7230, t := 673919, hrt := by decide, hc1 := Block60416.hc1757793, hpExp := Block60416.hpExp757793, ht := by decide },
  { original := ⟨60554, by norm_num⟩, p := 757811, hp := Block60416.hp757811, r := 479702, t := 205589, hrt := by decide, hc1 := Block60416.hc1757811, hpExp := Block60416.hpExp757811, ht := by decide },
  { original := ⟨60555, by norm_num⟩, p := 757819, hp := Block60416.hp757819, r := 392844, t := 157354, hrt := by decide, hc1 := Block60416.hc1757819, hpExp := Block60416.hpExp757819, ht := by decide },
  { original := ⟨60556, by norm_num⟩, p := 757829, hp := Block60416.hp757829, r := 293981, t := 179190, hrt := by decide, hc1 := Block60416.hc1757829, hpExp := Block60416.hpExp757829, ht := by decide },
  { original := ⟨60557, by norm_num⟩, p := 757829, hp := Block60416.hp757829, r := 352619, t := 214522, hrt := by decide, hc1 := Block60416.hc1757829, hpExp := Block60416.hpExp757829, ht := by decide },
  { original := ⟨60558, by norm_num⟩, p := 757829, hp := Block60416.hp757829, r := 494548, t := 364117, hrt := by decide, hc1 := Block60416.hc1757829, hpExp := Block60416.hpExp757829, ht := by decide },
  { original := ⟨60559, by norm_num⟩, p := 757879, hp := Block60416.hp757879, r := 566586, t := 52996, hrt := by decide, hc1 := Block60416.hc1757879, hpExp := Block60416.hpExp757879, ht := by decide },
  { original := ⟨60560, by norm_num⟩, p := 757909, hp := Block60416.hp757909, r := 96536, t := 698700, hrt := by decide, hc1 := Block60416.hc1757909, hpExp := Block60416.hpExp757909, ht := by decide },
  { original := ⟨60561, by norm_num⟩, p := 757927, hp := Block60416.hp757927, r := 184234, t := 269348, hrt := by decide, hc1 := Block60416.hc1757927, hpExp := Block60416.hpExp757927, ht := by decide },
  { original := ⟨60562, by norm_num⟩, p := 757943, hp := Block60416.hp757943, r := 494461, t := 351523, hrt := by decide, hc1 := Block60416.hc1757943, hpExp := Block60416.hpExp757943, ht := by decide },
  { original := ⟨60563, by norm_num⟩, p := 757951, hp := Block60416.hp757951, r := 492323, t := 263534, hrt := by decide, hc1 := Block60416.hc1757951, hpExp := Block60416.hpExp757951, ht := by decide },
  { original := ⟨60564, by norm_num⟩, p := 757997, hp := Block60416.hp757997, r := 472247, t := 290729, hrt := by decide, hc1 := Block60416.hc1757997, hpExp := Block60416.hpExp757997, ht := by decide },
  { original := ⟨60565, by norm_num⟩, p := 758003, hp := Block60416.hp758003, r := 141494, t := 408106, hrt := by decide, hc1 := Block60416.hc1758003, hpExp := Block60416.hpExp758003, ht := by decide },
  { original := ⟨60566, by norm_num⟩, p := 758053, hp := Block60416.hp758053, r := 615267, t := 80775, hrt := by decide, hc1 := Block60416.hc1758053, hpExp := Block60416.hpExp758053, ht := by decide },
  { original := ⟨60567, by norm_num⟩, p := 758071, hp := Block60416.hp758071, r := 195662, t := 323939, hrt := by decide, hc1 := Block60416.hc1758071, hpExp := Block60416.hpExp758071, ht := by decide },
  { original := ⟨60568, by norm_num⟩, p := 758071, hp := Block60416.hp758071, r := 709065, t := 356890, hrt := by decide, hc1 := Block60416.hc1758071, hpExp := Block60416.hpExp758071, ht := by decide },
  { original := ⟨60569, by norm_num⟩, p := 758071, hp := Block60416.hp758071, r := 716809, t := 77242, hrt := by decide, hc1 := Block60416.hc1758071, hpExp := Block60416.hpExp758071, ht := by decide },
  { original := ⟨60570, by norm_num⟩, p := 758083, hp := Block60416.hp758083, r := 254775, t := 353283, hrt := by decide, hc1 := Block60416.hc1758083, hpExp := Block60416.hpExp758083, ht := by decide },
  { original := ⟨60571, by norm_num⟩, p := 758101, hp := Block60416.hp758101, r := 314536, t := 222690, hrt := by decide, hc1 := Block60416.hc1758101, hpExp := Block60416.hpExp758101, ht := by decide },
  { original := ⟨60572, by norm_num⟩, p := 758111, hp := Block60416.hp758111, r := 621988, t := 602193, hrt := by decide, hc1 := Block60416.hc1758111, hpExp := Block60416.hpExp758111, ht := by decide },
  { original := ⟨60573, by norm_num⟩, p := 758137, hp := Block60416.hp758137, r := 95600, t := 743253, hrt := by decide, hc1 := Block60416.hc1758137, hpExp := Block60416.hpExp758137, ht := by decide },
  { original := ⟨60574, by norm_num⟩, p := 758141, hp := Block60416.hp758141, r := 738894, t := 493068, hrt := by decide, hc1 := Block60416.hc1758141, hpExp := Block60416.hpExp758141, ht := by decide },
  { original := ⟨60575, by norm_num⟩, p := 758159, hp := Block60416.hp758159, r := 636788, t := 602623, hrt := by decide, hc1 := Block60416.hc1758159, hpExp := Block60416.hpExp758159, ht := by decide },
  { original := ⟨60576, by norm_num⟩, p := 758179, hp := Block60416.hp758179, r := 149838, t := 358688, hrt := by decide, hc1 := Block60416.hc1758179, hpExp := Block60416.hpExp758179, ht := by decide },
  { original := ⟨60577, by norm_num⟩, p := 758179, hp := Block60416.hp758179, r := 200295, t := 400739, hrt := by decide, hc1 := Block60416.hc1758179, hpExp := Block60416.hpExp758179, ht := by decide },
  { original := ⟨60578, by norm_num⟩, p := 758179, hp := Block60416.hp758179, r := 518969, t := 756931, hrt := by decide, hc1 := Block60416.hc1758179, hpExp := Block60416.hpExp758179, ht := by decide },
  { original := ⟨60579, by norm_num⟩, p := 758227, hp := Block60416.hp758227, r := 111685, t := 148132, hrt := by decide, hc1 := Block60416.hc1758227, hpExp := Block60416.hpExp758227, ht := by decide },
  { original := ⟨60580, by norm_num⟩, p := 758231, hp := Block60416.hp758231, r := 167016, t := 31300, hrt := by decide, hc1 := Block60416.hc1758231, hpExp := Block60416.hpExp758231, ht := by decide },
  { original := ⟨60581, by norm_num⟩, p := 758231, hp := Block60416.hp758231, r := 324234, t := 33030, hrt := by decide, hc1 := Block60416.hc1758231, hpExp := Block60416.hpExp758231, ht := by decide },
  { original := ⟨60582, by norm_num⟩, p := 758231, hp := Block60416.hp758231, r := 434926, t := 693901, hrt := by decide, hc1 := Block60416.hc1758231, hpExp := Block60416.hpExp758231, ht := by decide },
  { original := ⟨60583, by norm_num⟩, p := 758243, hp := Block60416.hp758243, r := 740980, t := 756882, hrt := by decide, hc1 := Block60416.hc1758243, hpExp := Block60416.hpExp758243, ht := by decide },
  { original := ⟨60584, by norm_num⟩, p := 758267, hp := Block60416.hp758267, r := 225966, t := 118494, hrt := by decide, hc1 := Block60416.hc1758267, hpExp := Block60416.hpExp758267, ht := by decide },
  { original := ⟨60585, by norm_num⟩, p := 758269, hp := Block60416.hp758269, r := 261752, t := 53236, hrt := by decide, hc1 := Block60416.hc1758269, hpExp := Block60416.hpExp758269, ht := by decide },
  { original := ⟨60586, by norm_num⟩, p := 758273, hp := Block60416.hp758273, r := 2588, t := 580529, hrt := by decide, hc1 := Block60416.hc1758273, hpExp := Block60416.hpExp758273, ht := by decide },
  { original := ⟨60587, by norm_num⟩, p := 758279, hp := Block60416.hp758279, r := 69842, t := 45199, hrt := by decide, hc1 := Block60416.hc1758279, hpExp := Block60416.hpExp758279, ht := by decide },
  { original := ⟨60588, by norm_num⟩, p := 758339, hp := Block60416.hp758339, r := 73664, t := 434277, hrt := by decide, hc1 := Block60416.hc1758339, hpExp := Block60416.hpExp758339, ht := by decide },
  { original := ⟨60589, by norm_num⟩, p := 758339, hp := Block60416.hp758339, r := 281316, t := 31750, hrt := by decide, hc1 := Block60416.hc1758339, hpExp := Block60416.hpExp758339, ht := by decide },
  { original := ⟨60590, by norm_num⟩, p := 758339, hp := Block60416.hp758339, r := 316142, t := 292312, hrt := by decide, hc1 := Block60416.hc1758339, hpExp := Block60416.hpExp758339, ht := by decide },
  { original := ⟨60591, by norm_num⟩, p := 758363, hp := Block60416.hp758363, r := 183580, t := 131252, hrt := by decide, hc1 := Block60416.hc1758363, hpExp := Block60416.hpExp758363, ht := by decide },
  { original := ⟨60592, by norm_num⟩, p := 758393, hp := Block60416.hp758393, r := 6732, t := 150024, hrt := by decide, hc1 := Block60416.hc1758393, hpExp := Block60416.hpExp758393, ht := by decide },
  { original := ⟨60593, by norm_num⟩, p := 758431, hp := Block60416.hp758431, r := 63963, t := 185723, hrt := by decide, hc1 := Block60416.hc1758431, hpExp := Block60416.hpExp758431, ht := by decide },
  { original := ⟨60594, by norm_num⟩, p := 758431, hp := Block60416.hp758431, r := 252903, t := 675851, hrt := by decide, hc1 := Block60416.hc1758431, hpExp := Block60416.hpExp758431, ht := by decide },
  { original := ⟨60595, by norm_num⟩, p := 758431, hp := Block60416.hp758431, r := 438112, t := 655288, hrt := by decide, hc1 := Block60416.hc1758431, hpExp := Block60416.hpExp758431, ht := by decide },
  { original := ⟨60596, by norm_num⟩, p := 758441, hp := Block60416.hp758441, r := 239273, t := 258169, hrt := by decide, hc1 := Block60416.hc1758441, hpExp := Block60416.hpExp758441, ht := by decide },
  { original := ⟨60597, by norm_num⟩, p := 758441, hp := Block60416.hp758441, r := 300086, t := 132856, hrt := by decide, hc1 := Block60416.hc1758441, hpExp := Block60416.hpExp758441, ht := by decide },
  { original := ⟨60598, by norm_num⟩, p := 758441, hp := Block60416.hp758441, r := 661955, t := 367416, hrt := by decide, hc1 := Block60416.hc1758441, hpExp := Block60416.hpExp758441, ht := by decide },
  { original := ⟨60599, by norm_num⟩, p := 758453, hp := Block60416.hp758453, r := 392054, t := 556913, hrt := by decide, hc1 := Block60416.hc1758453, hpExp := Block60416.hpExp758453, ht := by decide },
  { original := ⟨60600, by norm_num⟩, p := 758501, hp := Block60416.hp758501, r := 36137, t := 300694, hrt := by decide, hc1 := Block60416.hc1758501, hpExp := Block60416.hpExp758501, ht := by decide },
  { original := ⟨60601, by norm_num⟩, p := 758503, hp := Block60416.hp758503, r := 256107, t := 69463, hrt := by decide, hc1 := Block60416.hc1758503, hpExp := Block60416.hpExp758503, ht := by decide },
  { original := ⟨60602, by norm_num⟩, p := 758519, hp := Block60416.hp758519, r := 359054, t := 176930, hrt := by decide, hc1 := Block60416.hc1758519, hpExp := Block60416.hpExp758519, ht := by decide },
  { original := ⟨60603, by norm_num⟩, p := 758561, hp := Block60416.hp758561, r := 502412, t := 551575, hrt := by decide, hc1 := Block60416.hc1758561, hpExp := Block60416.hpExp758561, ht := by decide },
  { original := ⟨60604, by norm_num⟩, p := 758561, hp := Block60416.hp758561, r := 600681, t := 720683, hrt := by decide, hc1 := Block60416.hc1758561, hpExp := Block60416.hpExp758561, ht := by decide },
  { original := ⟨60605, by norm_num⟩, p := 758561, hp := Block60416.hp758561, r := 654232, t := 244864, hrt := by decide, hc1 := Block60416.hc1758561, hpExp := Block60416.hpExp758561, ht := by decide },
  { original := ⟨60606, by norm_num⟩, p := 758617, hp := Block60416.hp758617, r := 150308, t := 604806, hrt := by decide, hc1 := Block60416.hc1758617, hpExp := Block60416.hpExp758617, ht := by decide },
  { original := ⟨60607, by norm_num⟩, p := 758617, hp := Block60416.hp758617, r := 179025, t := 599150, hrt := by decide, hc1 := Block60416.hc1758617, hpExp := Block60416.hpExp758617, ht := by decide },
  { original := ⟨60608, by norm_num⟩, p := 758617, hp := Block60416.hp758617, r := 448017, t := 313278, hrt := by decide, hc1 := Block60416.hc1758617, hpExp := Block60416.hpExp758617, ht := by decide },
  { original := ⟨60609, by norm_num⟩, p := 758629, hp := Block60416.hp758629, r := 233978, t := 338296, hrt := by decide, hc1 := Block60416.hc1758629, hpExp := Block60416.hpExp758629, ht := by decide },
  { original := ⟨60610, by norm_num⟩, p := 758633, hp := Block60416.hp758633, r := 45974, t := 312581, hrt := by decide, hc1 := Block60416.hc1758633, hpExp := Block60416.hpExp758633, ht := by decide },
  { original := ⟨60611, by norm_num⟩, p := 758671, hp := Block60416.hp758671, r := 176440, t := 349546, hrt := by decide, hc1 := Block60416.hc1758671, hpExp := Block60416.hpExp758671, ht := by decide },
  { original := ⟨60612, by norm_num⟩, p := 758687, hp := Block60416.hp758687, r := 466268, t := 398282, hrt := by decide, hc1 := Block60416.hc1758687, hpExp := Block60416.hpExp758687, ht := by decide },
  { original := ⟨60613, by norm_num⟩, p := 758707, hp := Block60416.hp758707, r := 152561, t := 592713, hrt := by decide, hc1 := Block60416.hc1758707, hpExp := Block60416.hpExp758707, ht := by decide },
  { original := ⟨60614, by norm_num⟩, p := 758711, hp := Block60416.hp758711, r := 274399, t := 292013, hrt := by decide, hc1 := Block60416.hc1758711, hpExp := Block60416.hpExp758711, ht := by decide },
  { original := ⟨60615, by norm_num⟩, p := 758713, hp := Block60416.hp758713, r := 390111, t := 591348, hrt := by decide, hc1 := Block60416.hc1758713, hpExp := Block60416.hpExp758713, ht := by decide },
  { original := ⟨60616, by norm_num⟩, p := 758713, hp := Block60416.hp758713, r := 390231, t := 269987, hrt := by decide, hc1 := Block60416.hc1758713, hpExp := Block60416.hpExp758713, ht := by decide },
  { original := ⟨60617, by norm_num⟩, p := 758713, hp := Block60416.hp758713, r := 704056, t := 656091, hrt := by decide, hc1 := Block60416.hc1758713, hpExp := Block60416.hpExp758713, ht := by decide },
  { original := ⟨60618, by norm_num⟩, p := 758729, hp := Block60416.hp758729, r := 447369, t := 671096, hrt := by decide, hc1 := Block60416.hc1758729, hpExp := Block60416.hpExp758729, ht := by decide },
  { original := ⟨60619, by norm_num⟩, p := 758731, hp := Block60416.hp758731, r := 340805, t := 571081, hrt := by decide, hc1 := Block60416.hc1758731, hpExp := Block60416.hpExp758731, ht := by decide },
  { original := ⟨60620, by norm_num⟩, p := 758741, hp := Block60416.hp758741, r := 217422, t := 605284, hrt := by decide, hc1 := Block60416.hc1758741, hpExp := Block60416.hpExp758741, ht := by decide },
  { original := ⟨60621, by norm_num⟩, p := 758743, hp := Block60416.hp758743, r := 231004, t := 253162, hrt := by decide, hc1 := Block60416.hc1758743, hpExp := Block60416.hpExp758743, ht := by decide },
  { original := ⟨60622, by norm_num⟩, p := 758743, hp := Block60416.hp758743, r := 364743, t := 127647, hrt := by decide, hc1 := Block60416.hc1758743, hpExp := Block60416.hpExp758743, ht := by decide },
  { original := ⟨60623, by norm_num⟩, p := 758743, hp := Block60416.hp758743, r := 459284, t := 377934, hrt := by decide, hc1 := Block60416.hc1758743, hpExp := Block60416.hpExp758743, ht := by decide },
  { original := ⟨60624, by norm_num⟩, p := 758753, hp := Block60416.hp758753, r := 352513, t := 484931, hrt := by decide, hc1 := Block60416.hc1758753, hpExp := Block60416.hpExp758753, ht := by decide },
  { original := ⟨60625, by norm_num⟩, p := 758767, hp := Block60416.hp758767, r := 183450, t := 248163, hrt := by decide, hc1 := Block60416.hc1758767, hpExp := Block60416.hpExp758767, ht := by decide },
  { original := ⟨60626, by norm_num⟩, p := 758767, hp := Block60416.hp758767, r := 202883, t := 372463, hrt := by decide, hc1 := Block60416.hc1758767, hpExp := Block60416.hpExp758767, ht := by decide },
  { original := ⟨60627, by norm_num⟩, p := 758767, hp := Block60416.hp758767, r := 407846, t := 138141, hrt := by decide, hc1 := Block60416.hc1758767, hpExp := Block60416.hpExp758767, ht := by decide },
  { original := ⟨60628, by norm_num⟩, p := 758789, hp := Block60416.hp758789, r := 49007, t := 713476, hrt := by decide, hc1 := Block60416.hc1758789, hpExp := Block60416.hpExp758789, ht := by decide },
  { original := ⟨60629, by norm_num⟩, p := 758851, hp := Block60416.hp758851, r := 404199, t := 305488, hrt := by decide, hc1 := Block60416.hc1758851, hpExp := Block60416.hpExp758851, ht := by decide },
  { original := ⟨60630, by norm_num⟩, p := 758887, hp := Block60416.hp758887, r := 120823, t := 647896, hrt := by decide, hc1 := Block60416.hc1758887, hpExp := Block60416.hpExp758887, ht := by decide },
  { original := ⟨60631, by norm_num⟩, p := 758887, hp := Block60416.hp758887, r := 550240, t := 202181, hrt := by decide, hc1 := Block60416.hc1758887, hpExp := Block60416.hpExp758887, ht := by decide },
  { original := ⟨60632, by norm_num⟩, p := 758887, hp := Block60416.hp758887, r := 677151, t := 667697, hrt := by decide, hc1 := Block60416.hc1758887, hpExp := Block60416.hpExp758887, ht := by decide },
  { original := ⟨60633, by norm_num⟩, p := 758893, hp := Block60416.hp758893, r := 539437, t := 128671, hrt := by decide, hc1 := Block60416.hc1758893, hpExp := Block60416.hpExp758893, ht := by decide },
  { original := ⟨60634, by norm_num⟩, p := 758899, hp := Block60416.hp758899, r := 417630, t := 88202, hrt := by decide, hc1 := Block60416.hc1758899, hpExp := Block60416.hpExp758899, ht := by decide },
  { original := ⟨60635, by norm_num⟩, p := 758929, hp := Block60416.hp758929, r := 382277, t := 223637, hrt := by decide, hc1 := Block60416.hc1758929, hpExp := Block60416.hpExp758929, ht := by decide },
  { original := ⟨60636, by norm_num⟩, p := 758957, hp := Block60416.hp758957, r := 679830, t := 12075, hrt := by decide, hc1 := Block60416.hc1758957, hpExp := Block60416.hpExp758957, ht := by decide },
  { original := ⟨60637, by norm_num⟩, p := 758969, hp := Block60416.hp758969, r := 509286, t := 626738, hrt := by decide, hc1 := Block60416.hc1758969, hpExp := Block60416.hpExp758969, ht := by decide },
  { original := ⟨60638, by norm_num⟩, p := 758971, hp := Block60416.hp758971, r := 357492, t := 664759, hrt := by decide, hc1 := Block60416.hc1758971, hpExp := Block60416.hpExp758971, ht := by decide },
  { original := ⟨60639, by norm_num⟩, p := 758987, hp := Block60416.hp758987, r := 203812, t := 438112, hrt := by decide, hc1 := Block60416.hc1758987, hpExp := Block60416.hpExp758987, ht := by decide },
  { original := ⟨60640, by norm_num⟩, p := 759001, hp := Block60416.hp759001, r := 60793, t := 110759, hrt := by decide, hc1 := Block60416.hc1759001, hpExp := Block60416.hpExp759001, ht := by decide },
  { original := ⟨60641, by norm_num⟩, p := 759001, hp := Block60416.hp759001, r := 570851, t := 483573, hrt := by decide, hc1 := Block60416.hc1759001, hpExp := Block60416.hpExp759001, ht := by decide },
  { original := ⟨60642, by norm_num⟩, p := 759001, hp := Block60416.hp759001, r := 728339, t := 164669, hrt := by decide, hc1 := Block60416.hc1759001, hpExp := Block60416.hpExp759001, ht := by decide },
  { original := ⟨60643, by norm_num⟩, p := 759029, hp := Block60416.hp759029, r := 24032, t := 472728, hrt := by decide, hc1 := Block60416.hc1759029, hpExp := Block60416.hpExp759029, ht := by decide },
  { original := ⟨60644, by norm_num⟩, p := 759029, hp := Block60416.hp759029, r := 579419, t := 550074, hrt := by decide, hc1 := Block60416.hc1759029, hpExp := Block60416.hpExp759029, ht := by decide },
  { original := ⟨60645, by norm_num⟩, p := 759029, hp := Block60416.hp759029, r := 672502, t := 495256, hrt := by decide, hc1 := Block60416.hc1759029, hpExp := Block60416.hpExp759029, ht := by decide },
  { original := ⟨60646, by norm_num⟩, p := 759047, hp := Block60416.hp759047, r := 19362, t := 647223, hrt := by decide, hc1 := Block60416.hc1759047, hpExp := Block60416.hpExp759047, ht := by decide },
  { original := ⟨60647, by norm_num⟩, p := 759047, hp := Block60416.hp759047, r := 335697, t := 270756, hrt := by decide, hc1 := Block60416.hc1759047, hpExp := Block60416.hpExp759047, ht := by decide },
  { original := ⟨60648, by norm_num⟩, p := 759047, hp := Block60416.hp759047, r := 480305, t := 600115, hrt := by decide, hc1 := Block60416.hc1759047, hpExp := Block60416.hpExp759047, ht := by decide },
  { original := ⟨60649, by norm_num⟩, p := 759089, hp := Block60416.hp759089, r := 278189, t := 57570, hrt := by decide, hc1 := Block60416.hc1759089, hpExp := Block60416.hpExp759089, ht := by decide },
  { original := ⟨60650, by norm_num⟩, p := 759089, hp := Block60416.hp759089, r := 394207, t := 249702, hrt := by decide, hc1 := Block60416.hc1759089, hpExp := Block60416.hpExp759089, ht := by decide },
  { original := ⟨60651, by norm_num⟩, p := 759089, hp := Block60416.hp759089, r := 687966, t := 451817, hrt := by decide, hc1 := Block60416.hc1759089, hpExp := Block60416.hpExp759089, ht := by decide },
  { original := ⟨60652, by norm_num⟩, p := 759131, hp := Block60416.hp759131, r := 357572, t := 615513, hrt := by decide, hc1 := Block60416.hc1759131, hpExp := Block60416.hpExp759131, ht := by decide },
  { original := ⟨60653, by norm_num⟩, p := 759173, hp := Block60416.hp759173, r := 58257, t := 51592, hrt := by decide, hc1 := Block60416.hc1759173, hpExp := Block60416.hpExp759173, ht := by decide },
  { original := ⟨60654, by norm_num⟩, p := 759181, hp := Block60416.hp759181, r := 44732, t := 295581, hrt := by decide, hc1 := Block60416.hc1759181, hpExp := Block60416.hpExp759181, ht := by decide },
  { original := ⟨60655, by norm_num⟩, p := 759181, hp := Block60416.hp759181, r := 364414, t := 176305, hrt := by decide, hc1 := Block60416.hc1759181, hpExp := Block60416.hpExp759181, ht := by decide },
  { original := ⟨60656, by norm_num⟩, p := 759181, hp := Block60416.hp759181, r := 371641, t := 287295, hrt := by decide, hc1 := Block60416.hc1759181, hpExp := Block60416.hpExp759181, ht := by decide },
  { original := ⟨60657, by norm_num⟩, p := 759193, hp := Block60416.hp759193, r := 233364, t := 148733, hrt := by decide, hc1 := Block60416.hc1759193, hpExp := Block60416.hpExp759193, ht := by decide },
  { original := ⟨60658, by norm_num⟩, p := 759223, hp := Block60416.hp759223, r := 19536, t := 47733, hrt := by decide, hc1 := Block60416.hc1759223, hpExp := Block60416.hpExp759223, ht := by decide },
  { original := ⟨60659, by norm_num⟩, p := 759229, hp := Block60416.hp759229, r := 110620, t := 531434, hrt := by decide, hc1 := Block60416.hc1759229, hpExp := Block60416.hpExp759229, ht := by decide },
  { original := ⟨60660, by norm_num⟩, p := 759263, hp := Block60416.hp759263, r := 218826, t := 390406, hrt := by decide, hc1 := Block60416.hc1759263, hpExp := Block60416.hpExp759263, ht := by decide },
  { original := ⟨60661, by norm_num⟩, p := 759293, hp := Block60416.hp759293, r := 92024, t := 33697, hrt := by decide, hc1 := Block60416.hc1759293, hpExp := Block60416.hpExp759293, ht := by decide },
  { original := ⟨60662, by norm_num⟩, p := 759293, hp := Block60416.hp759293, r := 105733, t := 300596, hrt := by decide, hc1 := Block60416.hc1759293, hpExp := Block60416.hpExp759293, ht := by decide },
  { original := ⟨60663, by norm_num⟩, p := 759293, hp := Block60416.hp759293, r := 180744, t := 425000, hrt := by decide, hc1 := Block60416.hc1759293, hpExp := Block60416.hpExp759293, ht := by decide },
  { original := ⟨60664, by norm_num⟩, p := 759313, hp := Block60416.hp759313, r := 559458, t := 654401, hrt := by decide, hc1 := Block60416.hc1759313, hpExp := Block60416.hpExp759313, ht := by decide },
  { original := ⟨60665, by norm_num⟩, p := 759329, hp := Block60416.hp759329, r := 459342, t := 315305, hrt := by decide, hc1 := Block60416.hc1759329, hpExp := Block60416.hpExp759329, ht := by decide },
  { original := ⟨60666, by norm_num⟩, p := 759371, hp := Block60416.hp759371, r := 13307, t := 298569, hrt := by decide, hc1 := Block60416.hc1759371, hpExp := Block60416.hpExp759371, ht := by decide },
  { original := ⟨60667, by norm_num⟩, p := 759377, hp := Block60416.hp759377, r := 354400, t := 282937, hrt := by decide, hc1 := Block60416.hc1759377, hpExp := Block60416.hpExp759377, ht := by decide },
  { original := ⟨60668, by norm_num⟩, p := 759377, hp := Block60416.hp759377, r := 595483, t := 377398, hrt := by decide, hc1 := Block60416.hc1759377, hpExp := Block60416.hpExp759377, ht := by decide },
  { original := ⟨60669, by norm_num⟩, p := 759377, hp := Block60416.hp759377, r := 650639, t := 99042, hrt := by decide, hc1 := Block60416.hc1759377, hpExp := Block60416.hpExp759377, ht := by decide },
  { original := ⟨60670, by norm_num⟩, p := 759397, hp := Block60416.hp759397, r := 46326, t := 380343, hrt := by decide, hc1 := Block60416.hc1759397, hpExp := Block60416.hpExp759397, ht := by decide },
  { original := ⟨60671, by norm_num⟩, p := 759401, hp := Block60416.hp759401, r := 414811, t := 371065, hrt := by decide, hc1 := Block60416.hc1759401, hpExp := Block60416.hpExp759401, ht := by decide },
  { original := ⟨60672, by norm_num⟩, p := 759401, hp := Block60416.hp759401, r := 613399, t := 325192, hrt := by decide, hc1 := Block60416.hc1759401, hpExp := Block60416.hpExp759401, ht := by decide },
  { original := ⟨60673, by norm_num⟩, p := 759401, hp := Block60416.hp759401, r := 668147, t := 63144, hrt := by decide, hc1 := Block60416.hc1759401, hpExp := Block60416.hpExp759401, ht := by decide },
  { original := ⟨60674, by norm_num⟩, p := 759463, hp := Block60416.hp759463, r := 637745, t := 471499, hrt := by decide, hc1 := Block60416.hc1759463, hpExp := Block60416.hpExp759463, ht := by decide },
  { original := ⟨60675, by norm_num⟩, p := 759467, hp := Block60416.hp759467, r := 357126, t := 251425, hrt := by decide, hc1 := Block60416.hc1759467, hpExp := Block60416.hpExp759467, ht := by decide },
  { original := ⟨60676, by norm_num⟩, p := 759491, hp := Block60416.hp759491, r := 544206, t := 260444, hrt := by decide, hc1 := Block60416.hc1759491, hpExp := Block60416.hpExp759491, ht := by decide },
  { original := ⟨60677, by norm_num⟩, p := 759503, hp := Block60416.hp759503, r := 371177, t := 325014, hrt := by decide, hc1 := Block60416.hc1759503, hpExp := Block60416.hpExp759503, ht := by decide },
  { original := ⟨60678, by norm_num⟩, p := 759547, hp := Block60416.hp759547, r := 83934, t := 513182, hrt := by decide, hc1 := Block60416.hc1759547, hpExp := Block60416.hpExp759547, ht := by decide },
  { original := ⟨60679, by norm_num⟩, p := 759559, hp := Block60416.hp759559, r := 170089, t := 258105, hrt := by decide, hc1 := Block60416.hc1759559, hpExp := Block60416.hpExp759559, ht := by decide },
  { original := ⟨60680, by norm_num⟩, p := 759569, hp := Block60416.hp759569, r := 97041, t := 603046, hrt := by decide, hc1 := Block60416.hc1759569, hpExp := Block60416.hpExp759569, ht := by decide },
  { original := ⟨60681, by norm_num⟩, p := 759571, hp := Block60416.hp759571, r := 262420, t := 331643, hrt := by decide, hc1 := Block60416.hc1759571, hpExp := Block60416.hpExp759571, ht := by decide },
  { original := ⟨60682, by norm_num⟩, p := 759589, hp := Block60416.hp759589, r := 123439, t := 668504, hrt := by decide, hc1 := Block60416.hc1759589, hpExp := Block60416.hpExp759589, ht := by decide },
  { original := ⟨60683, by norm_num⟩, p := 759599, hp := Block60416.hp759599, r := 505885, t := 590259, hrt := by decide, hc1 := Block60416.hc1759599, hpExp := Block60416.hpExp759599, ht := by decide },
  { original := ⟨60684, by norm_num⟩, p := 759617, hp := Block60416.hp759617, r := 217103, t := 562040, hrt := by decide, hc1 := Block60416.hc1759617, hpExp := Block60416.hpExp759617, ht := by decide },
  { original := ⟨60685, by norm_num⟩, p := 759617, hp := Block60416.hp759617, r := 371544, t := 745231, hrt := by decide, hc1 := Block60416.hc1759617, hpExp := Block60416.hpExp759617, ht := by decide },
  { original := ⟨60686, by norm_num⟩, p := 759617, hp := Block60416.hp759617, r := 545290, t := 211963, hrt := by decide, hc1 := Block60416.hc1759617, hpExp := Block60416.hpExp759617, ht := by decide },
  { original := ⟨60687, by norm_num⟩, p := 759623, hp := Block60416.hp759623, r := 182496, t := 477574, hrt := by decide, hc1 := Block60416.hc1759623, hpExp := Block60416.hpExp759623, ht := by decide },
  { original := ⟨60688, by norm_num⟩, p := 759631, hp := Block60416.hp759631, r := 317150, t := 111794, hrt := by decide, hc1 := Block60416.hc1759631, hpExp := Block60416.hpExp759631, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime60416 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert60416 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert60416_original : CertSeq 60416 cert60416 := by intro i; fin_cases i <;> rfl

theorem cert60416_rawRoot (i : Fin 256) : rawEval (cert60416 i).p (cert60416 i).r = 0 := by
  exact cert_rawRoot (cert60416 i)

@[simp] theorem prime60416_absNorm (i : Fin 256) :
    (prime60416 i).asIdeal.absNorm = (cert60416 i).p := by
  simp [prime60416]

@[simp] theorem prime60416_inertiaDeg (i : Fin 256) :
    (prime60416 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime60416]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert60416_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert60416_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime60416_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime60416_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
