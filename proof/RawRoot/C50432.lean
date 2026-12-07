import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block50432
theorem hp619169 : Nat.Prime 619169 := by norm_num
theorem hc1619169 : (K28Cubic.c1 : ZMod 619169) ≠ 0 := by decide
theorem hpExp619169 : ¬ 619169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 619169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp619187 : Nat.Prime 619187 := by norm_num
theorem hc1619187 : (K28Cubic.c1 : ZMod 619187) ≠ 0 := by decide
theorem hpExp619187 : ¬ 619187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 619187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp619189 : Nat.Prime 619189 := by norm_num
theorem hc1619189 : (K28Cubic.c1 : ZMod 619189) ≠ 0 := by decide
theorem hpExp619189 : ¬ 619189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 619189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp619207 : Nat.Prime 619207 := by norm_num
theorem hc1619207 : (K28Cubic.c1 : ZMod 619207) ≠ 0 := by decide
theorem hpExp619207 : ¬ 619207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 619207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp619247 : Nat.Prime 619247 := by norm_num
theorem hc1619247 : (K28Cubic.c1 : ZMod 619247) ≠ 0 := by decide
theorem hpExp619247 : ¬ 619247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 619247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp619253 : Nat.Prime 619253 := by norm_num
theorem hc1619253 : (K28Cubic.c1 : ZMod 619253) ≠ 0 := by decide
theorem hpExp619253 : ¬ 619253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 619253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp619273 : Nat.Prime 619273 := by norm_num
theorem hc1619273 : (K28Cubic.c1 : ZMod 619273) ≠ 0 := by decide
theorem hpExp619273 : ¬ 619273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 619273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp619279 : Nat.Prime 619279 := by norm_num
theorem hc1619279 : (K28Cubic.c1 : ZMod 619279) ≠ 0 := by decide
theorem hpExp619279 : ¬ 619279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 619279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp619303 : Nat.Prime 619303 := by norm_num
theorem hc1619303 : (K28Cubic.c1 : ZMod 619303) ≠ 0 := by decide
theorem hpExp619303 : ¬ 619303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 619303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp619309 : Nat.Prime 619309 := by norm_num
theorem hc1619309 : (K28Cubic.c1 : ZMod 619309) ≠ 0 := by decide
theorem hpExp619309 : ¬ 619309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 619309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp619313 : Nat.Prime 619313 := by norm_num
theorem hc1619313 : (K28Cubic.c1 : ZMod 619313) ≠ 0 := by decide
theorem hpExp619313 : ¬ 619313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 619313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp619331 : Nat.Prime 619331 := by norm_num
theorem hc1619331 : (K28Cubic.c1 : ZMod 619331) ≠ 0 := by decide
theorem hpExp619331 : ¬ 619331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 619331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp619363 : Nat.Prime 619363 := by norm_num
theorem hc1619363 : (K28Cubic.c1 : ZMod 619363) ≠ 0 := by decide
theorem hpExp619363 : ¬ 619363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 619363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp619373 : Nat.Prime 619373 := by norm_num
theorem hc1619373 : (K28Cubic.c1 : ZMod 619373) ≠ 0 := by decide
theorem hpExp619373 : ¬ 619373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 619373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp619397 : Nat.Prime 619397 := by norm_num
theorem hc1619397 : (K28Cubic.c1 : ZMod 619397) ≠ 0 := by decide
theorem hpExp619397 : ¬ 619397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 619397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp619471 : Nat.Prime 619471 := by norm_num
theorem hc1619471 : (K28Cubic.c1 : ZMod 619471) ≠ 0 := by decide
theorem hpExp619471 : ¬ 619471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 619471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp619537 : Nat.Prime 619537 := by norm_num
theorem hc1619537 : (K28Cubic.c1 : ZMod 619537) ≠ 0 := by decide
theorem hpExp619537 : ¬ 619537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 619537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp619561 : Nat.Prime 619561 := by norm_num
theorem hc1619561 : (K28Cubic.c1 : ZMod 619561) ≠ 0 := by decide
theorem hpExp619561 : ¬ 619561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 619561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp619573 : Nat.Prime 619573 := by norm_num
theorem hc1619573 : (K28Cubic.c1 : ZMod 619573) ≠ 0 := by decide
theorem hpExp619573 : ¬ 619573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 619573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp619583 : Nat.Prime 619583 := by norm_num
theorem hc1619583 : (K28Cubic.c1 : ZMod 619583) ≠ 0 := by decide
theorem hpExp619583 : ¬ 619583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 619583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp619589 : Nat.Prime 619589 := by norm_num
theorem hc1619589 : (K28Cubic.c1 : ZMod 619589) ≠ 0 := by decide
theorem hpExp619589 : ¬ 619589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 619589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp619613 : Nat.Prime 619613 := by norm_num
theorem hc1619613 : (K28Cubic.c1 : ZMod 619613) ≠ 0 := by decide
theorem hpExp619613 : ¬ 619613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 619613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp619621 : Nat.Prime 619621 := by norm_num
theorem hc1619621 : (K28Cubic.c1 : ZMod 619621) ≠ 0 := by decide
theorem hpExp619621 : ¬ 619621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 619621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp619657 : Nat.Prime 619657 := by norm_num
theorem hc1619657 : (K28Cubic.c1 : ZMod 619657) ≠ 0 := by decide
theorem hpExp619657 : ¬ 619657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 619657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp619687 : Nat.Prime 619687 := by norm_num
theorem hc1619687 : (K28Cubic.c1 : ZMod 619687) ≠ 0 := by decide
theorem hpExp619687 : ¬ 619687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 619687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp619693 : Nat.Prime 619693 := by norm_num
theorem hc1619693 : (K28Cubic.c1 : ZMod 619693) ≠ 0 := by decide
theorem hpExp619693 : ¬ 619693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 619693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp619739 : Nat.Prime 619739 := by norm_num
theorem hc1619739 : (K28Cubic.c1 : ZMod 619739) ≠ 0 := by decide
theorem hpExp619739 : ¬ 619739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 619739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp619741 : Nat.Prime 619741 := by norm_num
theorem hc1619741 : (K28Cubic.c1 : ZMod 619741) ≠ 0 := by decide
theorem hpExp619741 : ¬ 619741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 619741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp619753 : Nat.Prime 619753 := by norm_num
theorem hc1619753 : (K28Cubic.c1 : ZMod 619753) ≠ 0 := by decide
theorem hpExp619753 : ¬ 619753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 619753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp619763 : Nat.Prime 619763 := by norm_num
theorem hc1619763 : (K28Cubic.c1 : ZMod 619763) ≠ 0 := by decide
theorem hpExp619763 : ¬ 619763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 619763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp619771 : Nat.Prime 619771 := by norm_num
theorem hc1619771 : (K28Cubic.c1 : ZMod 619771) ≠ 0 := by decide
theorem hpExp619771 : ¬ 619771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 619771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp619807 : Nat.Prime 619807 := by norm_num
theorem hc1619807 : (K28Cubic.c1 : ZMod 619807) ≠ 0 := by decide
theorem hpExp619807 : ¬ 619807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 619807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp619811 : Nat.Prime 619811 := by norm_num
theorem hc1619811 : (K28Cubic.c1 : ZMod 619811) ≠ 0 := by decide
theorem hpExp619811 : ¬ 619811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 619811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp619813 : Nat.Prime 619813 := by norm_num
theorem hc1619813 : (K28Cubic.c1 : ZMod 619813) ≠ 0 := by decide
theorem hpExp619813 : ¬ 619813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 619813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp619819 : Nat.Prime 619819 := by norm_num
theorem hc1619819 : (K28Cubic.c1 : ZMod 619819) ≠ 0 := by decide
theorem hpExp619819 : ¬ 619819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 619819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp619831 : Nat.Prime 619831 := by norm_num
theorem hc1619831 : (K28Cubic.c1 : ZMod 619831) ≠ 0 := by decide
theorem hpExp619831 : ¬ 619831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 619831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp619849 : Nat.Prime 619849 := by norm_num
theorem hc1619849 : (K28Cubic.c1 : ZMod 619849) ≠ 0 := by decide
theorem hpExp619849 : ¬ 619849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 619849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp619867 : Nat.Prime 619867 := by norm_num
theorem hc1619867 : (K28Cubic.c1 : ZMod 619867) ≠ 0 := by decide
theorem hpExp619867 : ¬ 619867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 619867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp619897 : Nat.Prime 619897 := by norm_num
theorem hc1619897 : (K28Cubic.c1 : ZMod 619897) ≠ 0 := by decide
theorem hpExp619897 : ¬ 619897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 619897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp619967 : Nat.Prime 619967 := by norm_num
theorem hc1619967 : (K28Cubic.c1 : ZMod 619967) ≠ 0 := by decide
theorem hpExp619967 : ¬ 619967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 619967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp619981 : Nat.Prime 619981 := by norm_num
theorem hc1619981 : (K28Cubic.c1 : ZMod 619981) ≠ 0 := by decide
theorem hpExp619981 : ¬ 619981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 619981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp619987 : Nat.Prime 619987 := by norm_num
theorem hc1619987 : (K28Cubic.c1 : ZMod 619987) ≠ 0 := by decide
theorem hpExp619987 : ¬ 619987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 619987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp620029 : Nat.Prime 620029 := by norm_num
theorem hc1620029 : (K28Cubic.c1 : ZMod 620029) ≠ 0 := by decide
theorem hpExp620029 : ¬ 620029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 620029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp620033 : Nat.Prime 620033 := by norm_num
theorem hc1620033 : (K28Cubic.c1 : ZMod 620033) ≠ 0 := by decide
theorem hpExp620033 : ¬ 620033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 620033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp620051 : Nat.Prime 620051 := by norm_num
theorem hc1620051 : (K28Cubic.c1 : ZMod 620051) ≠ 0 := by decide
theorem hpExp620051 : ¬ 620051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 620051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp620117 : Nat.Prime 620117 := by norm_num
theorem hc1620117 : (K28Cubic.c1 : ZMod 620117) ≠ 0 := by decide
theorem hpExp620117 : ¬ 620117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 620117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp620171 : Nat.Prime 620171 := by norm_num
theorem hc1620171 : (K28Cubic.c1 : ZMod 620171) ≠ 0 := by decide
theorem hpExp620171 : ¬ 620171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 620171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp620183 : Nat.Prime 620183 := by norm_num
theorem hc1620183 : (K28Cubic.c1 : ZMod 620183) ≠ 0 := by decide
theorem hpExp620183 : ¬ 620183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 620183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp620197 : Nat.Prime 620197 := by norm_num
theorem hc1620197 : (K28Cubic.c1 : ZMod 620197) ≠ 0 := by decide
theorem hpExp620197 : ¬ 620197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 620197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp620201 : Nat.Prime 620201 := by norm_num
theorem hc1620201 : (K28Cubic.c1 : ZMod 620201) ≠ 0 := by decide
theorem hpExp620201 : ¬ 620201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 620201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp620251 : Nat.Prime 620251 := by norm_num
theorem hc1620251 : (K28Cubic.c1 : ZMod 620251) ≠ 0 := by decide
theorem hpExp620251 : ¬ 620251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 620251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp620297 : Nat.Prime 620297 := by norm_num
theorem hc1620297 : (K28Cubic.c1 : ZMod 620297) ≠ 0 := by decide
theorem hpExp620297 : ¬ 620297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 620297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp620303 : Nat.Prime 620303 := by norm_num
theorem hc1620303 : (K28Cubic.c1 : ZMod 620303) ≠ 0 := by decide
theorem hpExp620303 : ¬ 620303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 620303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp620317 : Nat.Prime 620317 := by norm_num
theorem hc1620317 : (K28Cubic.c1 : ZMod 620317) ≠ 0 := by decide
theorem hpExp620317 : ¬ 620317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 620317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp620329 : Nat.Prime 620329 := by norm_num
theorem hc1620329 : (K28Cubic.c1 : ZMod 620329) ≠ 0 := by decide
theorem hpExp620329 : ¬ 620329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 620329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp620363 : Nat.Prime 620363 := by norm_num
theorem hc1620363 : (K28Cubic.c1 : ZMod 620363) ≠ 0 := by decide
theorem hpExp620363 : ¬ 620363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 620363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp620383 : Nat.Prime 620383 := by norm_num
theorem hc1620383 : (K28Cubic.c1 : ZMod 620383) ≠ 0 := by decide
theorem hpExp620383 : ¬ 620383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 620383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp620393 : Nat.Prime 620393 := by norm_num
theorem hc1620393 : (K28Cubic.c1 : ZMod 620393) ≠ 0 := by decide
theorem hpExp620393 : ¬ 620393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 620393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp620401 : Nat.Prime 620401 := by norm_num
theorem hc1620401 : (K28Cubic.c1 : ZMod 620401) ≠ 0 := by decide
theorem hpExp620401 : ¬ 620401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 620401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp620429 : Nat.Prime 620429 := by norm_num
theorem hc1620429 : (K28Cubic.c1 : ZMod 620429) ≠ 0 := by decide
theorem hpExp620429 : ¬ 620429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 620429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp620461 : Nat.Prime 620461 := by norm_num
theorem hc1620461 : (K28Cubic.c1 : ZMod 620461) ≠ 0 := by decide
theorem hpExp620461 : ¬ 620461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 620461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp620467 : Nat.Prime 620467 := by norm_num
theorem hc1620467 : (K28Cubic.c1 : ZMod 620467) ≠ 0 := by decide
theorem hpExp620467 : ¬ 620467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 620467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp620507 : Nat.Prime 620507 := by norm_num
theorem hc1620507 : (K28Cubic.c1 : ZMod 620507) ≠ 0 := by decide
theorem hpExp620507 : ¬ 620507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 620507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp620519 : Nat.Prime 620519 := by norm_num
theorem hc1620519 : (K28Cubic.c1 : ZMod 620519) ≠ 0 := by decide
theorem hpExp620519 : ¬ 620519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 620519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp620549 : Nat.Prime 620549 := by norm_num
theorem hc1620549 : (K28Cubic.c1 : ZMod 620549) ≠ 0 := by decide
theorem hpExp620549 : ¬ 620549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 620549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp620561 : Nat.Prime 620561 := by norm_num
theorem hc1620561 : (K28Cubic.c1 : ZMod 620561) ≠ 0 := by decide
theorem hpExp620561 : ¬ 620561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 620561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp620567 : Nat.Prime 620567 := by norm_num
theorem hc1620567 : (K28Cubic.c1 : ZMod 620567) ≠ 0 := by decide
theorem hpExp620567 : ¬ 620567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 620567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp620579 : Nat.Prime 620579 := by norm_num
theorem hc1620579 : (K28Cubic.c1 : ZMod 620579) ≠ 0 := by decide
theorem hpExp620579 : ¬ 620579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 620579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp620603 : Nat.Prime 620603 := by norm_num
theorem hc1620603 : (K28Cubic.c1 : ZMod 620603) ≠ 0 := by decide
theorem hpExp620603 : ¬ 620603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 620603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp620639 : Nat.Prime 620639 := by norm_num
theorem hc1620639 : (K28Cubic.c1 : ZMod 620639) ≠ 0 := by decide
theorem hpExp620639 : ¬ 620639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 620639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp620647 : Nat.Prime 620647 := by norm_num
theorem hc1620647 : (K28Cubic.c1 : ZMod 620647) ≠ 0 := by decide
theorem hpExp620647 : ¬ 620647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 620647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp620657 : Nat.Prime 620657 := by norm_num
theorem hc1620657 : (K28Cubic.c1 : ZMod 620657) ≠ 0 := by decide
theorem hpExp620657 : ¬ 620657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 620657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp620663 : Nat.Prime 620663 := by norm_num
theorem hc1620663 : (K28Cubic.c1 : ZMod 620663) ≠ 0 := by decide
theorem hpExp620663 : ¬ 620663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 620663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp620689 : Nat.Prime 620689 := by norm_num
theorem hc1620689 : (K28Cubic.c1 : ZMod 620689) ≠ 0 := by decide
theorem hpExp620689 : ¬ 620689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 620689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp620693 : Nat.Prime 620693 := by norm_num
theorem hc1620693 : (K28Cubic.c1 : ZMod 620693) ≠ 0 := by decide
theorem hpExp620693 : ¬ 620693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 620693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp620717 : Nat.Prime 620717 := by norm_num
theorem hc1620717 : (K28Cubic.c1 : ZMod 620717) ≠ 0 := by decide
theorem hpExp620717 : ¬ 620717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 620717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp620759 : Nat.Prime 620759 := by norm_num
theorem hc1620759 : (K28Cubic.c1 : ZMod 620759) ≠ 0 := by decide
theorem hpExp620759 : ¬ 620759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 620759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp620771 : Nat.Prime 620771 := by norm_num
theorem hc1620771 : (K28Cubic.c1 : ZMod 620771) ≠ 0 := by decide
theorem hpExp620771 : ¬ 620771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 620771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp620773 : Nat.Prime 620773 := by norm_num
theorem hc1620773 : (K28Cubic.c1 : ZMod 620773) ≠ 0 := by decide
theorem hpExp620773 : ¬ 620773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 620773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp620813 : Nat.Prime 620813 := by norm_num
theorem hc1620813 : (K28Cubic.c1 : ZMod 620813) ≠ 0 := by decide
theorem hpExp620813 : ¬ 620813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 620813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp620827 : Nat.Prime 620827 := by norm_num
theorem hc1620827 : (K28Cubic.c1 : ZMod 620827) ≠ 0 := by decide
theorem hpExp620827 : ¬ 620827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 620827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp620869 : Nat.Prime 620869 := by norm_num
theorem hc1620869 : (K28Cubic.c1 : ZMod 620869) ≠ 0 := by decide
theorem hpExp620869 : ¬ 620869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 620869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp620887 : Nat.Prime 620887 := by norm_num
theorem hc1620887 : (K28Cubic.c1 : ZMod 620887) ≠ 0 := by decide
theorem hpExp620887 : ¬ 620887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 620887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp620909 : Nat.Prime 620909 := by norm_num
theorem hc1620909 : (K28Cubic.c1 : ZMod 620909) ≠ 0 := by decide
theorem hpExp620909 : ¬ 620909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 620909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp620929 : Nat.Prime 620929 := by norm_num
theorem hc1620929 : (K28Cubic.c1 : ZMod 620929) ≠ 0 := by decide
theorem hpExp620929 : ¬ 620929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 620929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp620981 : Nat.Prime 620981 := by norm_num
theorem hc1620981 : (K28Cubic.c1 : ZMod 620981) ≠ 0 := by decide
theorem hpExp620981 : ¬ 620981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 620981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp621013 : Nat.Prime 621013 := by norm_num
theorem hc1621013 : (K28Cubic.c1 : ZMod 621013) ≠ 0 := by decide
theorem hpExp621013 : ¬ 621013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 621013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp621017 : Nat.Prime 621017 := by norm_num
theorem hc1621017 : (K28Cubic.c1 : ZMod 621017) ≠ 0 := by decide
theorem hpExp621017 : ¬ 621017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 621017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp621031 : Nat.Prime 621031 := by norm_num
theorem hc1621031 : (K28Cubic.c1 : ZMod 621031) ≠ 0 := by decide
theorem hpExp621031 : ¬ 621031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 621031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp621043 : Nat.Prime 621043 := by norm_num
theorem hc1621043 : (K28Cubic.c1 : ZMod 621043) ≠ 0 := by decide
theorem hpExp621043 : ¬ 621043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 621043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp621083 : Nat.Prime 621083 := by norm_num
theorem hc1621083 : (K28Cubic.c1 : ZMod 621083) ≠ 0 := by decide
theorem hpExp621083 : ¬ 621083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 621083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp621097 : Nat.Prime 621097 := by norm_num
theorem hc1621097 : (K28Cubic.c1 : ZMod 621097) ≠ 0 := by decide
theorem hpExp621097 : ¬ 621097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 621097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp621113 : Nat.Prime 621113 := by norm_num
theorem hc1621113 : (K28Cubic.c1 : ZMod 621113) ≠ 0 := by decide
theorem hpExp621113 : ¬ 621113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 621113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp621133 : Nat.Prime 621133 := by norm_num
theorem hc1621133 : (K28Cubic.c1 : ZMod 621133) ≠ 0 := by decide
theorem hpExp621133 : ¬ 621133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 621133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp621217 : Nat.Prime 621217 := by norm_num
theorem hc1621217 : (K28Cubic.c1 : ZMod 621217) ≠ 0 := by decide
theorem hpExp621217 : ¬ 621217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 621217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp621227 : Nat.Prime 621227 := by norm_num
theorem hc1621227 : (K28Cubic.c1 : ZMod 621227) ≠ 0 := by decide
theorem hpExp621227 : ¬ 621227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 621227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp621239 : Nat.Prime 621239 := by norm_num
theorem hc1621239 : (K28Cubic.c1 : ZMod 621239) ≠ 0 := by decide
theorem hpExp621239 : ¬ 621239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 621239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp621259 : Nat.Prime 621259 := by norm_num
theorem hc1621259 : (K28Cubic.c1 : ZMod 621259) ≠ 0 := by decide
theorem hpExp621259 : ¬ 621259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 621259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp621289 : Nat.Prime 621289 := by norm_num
theorem hc1621289 : (K28Cubic.c1 : ZMod 621289) ≠ 0 := by decide
theorem hpExp621289 : ¬ 621289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 621289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp621301 : Nat.Prime 621301 := by norm_num
theorem hc1621301 : (K28Cubic.c1 : ZMod 621301) ≠ 0 := by decide
theorem hpExp621301 : ¬ 621301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 621301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp621317 : Nat.Prime 621317 := by norm_num
theorem hc1621317 : (K28Cubic.c1 : ZMod 621317) ≠ 0 := by decide
theorem hpExp621317 : ¬ 621317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 621317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp621337 : Nat.Prime 621337 := by norm_num
theorem hc1621337 : (K28Cubic.c1 : ZMod 621337) ≠ 0 := by decide
theorem hpExp621337 : ¬ 621337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 621337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp621343 : Nat.Prime 621343 := by norm_num
theorem hc1621343 : (K28Cubic.c1 : ZMod 621343) ≠ 0 := by decide
theorem hpExp621343 : ¬ 621343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 621343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp621359 : Nat.Prime 621359 := by norm_num
theorem hc1621359 : (K28Cubic.c1 : ZMod 621359) ≠ 0 := by decide
theorem hpExp621359 : ¬ 621359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 621359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp621371 : Nat.Prime 621371 := by norm_num
theorem hc1621371 : (K28Cubic.c1 : ZMod 621371) ≠ 0 := by decide
theorem hpExp621371 : ¬ 621371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 621371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp621389 : Nat.Prime 621389 := by norm_num
theorem hc1621389 : (K28Cubic.c1 : ZMod 621389) ≠ 0 := by decide
theorem hpExp621389 : ¬ 621389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 621389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp621427 : Nat.Prime 621427 := by norm_num
theorem hc1621427 : (K28Cubic.c1 : ZMod 621427) ≠ 0 := by decide
theorem hpExp621427 : ¬ 621427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 621427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp621431 : Nat.Prime 621431 := by norm_num
theorem hc1621431 : (K28Cubic.c1 : ZMod 621431) ≠ 0 := by decide
theorem hpExp621431 : ¬ 621431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 621431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp621443 : Nat.Prime 621443 := by norm_num
theorem hc1621443 : (K28Cubic.c1 : ZMod 621443) ≠ 0 := by decide
theorem hpExp621443 : ¬ 621443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 621443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp621451 : Nat.Prime 621451 := by norm_num
theorem hc1621451 : (K28Cubic.c1 : ZMod 621451) ≠ 0 := by decide
theorem hpExp621451 : ¬ 621451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 621451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp621461 : Nat.Prime 621461 := by norm_num
theorem hc1621461 : (K28Cubic.c1 : ZMod 621461) ≠ 0 := by decide
theorem hpExp621461 : ¬ 621461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 621461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp621473 : Nat.Prime 621473 := by norm_num
theorem hc1621473 : (K28Cubic.c1 : ZMod 621473) ≠ 0 := by decide
theorem hpExp621473 : ¬ 621473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 621473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp621583 : Nat.Prime 621583 := by norm_num
theorem hc1621583 : (K28Cubic.c1 : ZMod 621583) ≠ 0 := by decide
theorem hpExp621583 : ¬ 621583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 621583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp621611 : Nat.Prime 621611 := by norm_num
theorem hc1621611 : (K28Cubic.c1 : ZMod 621611) ≠ 0 := by decide
theorem hpExp621611 : ¬ 621611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 621611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp621617 : Nat.Prime 621617 := by norm_num
theorem hc1621617 : (K28Cubic.c1 : ZMod 621617) ≠ 0 := by decide
theorem hpExp621617 : ¬ 621617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 621617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp621629 : Nat.Prime 621629 := by norm_num
theorem hc1621629 : (K28Cubic.c1 : ZMod 621629) ≠ 0 := by decide
theorem hpExp621629 : ¬ 621629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 621629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp621631 : Nat.Prime 621631 := by norm_num
theorem hc1621631 : (K28Cubic.c1 : ZMod 621631) ≠ 0 := by decide
theorem hpExp621631 : ¬ 621631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 621631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp621641 : Nat.Prime 621641 := by norm_num
theorem hc1621641 : (K28Cubic.c1 : ZMod 621641) ≠ 0 := by decide
theorem hpExp621641 : ¬ 621641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 621641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp621671 : Nat.Prime 621671 := by norm_num
theorem hc1621671 : (K28Cubic.c1 : ZMod 621671) ≠ 0 := by decide
theorem hpExp621671 : ¬ 621671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 621671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp621679 : Nat.Prime 621679 := by norm_num
theorem hc1621679 : (K28Cubic.c1 : ZMod 621679) ≠ 0 := by decide
theorem hpExp621679 : ¬ 621679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 621679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp621701 : Nat.Prime 621701 := by norm_num
theorem hc1621701 : (K28Cubic.c1 : ZMod 621701) ≠ 0 := by decide
theorem hpExp621701 : ¬ 621701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 621701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp621721 : Nat.Prime 621721 := by norm_num
theorem hc1621721 : (K28Cubic.c1 : ZMod 621721) ≠ 0 := by decide
theorem hpExp621721 : ¬ 621721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 621721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp621739 : Nat.Prime 621739 := by norm_num
theorem hc1621739 : (K28Cubic.c1 : ZMod 621739) ≠ 0 := by decide
theorem hpExp621739 : ¬ 621739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 621739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp621749 : Nat.Prime 621749 := by norm_num
theorem hc1621749 : (K28Cubic.c1 : ZMod 621749) ≠ 0 := by decide
theorem hpExp621749 : ¬ 621749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 621749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp621769 : Nat.Prime 621769 := by norm_num
theorem hc1621769 : (K28Cubic.c1 : ZMod 621769) ≠ 0 := by decide
theorem hpExp621769 : ¬ 621769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 621769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp621779 : Nat.Prime 621779 := by norm_num
theorem hc1621779 : (K28Cubic.c1 : ZMod 621779) ≠ 0 := by decide
theorem hpExp621779 : ¬ 621779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 621779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp621821 : Nat.Prime 621821 := by norm_num
theorem hc1621821 : (K28Cubic.c1 : ZMod 621821) ≠ 0 := by decide
theorem hpExp621821 : ¬ 621821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 621821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp621833 : Nat.Prime 621833 := by norm_num
theorem hc1621833 : (K28Cubic.c1 : ZMod 621833) ≠ 0 := by decide
theorem hpExp621833 : ¬ 621833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 621833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp621869 : Nat.Prime 621869 := by norm_num
theorem hc1621869 : (K28Cubic.c1 : ZMod 621869) ≠ 0 := by decide
theorem hpExp621869 : ¬ 621869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 621869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp621893 : Nat.Prime 621893 := by norm_num
theorem hc1621893 : (K28Cubic.c1 : ZMod 621893) ≠ 0 := by decide
theorem hpExp621893 : ¬ 621893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 621893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp621923 : Nat.Prime 621923 := by norm_num
theorem hc1621923 : (K28Cubic.c1 : ZMod 621923) ≠ 0 := by decide
theorem hpExp621923 : ¬ 621923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 621923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp621937 : Nat.Prime 621937 := by norm_num
theorem hc1621937 : (K28Cubic.c1 : ZMod 621937) ≠ 0 := by decide
theorem hpExp621937 : ¬ 621937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 621937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp621983 : Nat.Prime 621983 := by norm_num
theorem hc1621983 : (K28Cubic.c1 : ZMod 621983) ≠ 0 := by decide
theorem hpExp621983 : ¬ 621983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 621983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp622019 : Nat.Prime 622019 := by norm_num
theorem hc1622019 : (K28Cubic.c1 : ZMod 622019) ≠ 0 := by decide
theorem hpExp622019 : ¬ 622019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 622019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp622043 : Nat.Prime 622043 := by norm_num
theorem hc1622043 : (K28Cubic.c1 : ZMod 622043) ≠ 0 := by decide
theorem hpExp622043 : ¬ 622043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 622043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp622049 : Nat.Prime 622049 := by norm_num
theorem hc1622049 : (K28Cubic.c1 : ZMod 622049) ≠ 0 := by decide
theorem hpExp622049 : ¬ 622049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 622049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp622051 : Nat.Prime 622051 := by norm_num
theorem hc1622051 : (K28Cubic.c1 : ZMod 622051) ≠ 0 := by decide
theorem hpExp622051 : ¬ 622051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 622051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp622067 : Nat.Prime 622067 := by norm_num
theorem hc1622067 : (K28Cubic.c1 : ZMod 622067) ≠ 0 := by decide
theorem hpExp622067 : ¬ 622067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 622067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp622073 : Nat.Prime 622073 := by norm_num
theorem hc1622073 : (K28Cubic.c1 : ZMod 622073) ≠ 0 := by decide
theorem hpExp622073 : ¬ 622073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 622073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp622091 : Nat.Prime 622091 := by norm_num
theorem hc1622091 : (K28Cubic.c1 : ZMod 622091) ≠ 0 := by decide
theorem hpExp622091 : ¬ 622091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 622091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp622103 : Nat.Prime 622103 := by norm_num
theorem hc1622103 : (K28Cubic.c1 : ZMod 622103) ≠ 0 := by decide
theorem hpExp622103 : ¬ 622103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 622103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp622123 : Nat.Prime 622123 := by norm_num
theorem hc1622123 : (K28Cubic.c1 : ZMod 622123) ≠ 0 := by decide
theorem hpExp622123 : ¬ 622123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 622123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp622129 : Nat.Prime 622129 := by norm_num
theorem hc1622129 : (K28Cubic.c1 : ZMod 622129) ≠ 0 := by decide
theorem hpExp622129 : ¬ 622129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 622129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp622133 : Nat.Prime 622133 := by norm_num
theorem hc1622133 : (K28Cubic.c1 : ZMod 622133) ≠ 0 := by decide
theorem hpExp622133 : ¬ 622133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 622133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp622151 : Nat.Prime 622151 := by norm_num
theorem hc1622151 : (K28Cubic.c1 : ZMod 622151) ≠ 0 := by decide
theorem hpExp622151 : ¬ 622151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 622151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp622177 : Nat.Prime 622177 := by norm_num
theorem hc1622177 : (K28Cubic.c1 : ZMod 622177) ≠ 0 := by decide
theorem hpExp622177 : ¬ 622177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 622177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp622189 : Nat.Prime 622189 := by norm_num
theorem hc1622189 : (K28Cubic.c1 : ZMod 622189) ≠ 0 := by decide
theorem hpExp622189 : ¬ 622189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 622189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp622241 : Nat.Prime 622241 := by norm_num
theorem hc1622241 : (K28Cubic.c1 : ZMod 622241) ≠ 0 := by decide
theorem hpExp622241 : ¬ 622241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 622241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp622313 : Nat.Prime 622313 := by norm_num
theorem hc1622313 : (K28Cubic.c1 : ZMod 622313) ≠ 0 := by decide
theorem hpExp622313 : ¬ 622313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 622313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp622331 : Nat.Prime 622331 := by norm_num
theorem hc1622331 : (K28Cubic.c1 : ZMod 622331) ≠ 0 := by decide
theorem hpExp622331 : ¬ 622331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 622331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp622333 : Nat.Prime 622333 := by norm_num
theorem hc1622333 : (K28Cubic.c1 : ZMod 622333) ≠ 0 := by decide
theorem hpExp622333 : ¬ 622333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 622333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp622351 : Nat.Prime 622351 := by norm_num
theorem hc1622351 : (K28Cubic.c1 : ZMod 622351) ≠ 0 := by decide
theorem hpExp622351 : ¬ 622351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 622351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp622367 : Nat.Prime 622367 := by norm_num
theorem hc1622367 : (K28Cubic.c1 : ZMod 622367) ≠ 0 := by decide
theorem hpExp622367 : ¬ 622367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 622367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp622397 : Nat.Prime 622397 := by norm_num
theorem hc1622397 : (K28Cubic.c1 : ZMod 622397) ≠ 0 := by decide
theorem hpExp622397 : ¬ 622397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 622397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp622399 : Nat.Prime 622399 := by norm_num
theorem hc1622399 : (K28Cubic.c1 : ZMod 622399) ≠ 0 := by decide
theorem hpExp622399 : ¬ 622399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 622399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp622481 : Nat.Prime 622481 := by norm_num
theorem hc1622481 : (K28Cubic.c1 : ZMod 622481) ≠ 0 := by decide
theorem hpExp622481 : ¬ 622481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 622481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp622483 : Nat.Prime 622483 := by norm_num
theorem hc1622483 : (K28Cubic.c1 : ZMod 622483) ≠ 0 := by decide
theorem hpExp622483 : ¬ 622483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 622483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp622493 : Nat.Prime 622493 := by norm_num
theorem hc1622493 : (K28Cubic.c1 : ZMod 622493) ≠ 0 := by decide
theorem hpExp622493 : ¬ 622493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 622493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp622513 : Nat.Prime 622513 := by norm_num
theorem hc1622513 : (K28Cubic.c1 : ZMod 622513) ≠ 0 := by decide
theorem hpExp622513 : ¬ 622513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 622513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp622519 : Nat.Prime 622519 := by norm_num
theorem hc1622519 : (K28Cubic.c1 : ZMod 622519) ≠ 0 := by decide
theorem hpExp622519 : ¬ 622519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 622519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp622529 : Nat.Prime 622529 := by norm_num
theorem hc1622529 : (K28Cubic.c1 : ZMod 622529) ≠ 0 := by decide
theorem hpExp622529 : ¬ 622529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 622529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp622547 : Nat.Prime 622547 := by norm_num
theorem hc1622547 : (K28Cubic.c1 : ZMod 622547) ≠ 0 := by decide
theorem hpExp622547 : ¬ 622547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 622547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp622549 : Nat.Prime 622549 := by norm_num
theorem hc1622549 : (K28Cubic.c1 : ZMod 622549) ≠ 0 := by decide
theorem hpExp622549 : ¬ 622549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 622549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp622561 : Nat.Prime 622561 := by norm_num
theorem hc1622561 : (K28Cubic.c1 : ZMod 622561) ≠ 0 := by decide
theorem hpExp622561 : ¬ 622561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 622561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp622603 : Nat.Prime 622603 := by norm_num
theorem hc1622603 : (K28Cubic.c1 : ZMod 622603) ≠ 0 := by decide
theorem hpExp622603 : ¬ 622603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 622603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp622607 : Nat.Prime 622607 := by norm_num
theorem hc1622607 : (K28Cubic.c1 : ZMod 622607) ≠ 0 := by decide
theorem hpExp622607 : ¬ 622607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 622607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp622613 : Nat.Prime 622613 := by norm_num
theorem hc1622613 : (K28Cubic.c1 : ZMod 622613) ≠ 0 := by decide
theorem hpExp622613 : ¬ 622613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 622613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp622619 : Nat.Prime 622619 := by norm_num
theorem hc1622619 : (K28Cubic.c1 : ZMod 622619) ≠ 0 := by decide
theorem hpExp622619 : ¬ 622619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 622619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp622621 : Nat.Prime 622621 := by norm_num
theorem hc1622621 : (K28Cubic.c1 : ZMod 622621) ≠ 0 := by decide
theorem hpExp622621 : ¬ 622621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 622621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp622639 : Nat.Prime 622639 := by norm_num
theorem hc1622639 : (K28Cubic.c1 : ZMod 622639) ≠ 0 := by decide
theorem hpExp622639 : ¬ 622639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 622639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp622669 : Nat.Prime 622669 := by norm_num
theorem hc1622669 : (K28Cubic.c1 : ZMod 622669) ≠ 0 := by decide
theorem hpExp622669 : ¬ 622669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 622669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp622723 : Nat.Prime 622723 := by norm_num
theorem hc1622723 : (K28Cubic.c1 : ZMod 622723) ≠ 0 := by decide
theorem hpExp622723 : ¬ 622723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 622723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp622751 : Nat.Prime 622751 := by norm_num
theorem hc1622751 : (K28Cubic.c1 : ZMod 622751) ≠ 0 := by decide
theorem hpExp622751 : ¬ 622751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 622751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp622777 : Nat.Prime 622777 := by norm_num
theorem hc1622777 : (K28Cubic.c1 : ZMod 622777) ≠ 0 := by decide
theorem hpExp622777 : ¬ 622777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 622777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp622793 : Nat.Prime 622793 := by norm_num
theorem hc1622793 : (K28Cubic.c1 : ZMod 622793) ≠ 0 := by decide
theorem hpExp622793 : ¬ 622793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 622793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp622813 : Nat.Prime 622813 := by norm_num
theorem hc1622813 : (K28Cubic.c1 : ZMod 622813) ≠ 0 := by decide
theorem hpExp622813 : ¬ 622813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 622813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp622849 : Nat.Prime 622849 := by norm_num
theorem hc1622849 : (K28Cubic.c1 : ZMod 622849) ≠ 0 := by decide
theorem hpExp622849 : ¬ 622849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 622849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp622861 : Nat.Prime 622861 := by norm_num
theorem hc1622861 : (K28Cubic.c1 : ZMod 622861) ≠ 0 := by decide
theorem hpExp622861 : ¬ 622861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 622861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block50432

/-- Raw-root certificates 50432 through 50687; original columns are stored explicitly. -/
def cert50432 : Fin 256 → RootCert := ![
  { original := ⟨50449, by norm_num⟩, p := 619169, hp := Block50432.hp619169, r := 43662, t := 400428, hrt := by decide, hc1 := Block50432.hc1619169, hpExp := Block50432.hpExp619169, ht := by decide },
  { original := ⟨50450, by norm_num⟩, p := 619187, hp := Block50432.hp619187, r := 96758, t := 101791, hrt := by decide, hc1 := Block50432.hc1619187, hpExp := Block50432.hpExp619187, ht := by decide },
  { original := ⟨50451, by norm_num⟩, p := 619187, hp := Block50432.hp619187, r := 447702, t := 5417, hrt := by decide, hc1 := Block50432.hc1619187, hpExp := Block50432.hpExp619187, ht := by decide },
  { original := ⟨50452, by norm_num⟩, p := 619187, hp := Block50432.hp619187, r := 597438, t := 511979, hrt := by decide, hc1 := Block50432.hc1619187, hpExp := Block50432.hpExp619187, ht := by decide },
  { original := ⟨50453, by norm_num⟩, p := 619189, hp := Block50432.hp619189, r := 431320, t := 153090, hrt := by decide, hc1 := Block50432.hc1619189, hpExp := Block50432.hpExp619189, ht := by decide },
  { original := ⟨50454, by norm_num⟩, p := 619207, hp := Block50432.hp619207, r := 121577, t := 282790, hrt := by decide, hc1 := Block50432.hc1619207, hpExp := Block50432.hpExp619207, ht := by decide },
  { original := ⟨50455, by norm_num⟩, p := 619207, hp := Block50432.hp619207, r := 437533, t := 281415, hrt := by decide, hc1 := Block50432.hc1619207, hpExp := Block50432.hpExp619207, ht := by decide },
  { original := ⟨50456, by norm_num⟩, p := 619207, hp := Block50432.hp619207, r := 505214, t := 55002, hrt := by decide, hc1 := Block50432.hc1619207, hpExp := Block50432.hpExp619207, ht := by decide },
  { original := ⟨50457, by norm_num⟩, p := 619247, hp := Block50432.hp619247, r := 182565, t := 407273, hrt := by decide, hc1 := Block50432.hc1619247, hpExp := Block50432.hpExp619247, ht := by decide },
  { original := ⟨50458, by norm_num⟩, p := 619253, hp := Block50432.hp619253, r := 17863, t := 248851, hrt := by decide, hc1 := Block50432.hc1619253, hpExp := Block50432.hpExp619253, ht := by decide },
  { original := ⟨50459, by norm_num⟩, p := 619273, hp := Block50432.hp619273, r := 62842, t := 577904, hrt := by decide, hc1 := Block50432.hc1619273, hpExp := Block50432.hpExp619273, ht := by decide },
  { original := ⟨50460, by norm_num⟩, p := 619273, hp := Block50432.hp619273, r := 242016, t := 79478, hrt := by decide, hc1 := Block50432.hc1619273, hpExp := Block50432.hpExp619273, ht := by decide },
  { original := ⟨50461, by norm_num⟩, p := 619273, hp := Block50432.hp619273, r := 586079, t := 581164, hrt := by decide, hc1 := Block50432.hc1619273, hpExp := Block50432.hpExp619273, ht := by decide },
  { original := ⟨50462, by norm_num⟩, p := 619279, hp := Block50432.hp619279, r := 141570, t := 251604, hrt := by decide, hc1 := Block50432.hc1619279, hpExp := Block50432.hpExp619279, ht := by decide },
  { original := ⟨50463, by norm_num⟩, p := 619303, hp := Block50432.hp619303, r := 110464, t := 37721, hrt := by decide, hc1 := Block50432.hc1619303, hpExp := Block50432.hpExp619303, ht := by decide },
  { original := ⟨50464, by norm_num⟩, p := 619309, hp := Block50432.hp619309, r := 339890, t := 463591, hrt := by decide, hc1 := Block50432.hc1619309, hpExp := Block50432.hpExp619309, ht := by decide },
  { original := ⟨50465, by norm_num⟩, p := 619313, hp := Block50432.hp619313, r := 91086, t := 18151, hrt := by decide, hc1 := Block50432.hc1619313, hpExp := Block50432.hpExp619313, ht := by decide },
  { original := ⟨50466, by norm_num⟩, p := 619313, hp := Block50432.hp619313, r := 251841, t := 258608, hrt := by decide, hc1 := Block50432.hc1619313, hpExp := Block50432.hpExp619313, ht := by decide },
  { original := ⟨50467, by norm_num⟩, p := 619313, hp := Block50432.hp619313, r := 372560, t := 342554, hrt := by decide, hc1 := Block50432.hc1619313, hpExp := Block50432.hpExp619313, ht := by decide },
  { original := ⟨50468, by norm_num⟩, p := 619331, hp := Block50432.hp619331, r := 577472, t := 603522, hrt := by decide, hc1 := Block50432.hc1619331, hpExp := Block50432.hpExp619331, ht := by decide },
  { original := ⟨50469, by norm_num⟩, p := 619363, hp := Block50432.hp619363, r := 554925, t := 43555, hrt := by decide, hc1 := Block50432.hc1619363, hpExp := Block50432.hpExp619363, ht := by decide },
  { original := ⟨50470, by norm_num⟩, p := 619373, hp := Block50432.hp619373, r := 9611, t := 554178, hrt := by decide, hc1 := Block50432.hc1619373, hpExp := Block50432.hpExp619373, ht := by decide },
  { original := ⟨50471, by norm_num⟩, p := 619397, hp := Block50432.hp619397, r := 349824, t := 285587, hrt := by decide, hc1 := Block50432.hc1619397, hpExp := Block50432.hpExp619397, ht := by decide },
  { original := ⟨50472, by norm_num⟩, p := 619471, hp := Block50432.hp619471, r := 574984, t := 189241, hrt := by decide, hc1 := Block50432.hc1619471, hpExp := Block50432.hpExp619471, ht := by decide },
  { original := ⟨50473, by norm_num⟩, p := 619537, hp := Block50432.hp619537, r := 547190, t := 8259, hrt := by decide, hc1 := Block50432.hc1619537, hpExp := Block50432.hpExp619537, ht := by decide },
  { original := ⟨50474, by norm_num⟩, p := 619561, hp := Block50432.hp619561, r := 132958, t := 229755, hrt := by decide, hc1 := Block50432.hc1619561, hpExp := Block50432.hpExp619561, ht := by decide },
  { original := ⟨50475, by norm_num⟩, p := 619573, hp := Block50432.hp619573, r := 200999, t := 213214, hrt := by decide, hc1 := Block50432.hc1619573, hpExp := Block50432.hpExp619573, ht := by decide },
  { original := ⟨50476, by norm_num⟩, p := 619573, hp := Block50432.hp619573, r := 403285, t := 41359, hrt := by decide, hc1 := Block50432.hc1619573, hpExp := Block50432.hpExp619573, ht := by decide },
  { original := ⟨50477, by norm_num⟩, p := 619573, hp := Block50432.hp619573, r := 611524, t := 365000, hrt := by decide, hc1 := Block50432.hc1619573, hpExp := Block50432.hpExp619573, ht := by decide },
  { original := ⟨50478, by norm_num⟩, p := 619583, hp := Block50432.hp619583, r := 76878, t := 311631, hrt := by decide, hc1 := Block50432.hc1619583, hpExp := Block50432.hpExp619583, ht := by decide },
  { original := ⟨50479, by norm_num⟩, p := 619589, hp := Block50432.hp619589, r := 613789, t := 357604, hrt := by decide, hc1 := Block50432.hc1619589, hpExp := Block50432.hpExp619589, ht := by decide },
  { original := ⟨50480, by norm_num⟩, p := 619613, hp := Block50432.hp619613, r := 603868, t := 614937, hrt := by decide, hc1 := Block50432.hc1619613, hpExp := Block50432.hpExp619613, ht := by decide },
  { original := ⟨50481, by norm_num⟩, p := 619621, hp := Block50432.hp619621, r := 293461, t := 457797, hrt := by decide, hc1 := Block50432.hc1619621, hpExp := Block50432.hpExp619621, ht := by decide },
  { original := ⟨50482, by norm_num⟩, p := 619657, hp := Block50432.hp619657, r := 65659, t := 304052, hrt := by decide, hc1 := Block50432.hc1619657, hpExp := Block50432.hpExp619657, ht := by decide },
  { original := ⟨50483, by norm_num⟩, p := 619687, hp := Block50432.hp619687, r := 163494, t := 385675, hrt := by decide, hc1 := Block50432.hc1619687, hpExp := Block50432.hpExp619687, ht := by decide },
  { original := ⟨50484, by norm_num⟩, p := 619687, hp := Block50432.hp619687, r := 172959, t := 586143, hrt := by decide, hc1 := Block50432.hc1619687, hpExp := Block50432.hpExp619687, ht := by decide },
  { original := ⟨50485, by norm_num⟩, p := 619687, hp := Block50432.hp619687, r := 485773, t := 267556, hrt := by decide, hc1 := Block50432.hc1619687, hpExp := Block50432.hpExp619687, ht := by decide },
  { original := ⟨50486, by norm_num⟩, p := 619693, hp := Block50432.hp619693, r := 112660, t := 502432, hrt := by decide, hc1 := Block50432.hc1619693, hpExp := Block50432.hpExp619693, ht := by decide },
  { original := ⟨50487, by norm_num⟩, p := 619693, hp := Block50432.hp619693, r := 137583, t := 484977, hrt := by decide, hc1 := Block50432.hc1619693, hpExp := Block50432.hpExp619693, ht := by decide },
  { original := ⟨50488, by norm_num⟩, p := 619693, hp := Block50432.hp619693, r := 356663, t := 251977, hrt := by decide, hc1 := Block50432.hc1619693, hpExp := Block50432.hpExp619693, ht := by decide },
  { original := ⟨50489, by norm_num⟩, p := 619739, hp := Block50432.hp619739, r := 211414, t := 442733, hrt := by decide, hc1 := Block50432.hc1619739, hpExp := Block50432.hpExp619739, ht := by decide },
  { original := ⟨50490, by norm_num⟩, p := 619739, hp := Block50432.hp619739, r := 256591, t := 132433, hrt := by decide, hc1 := Block50432.hc1619739, hpExp := Block50432.hpExp619739, ht := by decide },
  { original := ⟨50491, by norm_num⟩, p := 619739, hp := Block50432.hp619739, r := 275614, t := 44573, hrt := by decide, hc1 := Block50432.hc1619739, hpExp := Block50432.hpExp619739, ht := by decide },
  { original := ⟨50492, by norm_num⟩, p := 619741, hp := Block50432.hp619741, r := 82110, t := 140698, hrt := by decide, hc1 := Block50432.hc1619741, hpExp := Block50432.hpExp619741, ht := by decide },
  { original := ⟨50493, by norm_num⟩, p := 619753, hp := Block50432.hp619753, r := 470101, t := 2441, hrt := by decide, hc1 := Block50432.hc1619753, hpExp := Block50432.hpExp619753, ht := by decide },
  { original := ⟨50494, by norm_num⟩, p := 619763, hp := Block50432.hp619763, r := 493483, t := 189022, hrt := by decide, hc1 := Block50432.hc1619763, hpExp := Block50432.hpExp619763, ht := by decide },
  { original := ⟨50495, by norm_num⟩, p := 619771, hp := Block50432.hp619771, r := 605408, t := 26828, hrt := by decide, hc1 := Block50432.hc1619771, hpExp := Block50432.hpExp619771, ht := by decide },
  { original := ⟨50496, by norm_num⟩, p := 619807, hp := Block50432.hp619807, r := 250547, t := 81825, hrt := by decide, hc1 := Block50432.hc1619807, hpExp := Block50432.hpExp619807, ht := by decide },
  { original := ⟨50497, by norm_num⟩, p := 619811, hp := Block50432.hp619811, r := 315384, t := 420658, hrt := by decide, hc1 := Block50432.hc1619811, hpExp := Block50432.hpExp619811, ht := by decide },
  { original := ⟨50498, by norm_num⟩, p := 619813, hp := Block50432.hp619813, r := 111438, t := 452581, hrt := by decide, hc1 := Block50432.hc1619813, hpExp := Block50432.hpExp619813, ht := by decide },
  { original := ⟨50499, by norm_num⟩, p := 619813, hp := Block50432.hp619813, r := 116298, t := 474701, hrt := by decide, hc1 := Block50432.hc1619813, hpExp := Block50432.hpExp619813, ht := by decide },
  { original := ⟨50500, by norm_num⟩, p := 619813, hp := Block50432.hp619813, r := 464507, t := 312344, hrt := by decide, hc1 := Block50432.hc1619813, hpExp := Block50432.hpExp619813, ht := by decide },
  { original := ⟨50501, by norm_num⟩, p := 619819, hp := Block50432.hp619819, r := 204763, t := 209849, hrt := by decide, hc1 := Block50432.hc1619819, hpExp := Block50432.hpExp619819, ht := by decide },
  { original := ⟨50502, by norm_num⟩, p := 619819, hp := Block50432.hp619819, r := 461977, t := 251480, hrt := by decide, hc1 := Block50432.hc1619819, hpExp := Block50432.hpExp619819, ht := by decide },
  { original := ⟨50503, by norm_num⟩, p := 619819, hp := Block50432.hp619819, r := 475284, t := 158490, hrt := by decide, hc1 := Block50432.hc1619819, hpExp := Block50432.hpExp619819, ht := by decide },
  { original := ⟨50504, by norm_num⟩, p := 619831, hp := Block50432.hp619831, r := 569002, t := 39581, hrt := by decide, hc1 := Block50432.hc1619831, hpExp := Block50432.hpExp619831, ht := by decide },
  { original := ⟨50505, by norm_num⟩, p := 619849, hp := Block50432.hp619849, r := 602197, t := 424940, hrt := by decide, hc1 := Block50432.hc1619849, hpExp := Block50432.hpExp619849, ht := by decide },
  { original := ⟨50506, by norm_num⟩, p := 619867, hp := Block50432.hp619867, r := 512118, t := 67379, hrt := by decide, hc1 := Block50432.hc1619867, hpExp := Block50432.hpExp619867, ht := by decide },
  { original := ⟨50507, by norm_num⟩, p := 619897, hp := Block50432.hp619897, r := 427947, t := 2794, hrt := by decide, hc1 := Block50432.hc1619897, hpExp := Block50432.hpExp619897, ht := by decide },
  { original := ⟨50508, by norm_num⟩, p := 619967, hp := Block50432.hp619967, r := 95305, t := 145178, hrt := by decide, hc1 := Block50432.hc1619967, hpExp := Block50432.hpExp619967, ht := by decide },
  { original := ⟨50509, by norm_num⟩, p := 619967, hp := Block50432.hp619967, r := 554724, t := 460571, hrt := by decide, hc1 := Block50432.hc1619967, hpExp := Block50432.hpExp619967, ht := by decide },
  { original := ⟨50510, by norm_num⟩, p := 619967, hp := Block50432.hp619967, r := 579312, t := 14218, hrt := by decide, hc1 := Block50432.hc1619967, hpExp := Block50432.hpExp619967, ht := by decide },
  { original := ⟨50511, by norm_num⟩, p := 619981, hp := Block50432.hp619981, r := 318425, t := 323080, hrt := by decide, hc1 := Block50432.hc1619981, hpExp := Block50432.hpExp619981, ht := by decide },
  { original := ⟨50512, by norm_num⟩, p := 619987, hp := Block50432.hp619987, r := 111542, t := 497963, hrt := by decide, hc1 := Block50432.hc1619987, hpExp := Block50432.hpExp619987, ht := by decide },
  { original := ⟨50513, by norm_num⟩, p := 619987, hp := Block50432.hp619987, r := 376168, t := 463897, hrt := by decide, hc1 := Block50432.hc1619987, hpExp := Block50432.hpExp619987, ht := by decide },
  { original := ⟨50514, by norm_num⟩, p := 619987, hp := Block50432.hp619987, r := 400316, t := 278114, hrt := by decide, hc1 := Block50432.hc1619987, hpExp := Block50432.hpExp619987, ht := by decide },
  { original := ⟨50515, by norm_num⟩, p := 620029, hp := Block50432.hp620029, r := 18232, t := 269801, hrt := by decide, hc1 := Block50432.hc1620029, hpExp := Block50432.hpExp620029, ht := by decide },
  { original := ⟨50516, by norm_num⟩, p := 620033, hp := Block50432.hp620033, r := 355269, t := 558229, hrt := by decide, hc1 := Block50432.hc1620033, hpExp := Block50432.hpExp620033, ht := by decide },
  { original := ⟨50517, by norm_num⟩, p := 620051, hp := Block50432.hp620051, r := 440237, t := 516959, hrt := by decide, hc1 := Block50432.hc1620051, hpExp := Block50432.hpExp620051, ht := by decide },
  { original := ⟨50518, by norm_num⟩, p := 620117, hp := Block50432.hp620117, r := 176692, t := 216952, hrt := by decide, hc1 := Block50432.hc1620117, hpExp := Block50432.hpExp620117, ht := by decide },
  { original := ⟨50519, by norm_num⟩, p := 620171, hp := Block50432.hp620171, r := 76318, t := 556793, hrt := by decide, hc1 := Block50432.hc1620171, hpExp := Block50432.hpExp620171, ht := by decide },
  { original := ⟨50520, by norm_num⟩, p := 620171, hp := Block50432.hp620171, r := 197110, t := 432480, hrt := by decide, hc1 := Block50432.hc1620171, hpExp := Block50432.hpExp620171, ht := by decide },
  { original := ⟨50521, by norm_num⟩, p := 620171, hp := Block50432.hp620171, r := 325680, t := 251069, hrt := by decide, hc1 := Block50432.hc1620171, hpExp := Block50432.hpExp620171, ht := by decide },
  { original := ⟨50522, by norm_num⟩, p := 620183, hp := Block50432.hp620183, r := 335604, t := 600150, hrt := by decide, hc1 := Block50432.hc1620183, hpExp := Block50432.hpExp620183, ht := by decide },
  { original := ⟨50523, by norm_num⟩, p := 620197, hp := Block50432.hp620197, r := 51482, t := 88660, hrt := by decide, hc1 := Block50432.hc1620197, hpExp := Block50432.hpExp620197, ht := by decide },
  { original := ⟨50524, by norm_num⟩, p := 620201, hp := Block50432.hp620201, r := 387542, t := 594207, hrt := by decide, hc1 := Block50432.hc1620201, hpExp := Block50432.hpExp620201, ht := by decide },
  { original := ⟨50525, by norm_num⟩, p := 620251, hp := Block50432.hp620251, r := 577769, t := 337873, hrt := by decide, hc1 := Block50432.hc1620251, hpExp := Block50432.hpExp620251, ht := by decide },
  { original := ⟨50526, by norm_num⟩, p := 620297, hp := Block50432.hp620297, r := 15039, t := 80618, hrt := by decide, hc1 := Block50432.hc1620297, hpExp := Block50432.hpExp620297, ht := by decide },
  { original := ⟨50527, by norm_num⟩, p := 620303, hp := Block50432.hp620303, r := 299094, t := 515130, hrt := by decide, hc1 := Block50432.hc1620303, hpExp := Block50432.hpExp620303, ht := by decide },
  { original := ⟨50528, by norm_num⟩, p := 620317, hp := Block50432.hp620317, r := 34191, t := 387543, hrt := by decide, hc1 := Block50432.hc1620317, hpExp := Block50432.hpExp620317, ht := by decide },
  { original := ⟨50529, by norm_num⟩, p := 620317, hp := Block50432.hp620317, r := 399865, t := 540710, hrt := by decide, hc1 := Block50432.hc1620317, hpExp := Block50432.hpExp620317, ht := by decide },
  { original := ⟨50530, by norm_num⟩, p := 620317, hp := Block50432.hp620317, r := 592355, t := 312381, hrt := by decide, hc1 := Block50432.hc1620317, hpExp := Block50432.hpExp620317, ht := by decide },
  { original := ⟨50531, by norm_num⟩, p := 620329, hp := Block50432.hp620329, r := 88250, t := 242915, hrt := by decide, hc1 := Block50432.hc1620329, hpExp := Block50432.hpExp620329, ht := by decide },
  { original := ⟨50532, by norm_num⟩, p := 620363, hp := Block50432.hp620363, r := 170058, t := 114699, hrt := by decide, hc1 := Block50432.hc1620363, hpExp := Block50432.hpExp620363, ht := by decide },
  { original := ⟨50533, by norm_num⟩, p := 620383, hp := Block50432.hp620383, r := 248420, t := 322076, hrt := by decide, hc1 := Block50432.hc1620383, hpExp := Block50432.hpExp620383, ht := by decide },
  { original := ⟨50534, by norm_num⟩, p := 620393, hp := Block50432.hp620393, r := 201864, t := 379584, hrt := by decide, hc1 := Block50432.hc1620393, hpExp := Block50432.hpExp620393, ht := by decide },
  { original := ⟨50535, by norm_num⟩, p := 620401, hp := Block50432.hp620401, r := 348644, t := 140312, hrt := by decide, hc1 := Block50432.hc1620401, hpExp := Block50432.hpExp620401, ht := by decide },
  { original := ⟨50536, by norm_num⟩, p := 620429, hp := Block50432.hp620429, r := 444584, t := 586344, hrt := by decide, hc1 := Block50432.hc1620429, hpExp := Block50432.hpExp620429, ht := by decide },
  { original := ⟨50537, by norm_num⟩, p := 620461, hp := Block50432.hp620461, r := 248162, t := 242696, hrt := by decide, hc1 := Block50432.hc1620461, hpExp := Block50432.hpExp620461, ht := by decide },
  { original := ⟨50538, by norm_num⟩, p := 620461, hp := Block50432.hp620461, r := 555268, t := 107117, hrt := by decide, hc1 := Block50432.hc1620461, hpExp := Block50432.hpExp620461, ht := by decide },
  { original := ⟨50539, by norm_num⟩, p := 620461, hp := Block50432.hp620461, r := 597897, t := 270648, hrt := by decide, hc1 := Block50432.hc1620461, hpExp := Block50432.hpExp620461, ht := by decide },
  { original := ⟨50540, by norm_num⟩, p := 620467, hp := Block50432.hp620467, r := 499719, t := 193955, hrt := by decide, hc1 := Block50432.hc1620467, hpExp := Block50432.hpExp620467, ht := by decide },
  { original := ⟨50541, by norm_num⟩, p := 620507, hp := Block50432.hp620507, r := 48131, t := 396479, hrt := by decide, hc1 := Block50432.hc1620507, hpExp := Block50432.hpExp620507, ht := by decide },
  { original := ⟨50542, by norm_num⟩, p := 620519, hp := Block50432.hp620519, r := 611322, t := 545255, hrt := by decide, hc1 := Block50432.hc1620519, hpExp := Block50432.hpExp620519, ht := by decide },
  { original := ⟨50543, by norm_num⟩, p := 620549, hp := Block50432.hp620549, r := 606952, t := 485854, hrt := by decide, hc1 := Block50432.hc1620549, hpExp := Block50432.hpExp620549, ht := by decide },
  { original := ⟨50544, by norm_num⟩, p := 620561, hp := Block50432.hp620561, r := 430570, t := 471558, hrt := by decide, hc1 := Block50432.hc1620561, hpExp := Block50432.hpExp620561, ht := by decide },
  { original := ⟨50545, by norm_num⟩, p := 620567, hp := Block50432.hp620567, r := 567006, t := 520146, hrt := by decide, hc1 := Block50432.hc1620567, hpExp := Block50432.hpExp620567, ht := by decide },
  { original := ⟨50546, by norm_num⟩, p := 620579, hp := Block50432.hp620579, r := 619309, t := 171730, hrt := by decide, hc1 := Block50432.hc1620579, hpExp := Block50432.hpExp620579, ht := by decide },
  { original := ⟨50547, by norm_num⟩, p := 620603, hp := Block50432.hp620603, r := 476400, t := 409129, hrt := by decide, hc1 := Block50432.hc1620603, hpExp := Block50432.hpExp620603, ht := by decide },
  { original := ⟨50548, by norm_num⟩, p := 620639, hp := Block50432.hp620639, r := 4710, t := 542410, hrt := by decide, hc1 := Block50432.hc1620639, hpExp := Block50432.hpExp620639, ht := by decide },
  { original := ⟨50549, by norm_num⟩, p := 620639, hp := Block50432.hp620639, r := 14068, t := 28329, hrt := by decide, hc1 := Block50432.hc1620639, hpExp := Block50432.hpExp620639, ht := by decide },
  { original := ⟨50550, by norm_num⟩, p := 620639, hp := Block50432.hp620639, r := 124518, t := 49900, hrt := by decide, hc1 := Block50432.hc1620639, hpExp := Block50432.hpExp620639, ht := by decide },
  { original := ⟨50551, by norm_num⟩, p := 620647, hp := Block50432.hp620647, r := 377561, t := 422566, hrt := by decide, hc1 := Block50432.hc1620647, hpExp := Block50432.hpExp620647, ht := by decide },
  { original := ⟨50552, by norm_num⟩, p := 620657, hp := Block50432.hp620657, r := 579166, t := 549536, hrt := by decide, hc1 := Block50432.hc1620657, hpExp := Block50432.hpExp620657, ht := by decide },
  { original := ⟨50553, by norm_num⟩, p := 620663, hp := Block50432.hp620663, r := 89593, t := 45039, hrt := by decide, hc1 := Block50432.hc1620663, hpExp := Block50432.hpExp620663, ht := by decide },
  { original := ⟨50554, by norm_num⟩, p := 620689, hp := Block50432.hp620689, r := 327343, t := 112149, hrt := by decide, hc1 := Block50432.hc1620689, hpExp := Block50432.hpExp620689, ht := by decide },
  { original := ⟨50555, by norm_num⟩, p := 620689, hp := Block50432.hp620689, r := 391494, t := 185871, hrt := by decide, hc1 := Block50432.hc1620689, hpExp := Block50432.hpExp620689, ht := by decide },
  { original := ⟨50556, by norm_num⟩, p := 620689, hp := Block50432.hp620689, r := 449290, t := 322669, hrt := by decide, hc1 := Block50432.hc1620689, hpExp := Block50432.hpExp620689, ht := by decide },
  { original := ⟨50557, by norm_num⟩, p := 620693, hp := Block50432.hp620693, r := 510654, t := 275693, hrt := by decide, hc1 := Block50432.hc1620693, hpExp := Block50432.hpExp620693, ht := by decide },
  { original := ⟨50558, by norm_num⟩, p := 620717, hp := Block50432.hp620717, r := 194240, t := 146922, hrt := by decide, hc1 := Block50432.hc1620717, hpExp := Block50432.hpExp620717, ht := by decide },
  { original := ⟨50559, by norm_num⟩, p := 620759, hp := Block50432.hp620759, r := 185624, t := 119192, hrt := by decide, hc1 := Block50432.hc1620759, hpExp := Block50432.hpExp620759, ht := by decide },
  { original := ⟨50560, by norm_num⟩, p := 620771, hp := Block50432.hp620771, r := 226087, t := 398958, hrt := by decide, hc1 := Block50432.hc1620771, hpExp := Block50432.hpExp620771, ht := by decide },
  { original := ⟨50561, by norm_num⟩, p := 620771, hp := Block50432.hp620771, r := 327542, t := 577336, hrt := by decide, hc1 := Block50432.hc1620771, hpExp := Block50432.hpExp620771, ht := by decide },
  { original := ⟨50562, by norm_num⟩, p := 620771, hp := Block50432.hp620771, r := 469433, t := 265248, hrt := by decide, hc1 := Block50432.hc1620771, hpExp := Block50432.hpExp620771, ht := by decide },
  { original := ⟨50563, by norm_num⟩, p := 620773, hp := Block50432.hp620773, r := 116855, t := 434893, hrt := by decide, hc1 := Block50432.hc1620773, hpExp := Block50432.hpExp620773, ht := by decide },
  { original := ⟨50564, by norm_num⟩, p := 620813, hp := Block50432.hp620813, r := 432127, t := 502587, hrt := by decide, hc1 := Block50432.hc1620813, hpExp := Block50432.hpExp620813, ht := by decide },
  { original := ⟨50565, by norm_num⟩, p := 620827, hp := Block50432.hp620827, r := 17082, t := 364033, hrt := by decide, hc1 := Block50432.hc1620827, hpExp := Block50432.hpExp620827, ht := by decide },
  { original := ⟨50566, by norm_num⟩, p := 620869, hp := Block50432.hp620869, r := 470516, t := 245322, hrt := by decide, hc1 := Block50432.hc1620869, hpExp := Block50432.hpExp620869, ht := by decide },
  { original := ⟨50567, by norm_num⟩, p := 620887, hp := Block50432.hp620887, r := 398117, t := 114447, hrt := by decide, hc1 := Block50432.hc1620887, hpExp := Block50432.hpExp620887, ht := by decide },
  { original := ⟨50568, by norm_num⟩, p := 620909, hp := Block50432.hp620909, r := 400466, t := 304796, hrt := by decide, hc1 := Block50432.hc1620909, hpExp := Block50432.hpExp620909, ht := by decide },
  { original := ⟨50569, by norm_num⟩, p := 620929, hp := Block50432.hp620929, r := 397467, t := 597345, hrt := by decide, hc1 := Block50432.hc1620929, hpExp := Block50432.hpExp620929, ht := by decide },
  { original := ⟨50570, by norm_num⟩, p := 620981, hp := Block50432.hp620981, r := 516080, t := 511426, hrt := by decide, hc1 := Block50432.hc1620981, hpExp := Block50432.hpExp620981, ht := by decide },
  { original := ⟨50571, by norm_num⟩, p := 621013, hp := Block50432.hp621013, r := 203013, t := 199258, hrt := by decide, hc1 := Block50432.hc1621013, hpExp := Block50432.hpExp621013, ht := by decide },
  { original := ⟨50572, by norm_num⟩, p := 621017, hp := Block50432.hp621017, r := 351083, t := 344788, hrt := by decide, hc1 := Block50432.hc1621017, hpExp := Block50432.hpExp621017, ht := by decide },
  { original := ⟨50573, by norm_num⟩, p := 621031, hp := Block50432.hp621031, r := 302866, t := 401301, hrt := by decide, hc1 := Block50432.hc1621031, hpExp := Block50432.hpExp621031, ht := by decide },
  { original := ⟨50574, by norm_num⟩, p := 621043, hp := Block50432.hp621043, r := 531551, t := 529622, hrt := by decide, hc1 := Block50432.hc1621043, hpExp := Block50432.hpExp621043, ht := by decide },
  { original := ⟨50575, by norm_num⟩, p := 621083, hp := Block50432.hp621083, r := 439129, t := 54869, hrt := by decide, hc1 := Block50432.hc1621083, hpExp := Block50432.hpExp621083, ht := by decide },
  { original := ⟨50576, by norm_num⟩, p := 621083, hp := Block50432.hp621083, r := 461595, t := 399980, hrt := by decide, hc1 := Block50432.hc1621083, hpExp := Block50432.hpExp621083, ht := by decide },
  { original := ⟨50577, by norm_num⟩, p := 621083, hp := Block50432.hp621083, r := 584778, t := 166234, hrt := by decide, hc1 := Block50432.hc1621083, hpExp := Block50432.hpExp621083, ht := by decide },
  { original := ⟨50578, by norm_num⟩, p := 621097, hp := Block50432.hp621097, r := 597743, t := 613913, hrt := by decide, hc1 := Block50432.hc1621097, hpExp := Block50432.hpExp621097, ht := by decide },
  { original := ⟨50579, by norm_num⟩, p := 621113, hp := Block50432.hp621113, r := 31648, t := 100639, hrt := by decide, hc1 := Block50432.hc1621113, hpExp := Block50432.hpExp621113, ht := by decide },
  { original := ⟨50580, by norm_num⟩, p := 621133, hp := Block50432.hp621133, r := 236759, t := 194221, hrt := by decide, hc1 := Block50432.hc1621133, hpExp := Block50432.hpExp621133, ht := by decide },
  { original := ⟨50581, by norm_num⟩, p := 621217, hp := Block50432.hp621217, r := 165345, t := 451399, hrt := by decide, hc1 := Block50432.hc1621217, hpExp := Block50432.hpExp621217, ht := by decide },
  { original := ⟨50582, by norm_num⟩, p := 621227, hp := Block50432.hp621227, r := 123359, t := 402038, hrt := by decide, hc1 := Block50432.hc1621227, hpExp := Block50432.hpExp621227, ht := by decide },
  { original := ⟨50583, by norm_num⟩, p := 621227, hp := Block50432.hp621227, r := 248421, t := 525647, hrt := by decide, hc1 := Block50432.hc1621227, hpExp := Block50432.hpExp621227, ht := by decide },
  { original := ⟨50584, by norm_num⟩, p := 621227, hp := Block50432.hp621227, r := 452241, t := 314769, hrt := by decide, hc1 := Block50432.hc1621227, hpExp := Block50432.hpExp621227, ht := by decide },
  { original := ⟨50585, by norm_num⟩, p := 621239, hp := Block50432.hp621239, r := 98551, t := 478677, hrt := by decide, hc1 := Block50432.hc1621239, hpExp := Block50432.hpExp621239, ht := by decide },
  { original := ⟨50586, by norm_num⟩, p := 621239, hp := Block50432.hp621239, r := 99660, t := 486455, hrt := by decide, hc1 := Block50432.hc1621239, hpExp := Block50432.hpExp621239, ht := by decide },
  { original := ⟨50587, by norm_num⟩, p := 621239, hp := Block50432.hp621239, r := 286376, t := 277346, hrt := by decide, hc1 := Block50432.hc1621239, hpExp := Block50432.hpExp621239, ht := by decide },
  { original := ⟨50588, by norm_num⟩, p := 621259, hp := Block50432.hp621259, r := 20258, t := 147328, hrt := by decide, hc1 := Block50432.hc1621259, hpExp := Block50432.hpExp621259, ht := by decide },
  { original := ⟨50589, by norm_num⟩, p := 621289, hp := Block50432.hp621289, r := 268672, t := 343792, hrt := by decide, hc1 := Block50432.hc1621289, hpExp := Block50432.hpExp621289, ht := by decide },
  { original := ⟨50590, by norm_num⟩, p := 621301, hp := Block50432.hp621301, r := 133626, t := 494202, hrt := by decide, hc1 := Block50432.hc1621301, hpExp := Block50432.hpExp621301, ht := by decide },
  { original := ⟨50591, by norm_num⟩, p := 621317, hp := Block50432.hp621317, r := 156943, t := 236454, hrt := by decide, hc1 := Block50432.hc1621317, hpExp := Block50432.hpExp621317, ht := by decide },
  { original := ⟨50592, by norm_num⟩, p := 621337, hp := Block50432.hp621337, r := 157839, t := 7840, hrt := by decide, hc1 := Block50432.hc1621337, hpExp := Block50432.hpExp621337, ht := by decide },
  { original := ⟨50593, by norm_num⟩, p := 621343, hp := Block50432.hp621343, r := 356158, t := 466605, hrt := by decide, hc1 := Block50432.hc1621343, hpExp := Block50432.hpExp621343, ht := by decide },
  { original := ⟨50594, by norm_num⟩, p := 621359, hp := Block50432.hp621359, r := 154744, t := 92509, hrt := by decide, hc1 := Block50432.hc1621359, hpExp := Block50432.hpExp621359, ht := by decide },
  { original := ⟨50595, by norm_num⟩, p := 621371, hp := Block50432.hp621371, r := 290655, t := 179676, hrt := by decide, hc1 := Block50432.hc1621371, hpExp := Block50432.hpExp621371, ht := by decide },
  { original := ⟨50596, by norm_num⟩, p := 621389, hp := Block50432.hp621389, r := 619247, t := 51660, hrt := by decide, hc1 := Block50432.hc1621389, hpExp := Block50432.hpExp621389, ht := by decide },
  { original := ⟨50597, by norm_num⟩, p := 621427, hp := Block50432.hp621427, r := 10964, t := 535236, hrt := by decide, hc1 := Block50432.hc1621427, hpExp := Block50432.hpExp621427, ht := by decide },
  { original := ⟨50598, by norm_num⟩, p := 621431, hp := Block50432.hp621431, r := 107716, t := 562786, hrt := by decide, hc1 := Block50432.hc1621431, hpExp := Block50432.hpExp621431, ht := by decide },
  { original := ⟨50599, by norm_num⟩, p := 621443, hp := Block50432.hp621443, r := 501383, t := 117506, hrt := by decide, hc1 := Block50432.hc1621443, hpExp := Block50432.hpExp621443, ht := by decide },
  { original := ⟨50600, by norm_num⟩, p := 621451, hp := Block50432.hp621451, r := 8548, t := 94776, hrt := by decide, hc1 := Block50432.hc1621451, hpExp := Block50432.hpExp621451, ht := by decide },
  { original := ⟨50601, by norm_num⟩, p := 621461, hp := Block50432.hp621461, r := 180662, t := 376005, hrt := by decide, hc1 := Block50432.hc1621461, hpExp := Block50432.hpExp621461, ht := by decide },
  { original := ⟨50602, by norm_num⟩, p := 621473, hp := Block50432.hp621473, r := 336219, t := 517284, hrt := by decide, hc1 := Block50432.hc1621473, hpExp := Block50432.hpExp621473, ht := by decide },
  { original := ⟨50603, by norm_num⟩, p := 621583, hp := Block50432.hp621583, r := 182088, t := 78855, hrt := by decide, hc1 := Block50432.hc1621583, hpExp := Block50432.hpExp621583, ht := by decide },
  { original := ⟨50604, by norm_num⟩, p := 621611, hp := Block50432.hp621611, r := 26326, t := 551521, hrt := by decide, hc1 := Block50432.hc1621611, hpExp := Block50432.hpExp621611, ht := by decide },
  { original := ⟨50605, by norm_num⟩, p := 621611, hp := Block50432.hp621611, r := 389116, t := 578798, hrt := by decide, hc1 := Block50432.hc1621611, hpExp := Block50432.hpExp621611, ht := by decide },
  { original := ⟨50606, by norm_num⟩, p := 621611, hp := Block50432.hp621611, r := 515100, t := 112903, hrt := by decide, hc1 := Block50432.hc1621611, hpExp := Block50432.hpExp621611, ht := by decide },
  { original := ⟨50607, by norm_num⟩, p := 621617, hp := Block50432.hp621617, r := 322638, t := 581156, hrt := by decide, hc1 := Block50432.hc1621617, hpExp := Block50432.hpExp621617, ht := by decide },
  { original := ⟨50608, by norm_num⟩, p := 621617, hp := Block50432.hp621617, r := 473262, t := 465340, hrt := by decide, hc1 := Block50432.hc1621617, hpExp := Block50432.hpExp621617, ht := by decide },
  { original := ⟨50609, by norm_num⟩, p := 621617, hp := Block50432.hp621617, r := 503560, t := 196738, hrt := by decide, hc1 := Block50432.hc1621617, hpExp := Block50432.hpExp621617, ht := by decide },
  { original := ⟨50610, by norm_num⟩, p := 621629, hp := Block50432.hp621629, r := 65969, t := 37768, hrt := by decide, hc1 := Block50432.hc1621629, hpExp := Block50432.hpExp621629, ht := by decide },
  { original := ⟨50611, by norm_num⟩, p := 621631, hp := Block50432.hp621631, r := 505468, t := 77703, hrt := by decide, hc1 := Block50432.hc1621631, hpExp := Block50432.hpExp621631, ht := by decide },
  { original := ⟨50612, by norm_num⟩, p := 621641, hp := Block50432.hp621641, r := 180104, t := 292730, hrt := by decide, hc1 := Block50432.hc1621641, hpExp := Block50432.hpExp621641, ht := by decide },
  { original := ⟨50613, by norm_num⟩, p := 621641, hp := Block50432.hp621641, r := 302454, t := 4539, hrt := by decide, hc1 := Block50432.hc1621641, hpExp := Block50432.hpExp621641, ht := by decide },
  { original := ⟨50614, by norm_num⟩, p := 621641, hp := Block50432.hp621641, r := 619471, t := 324372, hrt := by decide, hc1 := Block50432.hc1621641, hpExp := Block50432.hpExp621641, ht := by decide },
  { original := ⟨50615, by norm_num⟩, p := 621671, hp := Block50432.hp621671, r := 456635, t := 485079, hrt := by decide, hc1 := Block50432.hc1621671, hpExp := Block50432.hpExp621671, ht := by decide },
  { original := ⟨50616, by norm_num⟩, p := 621679, hp := Block50432.hp621679, r := 222271, t := 428987, hrt := by decide, hc1 := Block50432.hc1621679, hpExp := Block50432.hpExp621679, ht := by decide },
  { original := ⟨50617, by norm_num⟩, p := 621701, hp := Block50432.hp621701, r := 37900, t := 392843, hrt := by decide, hc1 := Block50432.hc1621701, hpExp := Block50432.hpExp621701, ht := by decide },
  { original := ⟨50618, by norm_num⟩, p := 621721, hp := Block50432.hp621721, r := 250675, t := 12615, hrt := by decide, hc1 := Block50432.hc1621721, hpExp := Block50432.hpExp621721, ht := by decide },
  { original := ⟨50619, by norm_num⟩, p := 621739, hp := Block50432.hp621739, r := 317233, t := 603131, hrt := by decide, hc1 := Block50432.hc1621739, hpExp := Block50432.hpExp621739, ht := by decide },
  { original := ⟨50620, by norm_num⟩, p := 621749, hp := Block50432.hp621749, r := 328566, t := 477115, hrt := by decide, hc1 := Block50432.hc1621749, hpExp := Block50432.hpExp621749, ht := by decide },
  { original := ⟨50621, by norm_num⟩, p := 621769, hp := Block50432.hp621769, r := 432862, t := 220012, hrt := by decide, hc1 := Block50432.hc1621769, hpExp := Block50432.hpExp621769, ht := by decide },
  { original := ⟨50622, by norm_num⟩, p := 621779, hp := Block50432.hp621779, r := 305129, t := 224444, hrt := by decide, hc1 := Block50432.hc1621779, hpExp := Block50432.hpExp621779, ht := by decide },
  { original := ⟨50623, by norm_num⟩, p := 621821, hp := Block50432.hp621821, r := 150905, t := 213097, hrt := by decide, hc1 := Block50432.hc1621821, hpExp := Block50432.hpExp621821, ht := by decide },
  { original := ⟨50624, by norm_num⟩, p := 621833, hp := Block50432.hp621833, r := 606992, t := 310794, hrt := by decide, hc1 := Block50432.hc1621833, hpExp := Block50432.hpExp621833, ht := by decide },
  { original := ⟨50625, by norm_num⟩, p := 621869, hp := Block50432.hp621869, r := 460867, t := 30391, hrt := by decide, hc1 := Block50432.hc1621869, hpExp := Block50432.hpExp621869, ht := by decide },
  { original := ⟨50626, by norm_num⟩, p := 621893, hp := Block50432.hp621893, r := 371164, t := 516639, hrt := by decide, hc1 := Block50432.hc1621893, hpExp := Block50432.hpExp621893, ht := by decide },
  { original := ⟨50627, by norm_num⟩, p := 621923, hp := Block50432.hp621923, r := 36426, t := 461774, hrt := by decide, hc1 := Block50432.hc1621923, hpExp := Block50432.hpExp621923, ht := by decide },
  { original := ⟨50628, by norm_num⟩, p := 621923, hp := Block50432.hp621923, r := 158001, t := 427785, hrt := by decide, hc1 := Block50432.hc1621923, hpExp := Block50432.hpExp621923, ht := by decide },
  { original := ⟨50629, by norm_num⟩, p := 621923, hp := Block50432.hp621923, r := 592986, t := 354287, hrt := by decide, hc1 := Block50432.hc1621923, hpExp := Block50432.hpExp621923, ht := by decide },
  { original := ⟨50630, by norm_num⟩, p := 621937, hp := Block50432.hp621937, r := 118646, t := 536352, hrt := by decide, hc1 := Block50432.hc1621937, hpExp := Block50432.hpExp621937, ht := by decide },
  { original := ⟨50631, by norm_num⟩, p := 621983, hp := Block50432.hp621983, r := 15248, t := 427108, hrt := by decide, hc1 := Block50432.hc1621983, hpExp := Block50432.hpExp621983, ht := by decide },
  { original := ⟨50632, by norm_num⟩, p := 621983, hp := Block50432.hp621983, r := 424086, t := 618822, hrt := by decide, hc1 := Block50432.hc1621983, hpExp := Block50432.hpExp621983, ht := by decide },
  { original := ⟨50633, by norm_num⟩, p := 621983, hp := Block50432.hp621983, r := 452440, t := 198036, hrt := by decide, hc1 := Block50432.hc1621983, hpExp := Block50432.hpExp621983, ht := by decide },
  { original := ⟨50634, by norm_num⟩, p := 622019, hp := Block50432.hp622019, r := 306510, t := 127048, hrt := by decide, hc1 := Block50432.hc1622019, hpExp := Block50432.hpExp622019, ht := by decide },
  { original := ⟨50635, by norm_num⟩, p := 622043, hp := Block50432.hp622043, r := 388140, t := 537478, hrt := by decide, hc1 := Block50432.hc1622043, hpExp := Block50432.hpExp622043, ht := by decide },
  { original := ⟨50636, by norm_num⟩, p := 622049, hp := Block50432.hp622049, r := 31409, t := 217145, hrt := by decide, hc1 := Block50432.hc1622049, hpExp := Block50432.hpExp622049, ht := by decide },
  { original := ⟨50637, by norm_num⟩, p := 622051, hp := Block50432.hp622051, r := 74551, t := 375177, hrt := by decide, hc1 := Block50432.hc1622051, hpExp := Block50432.hpExp622051, ht := by decide },
  { original := ⟨50638, by norm_num⟩, p := 622051, hp := Block50432.hp622051, r := 150782, t := 451764, hrt := by decide, hc1 := Block50432.hc1622051, hpExp := Block50432.hpExp622051, ht := by decide },
  { original := ⟨50639, by norm_num⟩, p := 622051, hp := Block50432.hp622051, r := 547098, t := 417161, hrt := by decide, hc1 := Block50432.hc1622051, hpExp := Block50432.hpExp622051, ht := by decide },
  { original := ⟨50640, by norm_num⟩, p := 622067, hp := Block50432.hp622067, r := 498582, t := 96537, hrt := by decide, hc1 := Block50432.hc1622067, hpExp := Block50432.hpExp622067, ht := by decide },
  { original := ⟨50641, by norm_num⟩, p := 622073, hp := Block50432.hp622073, r := 282231, t := 30067, hrt := by decide, hc1 := Block50432.hc1622073, hpExp := Block50432.hpExp622073, ht := by decide },
  { original := ⟨50642, by norm_num⟩, p := 622091, hp := Block50432.hp622091, r := 284663, t := 402231, hrt := by decide, hc1 := Block50432.hc1622091, hpExp := Block50432.hpExp622091, ht := by decide },
  { original := ⟨50643, by norm_num⟩, p := 622091, hp := Block50432.hp622091, r := 551950, t := 305305, hrt := by decide, hc1 := Block50432.hc1622091, hpExp := Block50432.hpExp622091, ht := by decide },
  { original := ⟨50644, by norm_num⟩, p := 622091, hp := Block50432.hp622091, r := 613560, t := 536646, hrt := by decide, hc1 := Block50432.hc1622091, hpExp := Block50432.hpExp622091, ht := by decide },
  { original := ⟨50645, by norm_num⟩, p := 622103, hp := Block50432.hp622103, r := 127289, t := 414438, hrt := by decide, hc1 := Block50432.hc1622103, hpExp := Block50432.hpExp622103, ht := by decide },
  { original := ⟨50646, by norm_num⟩, p := 622103, hp := Block50432.hp622103, r := 376393, t := 223449, hrt := by decide, hc1 := Block50432.hc1622103, hpExp := Block50432.hpExp622103, ht := by decide },
  { original := ⟨50647, by norm_num⟩, p := 622103, hp := Block50432.hp622103, r := 581514, t := 606319, hrt := by decide, hc1 := Block50432.hc1622103, hpExp := Block50432.hpExp622103, ht := by decide },
  { original := ⟨50648, by norm_num⟩, p := 622123, hp := Block50432.hp622123, r := 598284, t := 470741, hrt := by decide, hc1 := Block50432.hc1622123, hpExp := Block50432.hpExp622123, ht := by decide },
  { original := ⟨50649, by norm_num⟩, p := 622129, hp := Block50432.hp622129, r := 215465, t := 307253, hrt := by decide, hc1 := Block50432.hc1622129, hpExp := Block50432.hpExp622129, ht := by decide },
  { original := ⟨50650, by norm_num⟩, p := 622133, hp := Block50432.hp622133, r := 44554, t := 489820, hrt := by decide, hc1 := Block50432.hc1622133, hpExp := Block50432.hpExp622133, ht := by decide },
  { original := ⟨50651, by norm_num⟩, p := 622133, hp := Block50432.hp622133, r := 313230, t := 74065, hrt := by decide, hc1 := Block50432.hc1622133, hpExp := Block50432.hpExp622133, ht := by decide },
  { original := ⟨50652, by norm_num⟩, p := 622133, hp := Block50432.hp622133, r := 366609, t := 58248, hrt := by decide, hc1 := Block50432.hc1622133, hpExp := Block50432.hpExp622133, ht := by decide },
  { original := ⟨50653, by norm_num⟩, p := 622151, hp := Block50432.hp622151, r := 447469, t := 462003, hrt := by decide, hc1 := Block50432.hc1622151, hpExp := Block50432.hpExp622151, ht := by decide },
  { original := ⟨50654, by norm_num⟩, p := 622177, hp := Block50432.hp622177, r := 300777, t := 271694, hrt := by decide, hc1 := Block50432.hc1622177, hpExp := Block50432.hpExp622177, ht := by decide },
  { original := ⟨50655, by norm_num⟩, p := 622189, hp := Block50432.hp622189, r := 478893, t := 34011, hrt := by decide, hc1 := Block50432.hc1622189, hpExp := Block50432.hpExp622189, ht := by decide },
  { original := ⟨50656, by norm_num⟩, p := 622241, hp := Block50432.hp622241, r := 296938, t := 405922, hrt := by decide, hc1 := Block50432.hc1622241, hpExp := Block50432.hpExp622241, ht := by decide },
  { original := ⟨50657, by norm_num⟩, p := 622313, hp := Block50432.hp622313, r := 99635, t := 413552, hrt := by decide, hc1 := Block50432.hc1622313, hpExp := Block50432.hpExp622313, ht := by decide },
  { original := ⟨50658, by norm_num⟩, p := 622313, hp := Block50432.hp622313, r := 119208, t := 404749, hrt := by decide, hc1 := Block50432.hc1622313, hpExp := Block50432.hpExp622313, ht := by decide },
  { original := ⟨50659, by norm_num⟩, p := 622313, hp := Block50432.hp622313, r := 127224, t := 426325, hrt := by decide, hc1 := Block50432.hc1622313, hpExp := Block50432.hpExp622313, ht := by decide },
  { original := ⟨50660, by norm_num⟩, p := 622331, hp := Block50432.hp622331, r := 107510, t := 307436, hrt := by decide, hc1 := Block50432.hc1622331, hpExp := Block50432.hpExp622331, ht := by decide },
  { original := ⟨50661, by norm_num⟩, p := 622333, hp := Block50432.hp622333, r := 516386, t := 99518, hrt := by decide, hc1 := Block50432.hc1622333, hpExp := Block50432.hpExp622333, ht := by decide },
  { original := ⟨50662, by norm_num⟩, p := 622351, hp := Block50432.hp622351, r := 585254, t := 113642, hrt := by decide, hc1 := Block50432.hc1622351, hpExp := Block50432.hpExp622351, ht := by decide },
  { original := ⟨50663, by norm_num⟩, p := 622367, hp := Block50432.hp622367, r := 67269, t := 335164, hrt := by decide, hc1 := Block50432.hc1622367, hpExp := Block50432.hpExp622367, ht := by decide },
  { original := ⟨50664, by norm_num⟩, p := 622367, hp := Block50432.hp622367, r := 308217, t := 589880, hrt := by decide, hc1 := Block50432.hc1622367, hpExp := Block50432.hpExp622367, ht := by decide },
  { original := ⟨50665, by norm_num⟩, p := 622367, hp := Block50432.hp622367, r := 545304, t := 319690, hrt := by decide, hc1 := Block50432.hc1622367, hpExp := Block50432.hpExp622367, ht := by decide },
  { original := ⟨50666, by norm_num⟩, p := 622397, hp := Block50432.hp622397, r := 8285, t := 281351, hrt := by decide, hc1 := Block50432.hc1622397, hpExp := Block50432.hpExp622397, ht := by decide },
  { original := ⟨50667, by norm_num⟩, p := 622397, hp := Block50432.hp622397, r := 100366, t := 512243, hrt := by decide, hc1 := Block50432.hc1622397, hpExp := Block50432.hpExp622397, ht := by decide },
  { original := ⟨50668, by norm_num⟩, p := 622397, hp := Block50432.hp622397, r := 397876, t := 451200, hrt := by decide, hc1 := Block50432.hc1622397, hpExp := Block50432.hpExp622397, ht := by decide },
  { original := ⟨50669, by norm_num⟩, p := 622399, hp := Block50432.hp622399, r := 37938, t := 83414, hrt := by decide, hc1 := Block50432.hc1622399, hpExp := Block50432.hpExp622399, ht := by decide },
  { original := ⟨50670, by norm_num⟩, p := 622481, hp := Block50432.hp622481, r := 10811, t := 354042, hrt := by decide, hc1 := Block50432.hc1622481, hpExp := Block50432.hpExp622481, ht := by decide },
  { original := ⟨50671, by norm_num⟩, p := 622481, hp := Block50432.hp622481, r := 198753, t := 132429, hrt := by decide, hc1 := Block50432.hc1622481, hpExp := Block50432.hpExp622481, ht := by decide },
  { original := ⟨50672, by norm_num⟩, p := 622481, hp := Block50432.hp622481, r := 333519, t := 136010, hrt := by decide, hc1 := Block50432.hc1622481, hpExp := Block50432.hpExp622481, ht := by decide },
  { original := ⟨50673, by norm_num⟩, p := 622483, hp := Block50432.hp622483, r := 126511, t := 261771, hrt := by decide, hc1 := Block50432.hc1622483, hpExp := Block50432.hpExp622483, ht := by decide },
  { original := ⟨50674, by norm_num⟩, p := 622493, hp := Block50432.hp622493, r := 318202, t := 131482, hrt := by decide, hc1 := Block50432.hc1622493, hpExp := Block50432.hpExp622493, ht := by decide },
  { original := ⟨50675, by norm_num⟩, p := 622513, hp := Block50432.hp622513, r := 351880, t := 423091, hrt := by decide, hc1 := Block50432.hc1622513, hpExp := Block50432.hpExp622513, ht := by decide },
  { original := ⟨50676, by norm_num⟩, p := 622519, hp := Block50432.hp622519, r := 57381, t := 130347, hrt := by decide, hc1 := Block50432.hc1622519, hpExp := Block50432.hpExp622519, ht := by decide },
  { original := ⟨50677, by norm_num⟩, p := 622529, hp := Block50432.hp622529, r := 166079, t := 437899, hrt := by decide, hc1 := Block50432.hc1622529, hpExp := Block50432.hpExp622529, ht := by decide },
  { original := ⟨50678, by norm_num⟩, p := 622547, hp := Block50432.hp622547, r := 278273, t := 367779, hrt := by decide, hc1 := Block50432.hc1622547, hpExp := Block50432.hpExp622547, ht := by decide },
  { original := ⟨50679, by norm_num⟩, p := 622547, hp := Block50432.hp622547, r := 299196, t := 479494, hrt := by decide, hc1 := Block50432.hc1622547, hpExp := Block50432.hpExp622547, ht := by decide },
  { original := ⟨50680, by norm_num⟩, p := 622547, hp := Block50432.hp622547, r := 397481, t := 397821, hrt := by decide, hc1 := Block50432.hc1622547, hpExp := Block50432.hpExp622547, ht := by decide },
  { original := ⟨50681, by norm_num⟩, p := 622549, hp := Block50432.hp622549, r := 434957, t := 346249, hrt := by decide, hc1 := Block50432.hc1622549, hpExp := Block50432.hpExp622549, ht := by decide },
  { original := ⟨50682, by norm_num⟩, p := 622561, hp := Block50432.hp622561, r := 374225, t := 161290, hrt := by decide, hc1 := Block50432.hc1622561, hpExp := Block50432.hpExp622561, ht := by decide },
  { original := ⟨50683, by norm_num⟩, p := 622603, hp := Block50432.hp622603, r := 578042, t := 264328, hrt := by decide, hc1 := Block50432.hc1622603, hpExp := Block50432.hpExp622603, ht := by decide },
  { original := ⟨50684, by norm_num⟩, p := 622607, hp := Block50432.hp622607, r := 8339, t := 504559, hrt := by decide, hc1 := Block50432.hc1622607, hpExp := Block50432.hpExp622607, ht := by decide },
  { original := ⟨50685, by norm_num⟩, p := 622607, hp := Block50432.hp622607, r := 33117, t := 408212, hrt := by decide, hc1 := Block50432.hc1622607, hpExp := Block50432.hpExp622607, ht := by decide },
  { original := ⟨50686, by norm_num⟩, p := 622607, hp := Block50432.hp622607, r := 86794, t := 332443, hrt := by decide, hc1 := Block50432.hc1622607, hpExp := Block50432.hpExp622607, ht := by decide },
  { original := ⟨50687, by norm_num⟩, p := 622613, hp := Block50432.hp622613, r := 496471, t := 355900, hrt := by decide, hc1 := Block50432.hc1622613, hpExp := Block50432.hpExp622613, ht := by decide },
  { original := ⟨50688, by norm_num⟩, p := 622619, hp := Block50432.hp622619, r := 600656, t := 161016, hrt := by decide, hc1 := Block50432.hc1622619, hpExp := Block50432.hpExp622619, ht := by decide },
  { original := ⟨50689, by norm_num⟩, p := 622621, hp := Block50432.hp622621, r := 174975, t := 567783, hrt := by decide, hc1 := Block50432.hc1622621, hpExp := Block50432.hpExp622621, ht := by decide },
  { original := ⟨50690, by norm_num⟩, p := 622639, hp := Block50432.hp622639, r := 15791, t := 419061, hrt := by decide, hc1 := Block50432.hc1622639, hpExp := Block50432.hpExp622639, ht := by decide },
  { original := ⟨50691, by norm_num⟩, p := 622669, hp := Block50432.hp622669, r := 161204, t := 363660, hrt := by decide, hc1 := Block50432.hc1622669, hpExp := Block50432.hpExp622669, ht := by decide },
  { original := ⟨50692, by norm_num⟩, p := 622669, hp := Block50432.hp622669, r := 354296, t := 419090, hrt := by decide, hc1 := Block50432.hc1622669, hpExp := Block50432.hpExp622669, ht := by decide },
  { original := ⟨50693, by norm_num⟩, p := 622669, hp := Block50432.hp622669, r := 396701, t := 462588, hrt := by decide, hc1 := Block50432.hc1622669, hpExp := Block50432.hpExp622669, ht := by decide },
  { original := ⟨50694, by norm_num⟩, p := 622723, hp := Block50432.hp622723, r := 300729, t := 420780, hrt := by decide, hc1 := Block50432.hc1622723, hpExp := Block50432.hpExp622723, ht := by decide },
  { original := ⟨50695, by norm_num⟩, p := 622751, hp := Block50432.hp622751, r := 67206, t := 313688, hrt := by decide, hc1 := Block50432.hc1622751, hpExp := Block50432.hpExp622751, ht := by decide },
  { original := ⟨50696, by norm_num⟩, p := 622751, hp := Block50432.hp622751, r := 379548, t := 433791, hrt := by decide, hc1 := Block50432.hc1622751, hpExp := Block50432.hpExp622751, ht := by decide },
  { original := ⟨50697, by norm_num⟩, p := 622751, hp := Block50432.hp622751, r := 554576, t := 498023, hrt := by decide, hc1 := Block50432.hc1622751, hpExp := Block50432.hpExp622751, ht := by decide },
  { original := ⟨50698, by norm_num⟩, p := 622777, hp := Block50432.hp622777, r := 11046, t := 501081, hrt := by decide, hc1 := Block50432.hc1622777, hpExp := Block50432.hpExp622777, ht := by decide },
  { original := ⟨50699, by norm_num⟩, p := 622793, hp := Block50432.hp622793, r := 69424, t := 220372, hrt := by decide, hc1 := Block50432.hc1622793, hpExp := Block50432.hpExp622793, ht := by decide },
  { original := ⟨50700, by norm_num⟩, p := 622813, hp := Block50432.hp622813, r := 566094, t := 237255, hrt := by decide, hc1 := Block50432.hc1622813, hpExp := Block50432.hpExp622813, ht := by decide },
  { original := ⟨50701, by norm_num⟩, p := 622849, hp := Block50432.hp622849, r := 297467, t := 457764, hrt := by decide, hc1 := Block50432.hc1622849, hpExp := Block50432.hpExp622849, ht := by decide },
  { original := ⟨50702, by norm_num⟩, p := 622861, hp := Block50432.hp622861, r := 203913, t := 239880, hrt := by decide, hc1 := Block50432.hc1622861, hpExp := Block50432.hpExp622861, ht := by decide },
  { original := ⟨50703, by norm_num⟩, p := 622861, hp := Block50432.hp622861, r := 209886, t := 55866, hrt := by decide, hc1 := Block50432.hc1622861, hpExp := Block50432.hpExp622861, ht := by decide },
  { original := ⟨50704, by norm_num⟩, p := 622861, hp := Block50432.hp622861, r := 213866, t := 327115, hrt := by decide, hc1 := Block50432.hc1622861, hpExp := Block50432.hpExp622861, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime50432 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert50432 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert50432_original : CertSeq 50432 cert50432 := by intro i; fin_cases i <;> rfl

theorem cert50432_rawRoot (i : Fin 256) : rawEval (cert50432 i).p (cert50432 i).r = 0 := by
  exact cert_rawRoot (cert50432 i)

@[simp] theorem prime50432_absNorm (i : Fin 256) :
    (prime50432 i).asIdeal.absNorm = (cert50432 i).p := by
  simp [prime50432]

@[simp] theorem prime50432_inertiaDeg (i : Fin 256) :
    (prime50432 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime50432]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert50432_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert50432_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime50432_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime50432_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
