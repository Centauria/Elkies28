import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block43264
theorem hp524521 : Nat.Prime 524521 := by norm_num
theorem hc1524521 : (K28Cubic.c1 : ZMod 524521) ≠ 0 := by decide
theorem hpExp524521 : ¬ 524521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 524521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp524591 : Nat.Prime 524591 := by norm_num
theorem hc1524591 : (K28Cubic.c1 : ZMod 524591) ≠ 0 := by decide
theorem hpExp524591 : ¬ 524591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 524591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp524599 : Nat.Prime 524599 := by norm_num
theorem hc1524599 : (K28Cubic.c1 : ZMod 524599) ≠ 0 := by decide
theorem hpExp524599 : ¬ 524599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 524599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp524669 : Nat.Prime 524669 := by norm_num
theorem hc1524669 : (K28Cubic.c1 : ZMod 524669) ≠ 0 := by decide
theorem hpExp524669 : ¬ 524669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 524669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp524707 : Nat.Prime 524707 := by norm_num
theorem hc1524707 : (K28Cubic.c1 : ZMod 524707) ≠ 0 := by decide
theorem hpExp524707 : ¬ 524707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 524707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp524789 : Nat.Prime 524789 := by norm_num
theorem hc1524789 : (K28Cubic.c1 : ZMod 524789) ≠ 0 := by decide
theorem hpExp524789 : ¬ 524789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 524789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp524801 : Nat.Prime 524801 := by norm_num
theorem hc1524801 : (K28Cubic.c1 : ZMod 524801) ≠ 0 := by decide
theorem hpExp524801 : ¬ 524801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 524801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp524803 : Nat.Prime 524803 := by norm_num
theorem hc1524803 : (K28Cubic.c1 : ZMod 524803) ≠ 0 := by decide
theorem hpExp524803 : ¬ 524803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 524803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp524827 : Nat.Prime 524827 := by norm_num
theorem hc1524827 : (K28Cubic.c1 : ZMod 524827) ≠ 0 := by decide
theorem hpExp524827 : ¬ 524827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 524827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp524831 : Nat.Prime 524831 := by norm_num
theorem hc1524831 : (K28Cubic.c1 : ZMod 524831) ≠ 0 := by decide
theorem hpExp524831 : ¬ 524831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 524831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp524863 : Nat.Prime 524863 := by norm_num
theorem hc1524863 : (K28Cubic.c1 : ZMod 524863) ≠ 0 := by decide
theorem hpExp524863 : ¬ 524863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 524863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp524869 : Nat.Prime 524869 := by norm_num
theorem hc1524869 : (K28Cubic.c1 : ZMod 524869) ≠ 0 := by decide
theorem hpExp524869 : ¬ 524869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 524869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp524873 : Nat.Prime 524873 := by norm_num
theorem hc1524873 : (K28Cubic.c1 : ZMod 524873) ≠ 0 := by decide
theorem hpExp524873 : ¬ 524873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 524873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp524893 : Nat.Prime 524893 := by norm_num
theorem hc1524893 : (K28Cubic.c1 : ZMod 524893) ≠ 0 := by decide
theorem hpExp524893 : ¬ 524893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 524893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp524899 : Nat.Prime 524899 := by norm_num
theorem hc1524899 : (K28Cubic.c1 : ZMod 524899) ≠ 0 := by decide
theorem hpExp524899 : ¬ 524899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 524899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp524921 : Nat.Prime 524921 := by norm_num
theorem hc1524921 : (K28Cubic.c1 : ZMod 524921) ≠ 0 := by decide
theorem hpExp524921 : ¬ 524921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 524921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp524933 : Nat.Prime 524933 := by norm_num
theorem hc1524933 : (K28Cubic.c1 : ZMod 524933) ≠ 0 := by decide
theorem hpExp524933 : ¬ 524933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 524933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp524941 : Nat.Prime 524941 := by norm_num
theorem hc1524941 : (K28Cubic.c1 : ZMod 524941) ≠ 0 := by decide
theorem hpExp524941 : ¬ 524941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 524941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp524957 : Nat.Prime 524957 := by norm_num
theorem hc1524957 : (K28Cubic.c1 : ZMod 524957) ≠ 0 := by decide
theorem hpExp524957 : ¬ 524957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 524957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp524959 : Nat.Prime 524959 := by norm_num
theorem hc1524959 : (K28Cubic.c1 : ZMod 524959) ≠ 0 := by decide
theorem hpExp524959 : ¬ 524959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 524959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp524963 : Nat.Prime 524963 := by norm_num
theorem hc1524963 : (K28Cubic.c1 : ZMod 524963) ≠ 0 := by decide
theorem hpExp524963 : ¬ 524963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 524963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp524969 : Nat.Prime 524969 := by norm_num
theorem hc1524969 : (K28Cubic.c1 : ZMod 524969) ≠ 0 := by decide
theorem hpExp524969 : ¬ 524969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 524969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp524981 : Nat.Prime 524981 := by norm_num
theorem hc1524981 : (K28Cubic.c1 : ZMod 524981) ≠ 0 := by decide
theorem hpExp524981 : ¬ 524981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 524981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp524999 : Nat.Prime 524999 := by norm_num
theorem hc1524999 : (K28Cubic.c1 : ZMod 524999) ≠ 0 := by decide
theorem hpExp524999 : ¬ 524999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 524999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp525001 : Nat.Prime 525001 := by norm_num
theorem hc1525001 : (K28Cubic.c1 : ZMod 525001) ≠ 0 := by decide
theorem hpExp525001 : ¬ 525001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 525001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp525017 : Nat.Prime 525017 := by norm_num
theorem hc1525017 : (K28Cubic.c1 : ZMod 525017) ≠ 0 := by decide
theorem hpExp525017 : ¬ 525017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 525017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp525043 : Nat.Prime 525043 := by norm_num
theorem hc1525043 : (K28Cubic.c1 : ZMod 525043) ≠ 0 := by decide
theorem hpExp525043 : ¬ 525043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 525043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp525101 : Nat.Prime 525101 := by norm_num
theorem hc1525101 : (K28Cubic.c1 : ZMod 525101) ≠ 0 := by decide
theorem hpExp525101 : ¬ 525101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 525101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp525127 : Nat.Prime 525127 := by norm_num
theorem hc1525127 : (K28Cubic.c1 : ZMod 525127) ≠ 0 := by decide
theorem hpExp525127 : ¬ 525127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 525127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp525137 : Nat.Prime 525137 := by norm_num
theorem hc1525137 : (K28Cubic.c1 : ZMod 525137) ≠ 0 := by decide
theorem hpExp525137 : ¬ 525137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 525137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp525143 : Nat.Prime 525143 := by norm_num
theorem hc1525143 : (K28Cubic.c1 : ZMod 525143) ≠ 0 := by decide
theorem hpExp525143 : ¬ 525143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 525143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp525157 : Nat.Prime 525157 := by norm_num
theorem hc1525157 : (K28Cubic.c1 : ZMod 525157) ≠ 0 := by decide
theorem hpExp525157 : ¬ 525157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 525157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp525191 : Nat.Prime 525191 := by norm_num
theorem hc1525191 : (K28Cubic.c1 : ZMod 525191) ≠ 0 := by decide
theorem hpExp525191 : ¬ 525191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 525191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp525193 : Nat.Prime 525193 := by norm_num
theorem hc1525193 : (K28Cubic.c1 : ZMod 525193) ≠ 0 := by decide
theorem hpExp525193 : ¬ 525193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 525193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp525199 : Nat.Prime 525199 := by norm_num
theorem hc1525199 : (K28Cubic.c1 : ZMod 525199) ≠ 0 := by decide
theorem hpExp525199 : ¬ 525199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 525199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp525209 : Nat.Prime 525209 := by norm_num
theorem hc1525209 : (K28Cubic.c1 : ZMod 525209) ≠ 0 := by decide
theorem hpExp525209 : ¬ 525209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 525209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp525221 : Nat.Prime 525221 := by norm_num
theorem hc1525221 : (K28Cubic.c1 : ZMod 525221) ≠ 0 := by decide
theorem hpExp525221 : ¬ 525221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 525221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp525247 : Nat.Prime 525247 := by norm_num
theorem hc1525247 : (K28Cubic.c1 : ZMod 525247) ≠ 0 := by decide
theorem hpExp525247 : ¬ 525247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 525247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp525253 : Nat.Prime 525253 := by norm_num
theorem hc1525253 : (K28Cubic.c1 : ZMod 525253) ≠ 0 := by decide
theorem hpExp525253 : ¬ 525253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 525253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp525257 : Nat.Prime 525257 := by norm_num
theorem hc1525257 : (K28Cubic.c1 : ZMod 525257) ≠ 0 := by decide
theorem hpExp525257 : ¬ 525257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 525257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp525313 : Nat.Prime 525313 := by norm_num
theorem hc1525313 : (K28Cubic.c1 : ZMod 525313) ≠ 0 := by decide
theorem hpExp525313 : ¬ 525313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 525313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp525353 : Nat.Prime 525353 := by norm_num
theorem hc1525353 : (K28Cubic.c1 : ZMod 525353) ≠ 0 := by decide
theorem hpExp525353 : ¬ 525353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 525353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp525359 : Nat.Prime 525359 := by norm_num
theorem hc1525359 : (K28Cubic.c1 : ZMod 525359) ≠ 0 := by decide
theorem hpExp525359 : ¬ 525359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 525359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp525361 : Nat.Prime 525361 := by norm_num
theorem hc1525361 : (K28Cubic.c1 : ZMod 525361) ≠ 0 := by decide
theorem hpExp525361 : ¬ 525361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 525361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp525397 : Nat.Prime 525397 := by norm_num
theorem hc1525397 : (K28Cubic.c1 : ZMod 525397) ≠ 0 := by decide
theorem hpExp525397 : ¬ 525397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 525397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp525409 : Nat.Prime 525409 := by norm_num
theorem hc1525409 : (K28Cubic.c1 : ZMod 525409) ≠ 0 := by decide
theorem hpExp525409 : ¬ 525409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 525409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp525433 : Nat.Prime 525433 := by norm_num
theorem hc1525433 : (K28Cubic.c1 : ZMod 525433) ≠ 0 := by decide
theorem hpExp525433 : ¬ 525433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 525433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp525457 : Nat.Prime 525457 := by norm_num
theorem hc1525457 : (K28Cubic.c1 : ZMod 525457) ≠ 0 := by decide
theorem hpExp525457 : ¬ 525457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 525457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp525461 : Nat.Prime 525461 := by norm_num
theorem hc1525461 : (K28Cubic.c1 : ZMod 525461) ≠ 0 := by decide
theorem hpExp525461 : ¬ 525461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 525461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp525467 : Nat.Prime 525467 := by norm_num
theorem hc1525467 : (K28Cubic.c1 : ZMod 525467) ≠ 0 := by decide
theorem hpExp525467 : ¬ 525467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 525467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp525493 : Nat.Prime 525493 := by norm_num
theorem hc1525493 : (K28Cubic.c1 : ZMod 525493) ≠ 0 := by decide
theorem hpExp525493 : ¬ 525493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 525493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp525529 : Nat.Prime 525529 := by norm_num
theorem hc1525529 : (K28Cubic.c1 : ZMod 525529) ≠ 0 := by decide
theorem hpExp525529 : ¬ 525529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 525529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp525541 : Nat.Prime 525541 := by norm_num
theorem hc1525541 : (K28Cubic.c1 : ZMod 525541) ≠ 0 := by decide
theorem hpExp525541 : ¬ 525541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 525541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp525583 : Nat.Prime 525583 := by norm_num
theorem hc1525583 : (K28Cubic.c1 : ZMod 525583) ≠ 0 := by decide
theorem hpExp525583 : ¬ 525583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 525583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp525599 : Nat.Prime 525599 := by norm_num
theorem hc1525599 : (K28Cubic.c1 : ZMod 525599) ≠ 0 := by decide
theorem hpExp525599 : ¬ 525599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 525599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp525649 : Nat.Prime 525649 := by norm_num
theorem hc1525649 : (K28Cubic.c1 : ZMod 525649) ≠ 0 := by decide
theorem hpExp525649 : ¬ 525649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 525649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp525671 : Nat.Prime 525671 := by norm_num
theorem hc1525671 : (K28Cubic.c1 : ZMod 525671) ≠ 0 := by decide
theorem hpExp525671 : ¬ 525671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 525671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp525709 : Nat.Prime 525709 := by norm_num
theorem hc1525709 : (K28Cubic.c1 : ZMod 525709) ≠ 0 := by decide
theorem hpExp525709 : ¬ 525709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 525709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp525719 : Nat.Prime 525719 := by norm_num
theorem hc1525719 : (K28Cubic.c1 : ZMod 525719) ≠ 0 := by decide
theorem hpExp525719 : ¬ 525719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 525719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp525727 : Nat.Prime 525727 := by norm_num
theorem hc1525727 : (K28Cubic.c1 : ZMod 525727) ≠ 0 := by decide
theorem hpExp525727 : ¬ 525727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 525727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp525731 : Nat.Prime 525731 := by norm_num
theorem hc1525731 : (K28Cubic.c1 : ZMod 525731) ≠ 0 := by decide
theorem hpExp525731 : ¬ 525731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 525731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp525769 : Nat.Prime 525769 := by norm_num
theorem hc1525769 : (K28Cubic.c1 : ZMod 525769) ≠ 0 := by decide
theorem hpExp525769 : ¬ 525769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 525769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp525773 : Nat.Prime 525773 := by norm_num
theorem hc1525773 : (K28Cubic.c1 : ZMod 525773) ≠ 0 := by decide
theorem hpExp525773 : ¬ 525773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 525773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp525809 : Nat.Prime 525809 := by norm_num
theorem hc1525809 : (K28Cubic.c1 : ZMod 525809) ≠ 0 := by decide
theorem hpExp525809 : ¬ 525809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 525809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp525817 : Nat.Prime 525817 := by norm_num
theorem hc1525817 : (K28Cubic.c1 : ZMod 525817) ≠ 0 := by decide
theorem hpExp525817 : ¬ 525817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 525817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp525869 : Nat.Prime 525869 := by norm_num
theorem hc1525869 : (K28Cubic.c1 : ZMod 525869) ≠ 0 := by decide
theorem hpExp525869 : ¬ 525869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 525869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp525871 : Nat.Prime 525871 := by norm_num
theorem hc1525871 : (K28Cubic.c1 : ZMod 525871) ≠ 0 := by decide
theorem hpExp525871 : ¬ 525871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 525871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp525887 : Nat.Prime 525887 := by norm_num
theorem hc1525887 : (K28Cubic.c1 : ZMod 525887) ≠ 0 := by decide
theorem hpExp525887 : ¬ 525887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 525887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp525893 : Nat.Prime 525893 := by norm_num
theorem hc1525893 : (K28Cubic.c1 : ZMod 525893) ≠ 0 := by decide
theorem hpExp525893 : ¬ 525893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 525893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp525913 : Nat.Prime 525913 := by norm_num
theorem hc1525913 : (K28Cubic.c1 : ZMod 525913) ≠ 0 := by decide
theorem hpExp525913 : ¬ 525913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 525913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp525937 : Nat.Prime 525937 := by norm_num
theorem hc1525937 : (K28Cubic.c1 : ZMod 525937) ≠ 0 := by decide
theorem hpExp525937 : ¬ 525937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 525937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp525949 : Nat.Prime 525949 := by norm_num
theorem hc1525949 : (K28Cubic.c1 : ZMod 525949) ≠ 0 := by decide
theorem hpExp525949 : ¬ 525949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 525949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp525961 : Nat.Prime 525961 := by norm_num
theorem hc1525961 : (K28Cubic.c1 : ZMod 525961) ≠ 0 := by decide
theorem hpExp525961 : ¬ 525961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 525961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp525983 : Nat.Prime 525983 := by norm_num
theorem hc1525983 : (K28Cubic.c1 : ZMod 525983) ≠ 0 := by decide
theorem hpExp525983 : ¬ 525983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 525983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp526049 : Nat.Prime 526049 := by norm_num
theorem hc1526049 : (K28Cubic.c1 : ZMod 526049) ≠ 0 := by decide
theorem hpExp526049 : ¬ 526049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 526049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp526063 : Nat.Prime 526063 := by norm_num
theorem hc1526063 : (K28Cubic.c1 : ZMod 526063) ≠ 0 := by decide
theorem hpExp526063 : ¬ 526063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 526063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp526073 : Nat.Prime 526073 := by norm_num
theorem hc1526073 : (K28Cubic.c1 : ZMod 526073) ≠ 0 := by decide
theorem hpExp526073 : ¬ 526073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 526073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp526121 : Nat.Prime 526121 := by norm_num
theorem hc1526121 : (K28Cubic.c1 : ZMod 526121) ≠ 0 := by decide
theorem hpExp526121 : ¬ 526121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 526121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp526159 : Nat.Prime 526159 := by norm_num
theorem hc1526159 : (K28Cubic.c1 : ZMod 526159) ≠ 0 := by decide
theorem hpExp526159 : ¬ 526159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 526159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp526189 : Nat.Prime 526189 := by norm_num
theorem hc1526189 : (K28Cubic.c1 : ZMod 526189) ≠ 0 := by decide
theorem hpExp526189 : ¬ 526189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 526189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp526193 : Nat.Prime 526193 := by norm_num
theorem hc1526193 : (K28Cubic.c1 : ZMod 526193) ≠ 0 := by decide
theorem hpExp526193 : ¬ 526193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 526193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp526213 : Nat.Prime 526213 := by norm_num
theorem hc1526213 : (K28Cubic.c1 : ZMod 526213) ≠ 0 := by decide
theorem hpExp526213 : ¬ 526213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 526213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp526223 : Nat.Prime 526223 := by norm_num
theorem hc1526223 : (K28Cubic.c1 : ZMod 526223) ≠ 0 := by decide
theorem hpExp526223 : ¬ 526223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 526223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp526231 : Nat.Prime 526231 := by norm_num
theorem hc1526231 : (K28Cubic.c1 : ZMod 526231) ≠ 0 := by decide
theorem hpExp526231 : ¬ 526231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 526231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp526271 : Nat.Prime 526271 := by norm_num
theorem hc1526271 : (K28Cubic.c1 : ZMod 526271) ≠ 0 := by decide
theorem hpExp526271 : ¬ 526271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 526271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp526283 : Nat.Prime 526283 := by norm_num
theorem hc1526283 : (K28Cubic.c1 : ZMod 526283) ≠ 0 := by decide
theorem hpExp526283 : ¬ 526283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 526283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp526297 : Nat.Prime 526297 := by norm_num
theorem hc1526297 : (K28Cubic.c1 : ZMod 526297) ≠ 0 := by decide
theorem hpExp526297 : ¬ 526297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 526297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp526307 : Nat.Prime 526307 := by norm_num
theorem hc1526307 : (K28Cubic.c1 : ZMod 526307) ≠ 0 := by decide
theorem hpExp526307 : ¬ 526307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 526307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp526367 : Nat.Prime 526367 := by norm_num
theorem hc1526367 : (K28Cubic.c1 : ZMod 526367) ≠ 0 := by decide
theorem hpExp526367 : ¬ 526367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 526367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp526373 : Nat.Prime 526373 := by norm_num
theorem hc1526373 : (K28Cubic.c1 : ZMod 526373) ≠ 0 := by decide
theorem hpExp526373 : ¬ 526373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 526373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp526381 : Nat.Prime 526381 := by norm_num
theorem hc1526381 : (K28Cubic.c1 : ZMod 526381) ≠ 0 := by decide
theorem hpExp526381 : ¬ 526381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 526381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp526387 : Nat.Prime 526387 := by norm_num
theorem hc1526387 : (K28Cubic.c1 : ZMod 526387) ≠ 0 := by decide
theorem hpExp526387 : ¬ 526387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 526387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp526391 : Nat.Prime 526391 := by norm_num
theorem hc1526391 : (K28Cubic.c1 : ZMod 526391) ≠ 0 := by decide
theorem hpExp526391 : ¬ 526391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 526391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp526397 : Nat.Prime 526397 := by norm_num
theorem hc1526397 : (K28Cubic.c1 : ZMod 526397) ≠ 0 := by decide
theorem hpExp526397 : ¬ 526397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 526397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp526423 : Nat.Prime 526423 := by norm_num
theorem hc1526423 : (K28Cubic.c1 : ZMod 526423) ≠ 0 := by decide
theorem hpExp526423 : ¬ 526423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 526423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp526441 : Nat.Prime 526441 := by norm_num
theorem hc1526441 : (K28Cubic.c1 : ZMod 526441) ≠ 0 := by decide
theorem hpExp526441 : ¬ 526441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 526441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp526453 : Nat.Prime 526453 := by norm_num
theorem hc1526453 : (K28Cubic.c1 : ZMod 526453) ≠ 0 := by decide
theorem hpExp526453 : ¬ 526453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 526453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp526459 : Nat.Prime 526459 := by norm_num
theorem hc1526459 : (K28Cubic.c1 : ZMod 526459) ≠ 0 := by decide
theorem hpExp526459 : ¬ 526459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 526459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp526483 : Nat.Prime 526483 := by norm_num
theorem hc1526483 : (K28Cubic.c1 : ZMod 526483) ≠ 0 := by decide
theorem hpExp526483 : ¬ 526483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 526483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp526499 : Nat.Prime 526499 := by norm_num
theorem hc1526499 : (K28Cubic.c1 : ZMod 526499) ≠ 0 := by decide
theorem hpExp526499 : ¬ 526499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 526499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp526501 : Nat.Prime 526501 := by norm_num
theorem hc1526501 : (K28Cubic.c1 : ZMod 526501) ≠ 0 := by decide
theorem hpExp526501 : ¬ 526501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 526501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp526511 : Nat.Prime 526511 := by norm_num
theorem hc1526511 : (K28Cubic.c1 : ZMod 526511) ≠ 0 := by decide
theorem hpExp526511 : ¬ 526511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 526511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp526531 : Nat.Prime 526531 := by norm_num
theorem hc1526531 : (K28Cubic.c1 : ZMod 526531) ≠ 0 := by decide
theorem hpExp526531 : ¬ 526531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 526531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp526543 : Nat.Prime 526543 := by norm_num
theorem hc1526543 : (K28Cubic.c1 : ZMod 526543) ≠ 0 := by decide
theorem hpExp526543 : ¬ 526543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 526543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp526571 : Nat.Prime 526571 := by norm_num
theorem hc1526571 : (K28Cubic.c1 : ZMod 526571) ≠ 0 := by decide
theorem hpExp526571 : ¬ 526571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 526571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp526573 : Nat.Prime 526573 := by norm_num
theorem hc1526573 : (K28Cubic.c1 : ZMod 526573) ≠ 0 := by decide
theorem hpExp526573 : ¬ 526573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 526573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp526583 : Nat.Prime 526583 := by norm_num
theorem hc1526583 : (K28Cubic.c1 : ZMod 526583) ≠ 0 := by decide
theorem hpExp526583 : ¬ 526583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 526583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp526601 : Nat.Prime 526601 := by norm_num
theorem hc1526601 : (K28Cubic.c1 : ZMod 526601) ≠ 0 := by decide
theorem hpExp526601 : ¬ 526601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 526601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp526637 : Nat.Prime 526637 := by norm_num
theorem hc1526637 : (K28Cubic.c1 : ZMod 526637) ≠ 0 := by decide
theorem hpExp526637 : ¬ 526637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 526637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp526651 : Nat.Prime 526651 := by norm_num
theorem hc1526651 : (K28Cubic.c1 : ZMod 526651) ≠ 0 := by decide
theorem hpExp526651 : ¬ 526651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 526651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp526657 : Nat.Prime 526657 := by norm_num
theorem hc1526657 : (K28Cubic.c1 : ZMod 526657) ≠ 0 := by decide
theorem hpExp526657 : ¬ 526657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 526657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp526679 : Nat.Prime 526679 := by norm_num
theorem hc1526679 : (K28Cubic.c1 : ZMod 526679) ≠ 0 := by decide
theorem hpExp526679 : ¬ 526679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 526679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp526681 : Nat.Prime 526681 := by norm_num
theorem hc1526681 : (K28Cubic.c1 : ZMod 526681) ≠ 0 := by decide
theorem hpExp526681 : ¬ 526681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 526681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp526703 : Nat.Prime 526703 := by norm_num
theorem hc1526703 : (K28Cubic.c1 : ZMod 526703) ≠ 0 := by decide
theorem hpExp526703 : ¬ 526703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 526703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp526709 : Nat.Prime 526709 := by norm_num
theorem hc1526709 : (K28Cubic.c1 : ZMod 526709) ≠ 0 := by decide
theorem hpExp526709 : ¬ 526709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 526709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp526733 : Nat.Prime 526733 := by norm_num
theorem hc1526733 : (K28Cubic.c1 : ZMod 526733) ≠ 0 := by decide
theorem hpExp526733 : ¬ 526733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 526733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp526739 : Nat.Prime 526739 := by norm_num
theorem hc1526739 : (K28Cubic.c1 : ZMod 526739) ≠ 0 := by decide
theorem hpExp526739 : ¬ 526739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 526739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp526741 : Nat.Prime 526741 := by norm_num
theorem hc1526741 : (K28Cubic.c1 : ZMod 526741) ≠ 0 := by decide
theorem hpExp526741 : ¬ 526741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 526741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp526759 : Nat.Prime 526759 := by norm_num
theorem hc1526759 : (K28Cubic.c1 : ZMod 526759) ≠ 0 := by decide
theorem hpExp526759 : ¬ 526759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 526759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp526763 : Nat.Prime 526763 := by norm_num
theorem hc1526763 : (K28Cubic.c1 : ZMod 526763) ≠ 0 := by decide
theorem hpExp526763 : ¬ 526763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 526763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp526829 : Nat.Prime 526829 := by norm_num
theorem hc1526829 : (K28Cubic.c1 : ZMod 526829) ≠ 0 := by decide
theorem hpExp526829 : ¬ 526829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 526829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp526831 : Nat.Prime 526831 := by norm_num
theorem hc1526831 : (K28Cubic.c1 : ZMod 526831) ≠ 0 := by decide
theorem hpExp526831 : ¬ 526831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 526831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp526853 : Nat.Prime 526853 := by norm_num
theorem hc1526853 : (K28Cubic.c1 : ZMod 526853) ≠ 0 := by decide
theorem hpExp526853 : ¬ 526853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 526853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp526859 : Nat.Prime 526859 := by norm_num
theorem hc1526859 : (K28Cubic.c1 : ZMod 526859) ≠ 0 := by decide
theorem hpExp526859 : ¬ 526859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 526859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp526871 : Nat.Prime 526871 := by norm_num
theorem hc1526871 : (K28Cubic.c1 : ZMod 526871) ≠ 0 := by decide
theorem hpExp526871 : ¬ 526871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 526871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp526909 : Nat.Prime 526909 := by norm_num
theorem hc1526909 : (K28Cubic.c1 : ZMod 526909) ≠ 0 := by decide
theorem hpExp526909 : ¬ 526909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 526909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp526913 : Nat.Prime 526913 := by norm_num
theorem hc1526913 : (K28Cubic.c1 : ZMod 526913) ≠ 0 := by decide
theorem hpExp526913 : ¬ 526913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 526913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp526931 : Nat.Prime 526931 := by norm_num
theorem hc1526931 : (K28Cubic.c1 : ZMod 526931) ≠ 0 := by decide
theorem hpExp526931 : ¬ 526931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 526931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp526951 : Nat.Prime 526951 := by norm_num
theorem hc1526951 : (K28Cubic.c1 : ZMod 526951) ≠ 0 := by decide
theorem hpExp526951 : ¬ 526951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 526951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp526957 : Nat.Prime 526957 := by norm_num
theorem hc1526957 : (K28Cubic.c1 : ZMod 526957) ≠ 0 := by decide
theorem hpExp526957 : ¬ 526957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 526957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp526997 : Nat.Prime 526997 := by norm_num
theorem hc1526997 : (K28Cubic.c1 : ZMod 526997) ≠ 0 := by decide
theorem hpExp526997 : ¬ 526997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 526997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp527063 : Nat.Prime 527063 := by norm_num
theorem hc1527063 : (K28Cubic.c1 : ZMod 527063) ≠ 0 := by decide
theorem hpExp527063 : ¬ 527063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 527063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp527069 : Nat.Prime 527069 := by norm_num
theorem hc1527069 : (K28Cubic.c1 : ZMod 527069) ≠ 0 := by decide
theorem hpExp527069 : ¬ 527069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 527069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp527081 : Nat.Prime 527081 := by norm_num
theorem hc1527081 : (K28Cubic.c1 : ZMod 527081) ≠ 0 := by decide
theorem hpExp527081 : ¬ 527081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 527081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp527123 : Nat.Prime 527123 := by norm_num
theorem hc1527123 : (K28Cubic.c1 : ZMod 527123) ≠ 0 := by decide
theorem hpExp527123 : ¬ 527123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 527123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp527129 : Nat.Prime 527129 := by norm_num
theorem hc1527129 : (K28Cubic.c1 : ZMod 527129) ≠ 0 := by decide
theorem hpExp527129 : ¬ 527129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 527129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp527143 : Nat.Prime 527143 := by norm_num
theorem hc1527143 : (K28Cubic.c1 : ZMod 527143) ≠ 0 := by decide
theorem hpExp527143 : ¬ 527143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 527143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp527161 : Nat.Prime 527161 := by norm_num
theorem hc1527161 : (K28Cubic.c1 : ZMod 527161) ≠ 0 := by decide
theorem hpExp527161 : ¬ 527161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 527161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp527179 : Nat.Prime 527179 := by norm_num
theorem hc1527179 : (K28Cubic.c1 : ZMod 527179) ≠ 0 := by decide
theorem hpExp527179 : ¬ 527179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 527179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp527237 : Nat.Prime 527237 := by norm_num
theorem hc1527237 : (K28Cubic.c1 : ZMod 527237) ≠ 0 := by decide
theorem hpExp527237 : ¬ 527237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 527237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp527251 : Nat.Prime 527251 := by norm_num
theorem hc1527251 : (K28Cubic.c1 : ZMod 527251) ≠ 0 := by decide
theorem hpExp527251 : ¬ 527251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 527251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp527273 : Nat.Prime 527273 := by norm_num
theorem hc1527273 : (K28Cubic.c1 : ZMod 527273) ≠ 0 := by decide
theorem hpExp527273 : ¬ 527273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 527273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp527281 : Nat.Prime 527281 := by norm_num
theorem hc1527281 : (K28Cubic.c1 : ZMod 527281) ≠ 0 := by decide
theorem hpExp527281 : ¬ 527281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 527281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp527291 : Nat.Prime 527291 := by norm_num
theorem hc1527291 : (K28Cubic.c1 : ZMod 527291) ≠ 0 := by decide
theorem hpExp527291 : ¬ 527291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 527291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp527327 : Nat.Prime 527327 := by norm_num
theorem hc1527327 : (K28Cubic.c1 : ZMod 527327) ≠ 0 := by decide
theorem hpExp527327 : ¬ 527327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 527327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp527333 : Nat.Prime 527333 := by norm_num
theorem hc1527333 : (K28Cubic.c1 : ZMod 527333) ≠ 0 := by decide
theorem hpExp527333 : ¬ 527333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 527333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp527347 : Nat.Prime 527347 := by norm_num
theorem hc1527347 : (K28Cubic.c1 : ZMod 527347) ≠ 0 := by decide
theorem hpExp527347 : ¬ 527347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 527347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp527353 : Nat.Prime 527353 := by norm_num
theorem hc1527353 : (K28Cubic.c1 : ZMod 527353) ≠ 0 := by decide
theorem hpExp527353 : ¬ 527353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 527353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp527393 : Nat.Prime 527393 := by norm_num
theorem hc1527393 : (K28Cubic.c1 : ZMod 527393) ≠ 0 := by decide
theorem hpExp527393 : ¬ 527393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 527393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp527399 : Nat.Prime 527399 := by norm_num
theorem hc1527399 : (K28Cubic.c1 : ZMod 527399) ≠ 0 := by decide
theorem hpExp527399 : ¬ 527399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 527399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp527407 : Nat.Prime 527407 := by norm_num
theorem hc1527407 : (K28Cubic.c1 : ZMod 527407) ≠ 0 := by decide
theorem hpExp527407 : ¬ 527407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 527407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp527419 : Nat.Prime 527419 := by norm_num
theorem hc1527419 : (K28Cubic.c1 : ZMod 527419) ≠ 0 := by decide
theorem hpExp527419 : ¬ 527419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 527419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp527441 : Nat.Prime 527441 := by norm_num
theorem hc1527441 : (K28Cubic.c1 : ZMod 527441) ≠ 0 := by decide
theorem hpExp527441 : ¬ 527441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 527441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp527453 : Nat.Prime 527453 := by norm_num
theorem hc1527453 : (K28Cubic.c1 : ZMod 527453) ≠ 0 := by decide
theorem hpExp527453 : ¬ 527453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 527453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp527489 : Nat.Prime 527489 := by norm_num
theorem hc1527489 : (K28Cubic.c1 : ZMod 527489) ≠ 0 := by decide
theorem hpExp527489 : ¬ 527489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 527489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp527563 : Nat.Prime 527563 := by norm_num
theorem hc1527563 : (K28Cubic.c1 : ZMod 527563) ≠ 0 := by decide
theorem hpExp527563 : ¬ 527563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 527563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp527581 : Nat.Prime 527581 := by norm_num
theorem hc1527581 : (K28Cubic.c1 : ZMod 527581) ≠ 0 := by decide
theorem hpExp527581 : ¬ 527581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 527581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp527591 : Nat.Prime 527591 := by norm_num
theorem hc1527591 : (K28Cubic.c1 : ZMod 527591) ≠ 0 := by decide
theorem hpExp527591 : ¬ 527591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 527591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp527599 : Nat.Prime 527599 := by norm_num
theorem hc1527599 : (K28Cubic.c1 : ZMod 527599) ≠ 0 := by decide
theorem hpExp527599 : ¬ 527599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 527599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp527603 : Nat.Prime 527603 := by norm_num
theorem hc1527603 : (K28Cubic.c1 : ZMod 527603) ≠ 0 := by decide
theorem hpExp527603 : ¬ 527603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 527603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp527623 : Nat.Prime 527623 := by norm_num
theorem hc1527623 : (K28Cubic.c1 : ZMod 527623) ≠ 0 := by decide
theorem hpExp527623 : ¬ 527623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 527623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp527671 : Nat.Prime 527671 := by norm_num
theorem hc1527671 : (K28Cubic.c1 : ZMod 527671) ≠ 0 := by decide
theorem hpExp527671 : ¬ 527671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 527671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp527699 : Nat.Prime 527699 := by norm_num
theorem hc1527699 : (K28Cubic.c1 : ZMod 527699) ≠ 0 := by decide
theorem hpExp527699 : ¬ 527699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 527699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp527701 : Nat.Prime 527701 := by norm_num
theorem hc1527701 : (K28Cubic.c1 : ZMod 527701) ≠ 0 := by decide
theorem hpExp527701 : ¬ 527701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 527701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp527729 : Nat.Prime 527729 := by norm_num
theorem hc1527729 : (K28Cubic.c1 : ZMod 527729) ≠ 0 := by decide
theorem hpExp527729 : ¬ 527729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 527729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp527741 : Nat.Prime 527741 := by norm_num
theorem hc1527741 : (K28Cubic.c1 : ZMod 527741) ≠ 0 := by decide
theorem hpExp527741 : ¬ 527741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 527741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp527749 : Nat.Prime 527749 := by norm_num
theorem hc1527749 : (K28Cubic.c1 : ZMod 527749) ≠ 0 := by decide
theorem hpExp527749 : ¬ 527749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 527749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp527753 : Nat.Prime 527753 := by norm_num
theorem hc1527753 : (K28Cubic.c1 : ZMod 527753) ≠ 0 := by decide
theorem hpExp527753 : ¬ 527753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 527753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp527789 : Nat.Prime 527789 := by norm_num
theorem hc1527789 : (K28Cubic.c1 : ZMod 527789) ≠ 0 := by decide
theorem hpExp527789 : ¬ 527789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 527789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp527819 : Nat.Prime 527819 := by norm_num
theorem hc1527819 : (K28Cubic.c1 : ZMod 527819) ≠ 0 := by decide
theorem hpExp527819 : ¬ 527819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 527819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp527843 : Nat.Prime 527843 := by norm_num
theorem hc1527843 : (K28Cubic.c1 : ZMod 527843) ≠ 0 := by decide
theorem hpExp527843 : ¬ 527843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 527843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp527909 : Nat.Prime 527909 := by norm_num
theorem hc1527909 : (K28Cubic.c1 : ZMod 527909) ≠ 0 := by decide
theorem hpExp527909 : ¬ 527909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 527909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block43264

/-- Raw-root certificates 43264 through 43519; original columns are stored explicitly. -/
def cert43264 : Fin 256 → RootCert := ![
  { original := ⟨43281, by norm_num⟩, p := 524521, hp := Block43264.hp524521, r := 436754, t := 435716, hrt := by decide, hc1 := Block43264.hc1524521, hpExp := Block43264.hpExp524521, ht := by decide },
  { original := ⟨43282, by norm_num⟩, p := 524591, hp := Block43264.hp524591, r := 482507, t := 240203, hrt := by decide, hc1 := Block43264.hc1524591, hpExp := Block43264.hpExp524591, ht := by decide },
  { original := ⟨43283, by norm_num⟩, p := 524599, hp := Block43264.hp524599, r := 409494, t := 324043, hrt := by decide, hc1 := Block43264.hc1524599, hpExp := Block43264.hpExp524599, ht := by decide },
  { original := ⟨43284, by norm_num⟩, p := 524669, hp := Block43264.hp524669, r := 502587, t := 473236, hrt := by decide, hc1 := Block43264.hc1524669, hpExp := Block43264.hpExp524669, ht := by decide },
  { original := ⟨43285, by norm_num⟩, p := 524707, hp := Block43264.hp524707, r := 52286, t := 510168, hrt := by decide, hc1 := Block43264.hc1524707, hpExp := Block43264.hpExp524707, ht := by decide },
  { original := ⟨43286, by norm_num⟩, p := 524789, hp := Block43264.hp524789, r := 225610, t := 168153, hrt := by decide, hc1 := Block43264.hc1524789, hpExp := Block43264.hpExp524789, ht := by decide },
  { original := ⟨43287, by norm_num⟩, p := 524801, hp := Block43264.hp524801, r := 474544, t := 354833, hrt := by decide, hc1 := Block43264.hc1524801, hpExp := Block43264.hpExp524801, ht := by decide },
  { original := ⟨43288, by norm_num⟩, p := 524803, hp := Block43264.hp524803, r := 179105, t := 280876, hrt := by decide, hc1 := Block43264.hc1524803, hpExp := Block43264.hpExp524803, ht := by decide },
  { original := ⟨43289, by norm_num⟩, p := 524803, hp := Block43264.hp524803, r := 372529, t := 470816, hrt := by decide, hc1 := Block43264.hc1524803, hpExp := Block43264.hpExp524803, ht := by decide },
  { original := ⟨43290, by norm_num⟩, p := 524803, hp := Block43264.hp524803, r := 381344, t := 297914, hrt := by decide, hc1 := Block43264.hc1524803, hpExp := Block43264.hpExp524803, ht := by decide },
  { original := ⟨43291, by norm_num⟩, p := 524827, hp := Block43264.hp524827, r := 34276, t := 361501, hrt := by decide, hc1 := Block43264.hc1524827, hpExp := Block43264.hpExp524827, ht := by decide },
  { original := ⟨43292, by norm_num⟩, p := 524831, hp := Block43264.hp524831, r := 406936, t := 67022, hrt := by decide, hc1 := Block43264.hc1524831, hpExp := Block43264.hpExp524831, ht := by decide },
  { original := ⟨43293, by norm_num⟩, p := 524863, hp := Block43264.hp524863, r := 362273, t := 429500, hrt := by decide, hc1 := Block43264.hc1524863, hpExp := Block43264.hpExp524863, ht := by decide },
  { original := ⟨43294, by norm_num⟩, p := 524863, hp := Block43264.hp524863, r := 487425, t := 265868, hrt := by decide, hc1 := Block43264.hc1524863, hpExp := Block43264.hpExp524863, ht := by decide },
  { original := ⟨43295, by norm_num⟩, p := 524863, hp := Block43264.hp524863, r := 497137, t := 354358, hrt := by decide, hc1 := Block43264.hc1524863, hpExp := Block43264.hpExp524863, ht := by decide },
  { original := ⟨43296, by norm_num⟩, p := 524869, hp := Block43264.hp524869, r := 129327, t := 82710, hrt := by decide, hc1 := Block43264.hc1524869, hpExp := Block43264.hpExp524869, ht := by decide },
  { original := ⟨43297, by norm_num⟩, p := 524873, hp := Block43264.hp524873, r := 141368, t := 425513, hrt := by decide, hc1 := Block43264.hc1524873, hpExp := Block43264.hpExp524873, ht := by decide },
  { original := ⟨43298, by norm_num⟩, p := 524893, hp := Block43264.hp524893, r := 2189, t := 72296, hrt := by decide, hc1 := Block43264.hc1524893, hpExp := Block43264.hpExp524893, ht := by decide },
  { original := ⟨43299, by norm_num⟩, p := 524893, hp := Block43264.hp524893, r := 65021, t := 265946, hrt := by decide, hc1 := Block43264.hc1524893, hpExp := Block43264.hpExp524893, ht := by decide },
  { original := ⟨43300, by norm_num⟩, p := 524893, hp := Block43264.hp524893, r := 330891, t := 186651, hrt := by decide, hc1 := Block43264.hc1524893, hpExp := Block43264.hpExp524893, ht := by decide },
  { original := ⟨43301, by norm_num⟩, p := 524899, hp := Block43264.hp524899, r := 162108, t := 353170, hrt := by decide, hc1 := Block43264.hc1524899, hpExp := Block43264.hpExp524899, ht := by decide },
  { original := ⟨43302, by norm_num⟩, p := 524899, hp := Block43264.hp524899, r := 328498, t := 169422, hrt := by decide, hc1 := Block43264.hc1524899, hpExp := Block43264.hpExp524899, ht := by decide },
  { original := ⟨43303, by norm_num⟩, p := 524899, hp := Block43264.hp524899, r := 384455, t := 2307, hrt := by decide, hc1 := Block43264.hc1524899, hpExp := Block43264.hpExp524899, ht := by decide },
  { original := ⟨43304, by norm_num⟩, p := 524921, hp := Block43264.hp524921, r := 32207, t := 175825, hrt := by decide, hc1 := Block43264.hc1524921, hpExp := Block43264.hpExp524921, ht := by decide },
  { original := ⟨43305, by norm_num⟩, p := 524921, hp := Block43264.hp524921, r := 35321, t := 186065, hrt := by decide, hc1 := Block43264.hc1524921, hpExp := Block43264.hpExp524921, ht := by decide },
  { original := ⟨43306, by norm_num⟩, p := 524921, hp := Block43264.hp524921, r := 161392, t := 163031, hrt := by decide, hc1 := Block43264.hc1524921, hpExp := Block43264.hpExp524921, ht := by decide },
  { original := ⟨43307, by norm_num⟩, p := 524933, hp := Block43264.hp524933, r := 120305, t := 62370, hrt := by decide, hc1 := Block43264.hc1524933, hpExp := Block43264.hpExp524933, ht := by decide },
  { original := ⟨43308, by norm_num⟩, p := 524941, hp := Block43264.hp524941, r := 99280, t := 130117, hrt := by decide, hc1 := Block43264.hc1524941, hpExp := Block43264.hpExp524941, ht := by decide },
  { original := ⟨43309, by norm_num⟩, p := 524941, hp := Block43264.hp524941, r := 191471, t := 93109, hrt := by decide, hc1 := Block43264.hc1524941, hpExp := Block43264.hpExp524941, ht := by decide },
  { original := ⟨43310, by norm_num⟩, p := 524941, hp := Block43264.hp524941, r := 499194, t := 301715, hrt := by decide, hc1 := Block43264.hc1524941, hpExp := Block43264.hpExp524941, ht := by decide },
  { original := ⟨43311, by norm_num⟩, p := 524957, hp := Block43264.hp524957, r := 341931, t := 297414, hrt := by decide, hc1 := Block43264.hc1524957, hpExp := Block43264.hpExp524957, ht := by decide },
  { original := ⟨43312, by norm_num⟩, p := 524959, hp := Block43264.hp524959, r := 515126, t := 139016, hrt := by decide, hc1 := Block43264.hc1524959, hpExp := Block43264.hpExp524959, ht := by decide },
  { original := ⟨43313, by norm_num⟩, p := 524963, hp := Block43264.hp524963, r := 404644, t := 328592, hrt := by decide, hc1 := Block43264.hc1524963, hpExp := Block43264.hpExp524963, ht := by decide },
  { original := ⟨43314, by norm_num⟩, p := 524969, hp := Block43264.hp524969, r := 31526, t := 411480, hrt := by decide, hc1 := Block43264.hc1524969, hpExp := Block43264.hpExp524969, ht := by decide },
  { original := ⟨43315, by norm_num⟩, p := 524981, hp := Block43264.hp524981, r := 92137, t := 334088, hrt := by decide, hc1 := Block43264.hc1524981, hpExp := Block43264.hpExp524981, ht := by decide },
  { original := ⟨43316, by norm_num⟩, p := 524999, hp := Block43264.hp524999, r := 106711, t := 48820, hrt := by decide, hc1 := Block43264.hc1524999, hpExp := Block43264.hpExp524999, ht := by decide },
  { original := ⟨43317, by norm_num⟩, p := 524999, hp := Block43264.hp524999, r := 236630, t := 32701, hrt := by decide, hc1 := Block43264.hc1524999, hpExp := Block43264.hpExp524999, ht := by decide },
  { original := ⟨43318, by norm_num⟩, p := 524999, hp := Block43264.hp524999, r := 452081, t := 443478, hrt := by decide, hc1 := Block43264.hc1524999, hpExp := Block43264.hpExp524999, ht := by decide },
  { original := ⟨43319, by norm_num⟩, p := 525001, hp := Block43264.hp525001, r := 392666, t := 378628, hrt := by decide, hc1 := Block43264.hc1525001, hpExp := Block43264.hpExp525001, ht := by decide },
  { original := ⟨43320, by norm_num⟩, p := 525017, hp := Block43264.hp525017, r := 251857, t := 227248, hrt := by decide, hc1 := Block43264.hc1525017, hpExp := Block43264.hpExp525017, ht := by decide },
  { original := ⟨43321, by norm_num⟩, p := 525043, hp := Block43264.hp525043, r := 504192, t := 158187, hrt := by decide, hc1 := Block43264.hc1525043, hpExp := Block43264.hpExp525043, ht := by decide },
  { original := ⟨43322, by norm_num⟩, p := 525101, hp := Block43264.hp525101, r := 77564, t := 217279, hrt := by decide, hc1 := Block43264.hc1525101, hpExp := Block43264.hpExp525101, ht := by decide },
  { original := ⟨43323, by norm_num⟩, p := 525127, hp := Block43264.hp525127, r := 155693, t := 250946, hrt := by decide, hc1 := Block43264.hc1525127, hpExp := Block43264.hpExp525127, ht := by decide },
  { original := ⟨43324, by norm_num⟩, p := 525137, hp := Block43264.hp525137, r := 34355, t := 180103, hrt := by decide, hc1 := Block43264.hc1525137, hpExp := Block43264.hpExp525137, ht := by decide },
  { original := ⟨43325, by norm_num⟩, p := 525137, hp := Block43264.hp525137, r := 61731, t := 423719, hrt := by decide, hc1 := Block43264.hc1525137, hpExp := Block43264.hpExp525137, ht := by decide },
  { original := ⟨43326, by norm_num⟩, p := 525137, hp := Block43264.hp525137, r := 258220, t := 446452, hrt := by decide, hc1 := Block43264.hc1525137, hpExp := Block43264.hpExp525137, ht := by decide },
  { original := ⟨43327, by norm_num⟩, p := 525143, hp := Block43264.hp525143, r := 409392, t := 129405, hrt := by decide, hc1 := Block43264.hc1525143, hpExp := Block43264.hpExp525143, ht := by decide },
  { original := ⟨43328, by norm_num⟩, p := 525157, hp := Block43264.hp525157, r := 507603, t := 478867, hrt := by decide, hc1 := Block43264.hc1525157, hpExp := Block43264.hpExp525157, ht := by decide },
  { original := ⟨43329, by norm_num⟩, p := 525191, hp := Block43264.hp525191, r := 126114, t := 114271, hrt := by decide, hc1 := Block43264.hc1525191, hpExp := Block43264.hpExp525191, ht := by decide },
  { original := ⟨43330, by norm_num⟩, p := 525193, hp := Block43264.hp525193, r := 462038, t := 232312, hrt := by decide, hc1 := Block43264.hc1525193, hpExp := Block43264.hpExp525193, ht := by decide },
  { original := ⟨43331, by norm_num⟩, p := 525199, hp := Block43264.hp525199, r := 37365, t := 126481, hrt := by decide, hc1 := Block43264.hc1525199, hpExp := Block43264.hpExp525199, ht := by decide },
  { original := ⟨43332, by norm_num⟩, p := 525209, hp := Block43264.hp525209, r := 120486, t := 289120, hrt := by decide, hc1 := Block43264.hc1525209, hpExp := Block43264.hpExp525209, ht := by decide },
  { original := ⟨43333, by norm_num⟩, p := 525221, hp := Block43264.hp525221, r := 213461, t := 454107, hrt := by decide, hc1 := Block43264.hc1525221, hpExp := Block43264.hpExp525221, ht := by decide },
  { original := ⟨43334, by norm_num⟩, p := 525247, hp := Block43264.hp525247, r := 36650, t := 167212, hrt := by decide, hc1 := Block43264.hc1525247, hpExp := Block43264.hpExp525247, ht := by decide },
  { original := ⟨43335, by norm_num⟩, p := 525253, hp := Block43264.hp525253, r := 260132, t := 459204, hrt := by decide, hc1 := Block43264.hc1525253, hpExp := Block43264.hpExp525253, ht := by decide },
  { original := ⟨43336, by norm_num⟩, p := 525257, hp := Block43264.hp525257, r := 149807, t := 259462, hrt := by decide, hc1 := Block43264.hc1525257, hpExp := Block43264.hpExp525257, ht := by decide },
  { original := ⟨43337, by norm_num⟩, p := 525257, hp := Block43264.hp525257, r := 317144, t := 75550, hrt := by decide, hc1 := Block43264.hc1525257, hpExp := Block43264.hpExp525257, ht := by decide },
  { original := ⟨43338, by norm_num⟩, p := 525257, hp := Block43264.hp525257, r := 468637, t := 190245, hrt := by decide, hc1 := Block43264.hc1525257, hpExp := Block43264.hpExp525257, ht := by decide },
  { original := ⟨43339, by norm_num⟩, p := 525313, hp := Block43264.hp525313, r := 51409, t := 111956, hrt := by decide, hc1 := Block43264.hc1525313, hpExp := Block43264.hpExp525313, ht := by decide },
  { original := ⟨43340, by norm_num⟩, p := 525313, hp := Block43264.hp525313, r := 60792, t := 468122, hrt := by decide, hc1 := Block43264.hc1525313, hpExp := Block43264.hpExp525313, ht := by decide },
  { original := ⟨43341, by norm_num⟩, p := 525313, hp := Block43264.hp525313, r := 400811, t := 470548, hrt := by decide, hc1 := Block43264.hc1525313, hpExp := Block43264.hpExp525313, ht := by decide },
  { original := ⟨43342, by norm_num⟩, p := 525353, hp := Block43264.hp525353, r := 15254, t := 270890, hrt := by decide, hc1 := Block43264.hc1525353, hpExp := Block43264.hpExp525353, ht := by decide },
  { original := ⟨43343, by norm_num⟩, p := 525353, hp := Block43264.hp525353, r := 16300, t := 205939, hrt := by decide, hc1 := Block43264.hc1525353, hpExp := Block43264.hpExp525353, ht := by decide },
  { original := ⟨43344, by norm_num⟩, p := 525353, hp := Block43264.hp525353, r := 49919, t := 48524, hrt := by decide, hc1 := Block43264.hc1525353, hpExp := Block43264.hpExp525353, ht := by decide },
  { original := ⟨43345, by norm_num⟩, p := 525359, hp := Block43264.hp525359, r := 441755, t := 470829, hrt := by decide, hc1 := Block43264.hc1525359, hpExp := Block43264.hpExp525359, ht := by decide },
  { original := ⟨43346, by norm_num⟩, p := 525361, hp := Block43264.hp525361, r := 108924, t := 239519, hrt := by decide, hc1 := Block43264.hc1525361, hpExp := Block43264.hpExp525361, ht := by decide },
  { original := ⟨43347, by norm_num⟩, p := 525397, hp := Block43264.hp525397, r := 464140, t := 505642, hrt := by decide, hc1 := Block43264.hc1525397, hpExp := Block43264.hpExp525397, ht := by decide },
  { original := ⟨43348, by norm_num⟩, p := 525409, hp := Block43264.hp525409, r := 45207, t := 140275, hrt := by decide, hc1 := Block43264.hc1525409, hpExp := Block43264.hpExp525409, ht := by decide },
  { original := ⟨43349, by norm_num⟩, p := 525433, hp := Block43264.hp525433, r := 326397, t := 303733, hrt := by decide, hc1 := Block43264.hc1525433, hpExp := Block43264.hpExp525433, ht := by decide },
  { original := ⟨43350, by norm_num⟩, p := 525457, hp := Block43264.hp525457, r := 504783, t := 4454, hrt := by decide, hc1 := Block43264.hc1525457, hpExp := Block43264.hpExp525457, ht := by decide },
  { original := ⟨43351, by norm_num⟩, p := 525461, hp := Block43264.hp525461, r := 124720, t := 10767, hrt := by decide, hc1 := Block43264.hc1525461, hpExp := Block43264.hpExp525461, ht := by decide },
  { original := ⟨43352, by norm_num⟩, p := 525461, hp := Block43264.hp525461, r := 299378, t := 456399, hrt := by decide, hc1 := Block43264.hc1525461, hpExp := Block43264.hpExp525461, ht := by decide },
  { original := ⟨43353, by norm_num⟩, p := 525461, hp := Block43264.hp525461, r := 407531, t := 58295, hrt := by decide, hc1 := Block43264.hc1525461, hpExp := Block43264.hpExp525461, ht := by decide },
  { original := ⟨43354, by norm_num⟩, p := 525467, hp := Block43264.hp525467, r := 458090, t := 338527, hrt := by decide, hc1 := Block43264.hc1525467, hpExp := Block43264.hpExp525467, ht := by decide },
  { original := ⟨43355, by norm_num⟩, p := 525493, hp := Block43264.hp525493, r := 1947, t := 370102, hrt := by decide, hc1 := Block43264.hc1525493, hpExp := Block43264.hpExp525493, ht := by decide },
  { original := ⟨43356, by norm_num⟩, p := 525493, hp := Block43264.hp525493, r := 236492, t := 453975, hrt := by decide, hc1 := Block43264.hc1525493, hpExp := Block43264.hpExp525493, ht := by decide },
  { original := ⟨43357, by norm_num⟩, p := 525493, hp := Block43264.hp525493, r := 501603, t := 226909, hrt := by decide, hc1 := Block43264.hc1525493, hpExp := Block43264.hpExp525493, ht := by decide },
  { original := ⟨43358, by norm_num⟩, p := 525529, hp := Block43264.hp525529, r := 502118, t := 50417, hrt := by decide, hc1 := Block43264.hc1525529, hpExp := Block43264.hpExp525529, ht := by decide },
  { original := ⟨43359, by norm_num⟩, p := 525541, hp := Block43264.hp525541, r := 263545, t := 11106, hrt := by decide, hc1 := Block43264.hc1525541, hpExp := Block43264.hpExp525541, ht := by decide },
  { original := ⟨43360, by norm_num⟩, p := 525541, hp := Block43264.hp525541, r := 334513, t := 217785, hrt := by decide, hc1 := Block43264.hc1525541, hpExp := Block43264.hpExp525541, ht := by decide },
  { original := ⟨43361, by norm_num⟩, p := 525541, hp := Block43264.hp525541, r := 484570, t := 296650, hrt := by decide, hc1 := Block43264.hc1525541, hpExp := Block43264.hpExp525541, ht := by decide },
  { original := ⟨43362, by norm_num⟩, p := 525583, hp := Block43264.hp525583, r := 410019, t := 195476, hrt := by decide, hc1 := Block43264.hc1525583, hpExp := Block43264.hpExp525583, ht := by decide },
  { original := ⟨43363, by norm_num⟩, p := 525599, hp := Block43264.hp525599, r := 60898, t := 323850, hrt := by decide, hc1 := Block43264.hc1525599, hpExp := Block43264.hpExp525599, ht := by decide },
  { original := ⟨43364, by norm_num⟩, p := 525599, hp := Block43264.hp525599, r := 165592, t := 34552, hrt := by decide, hc1 := Block43264.hc1525599, hpExp := Block43264.hpExp525599, ht := by decide },
  { original := ⟨43365, by norm_num⟩, p := 525599, hp := Block43264.hp525599, r := 201086, t := 167197, hrt := by decide, hc1 := Block43264.hc1525599, hpExp := Block43264.hpExp525599, ht := by decide },
  { original := ⟨43366, by norm_num⟩, p := 525649, hp := Block43264.hp525649, r := 63453, t := 433196, hrt := by decide, hc1 := Block43264.hc1525649, hpExp := Block43264.hpExp525649, ht := by decide },
  { original := ⟨43367, by norm_num⟩, p := 525649, hp := Block43264.hp525649, r := 299748, t := 314120, hrt := by decide, hc1 := Block43264.hc1525649, hpExp := Block43264.hpExp525649, ht := by decide },
  { original := ⟨43368, by norm_num⟩, p := 525649, hp := Block43264.hp525649, r := 486121, t := 303982, hrt := by decide, hc1 := Block43264.hc1525649, hpExp := Block43264.hpExp525649, ht := by decide },
  { original := ⟨43369, by norm_num⟩, p := 525671, hp := Block43264.hp525671, r := 233984, t := 433084, hrt := by decide, hc1 := Block43264.hc1525671, hpExp := Block43264.hpExp525671, ht := by decide },
  { original := ⟨43370, by norm_num⟩, p := 525709, hp := Block43264.hp525709, r := 138779, t := 370783, hrt := by decide, hc1 := Block43264.hc1525709, hpExp := Block43264.hpExp525709, ht := by decide },
  { original := ⟨43371, by norm_num⟩, p := 525719, hp := Block43264.hp525719, r := 327145, t := 92675, hrt := by decide, hc1 := Block43264.hc1525719, hpExp := Block43264.hpExp525719, ht := by decide },
  { original := ⟨43372, by norm_num⟩, p := 525727, hp := Block43264.hp525727, r := 20883, t := 176073, hrt := by decide, hc1 := Block43264.hc1525727, hpExp := Block43264.hpExp525727, ht := by decide },
  { original := ⟨43373, by norm_num⟩, p := 525731, hp := Block43264.hp525731, r := 169391, t := 66181, hrt := by decide, hc1 := Block43264.hc1525731, hpExp := Block43264.hpExp525731, ht := by decide },
  { original := ⟨43374, by norm_num⟩, p := 525769, hp := Block43264.hp525769, r := 288766, t := 115588, hrt := by decide, hc1 := Block43264.hc1525769, hpExp := Block43264.hpExp525769, ht := by decide },
  { original := ⟨43375, by norm_num⟩, p := 525773, hp := Block43264.hp525773, r := 370308, t := 46957, hrt := by decide, hc1 := Block43264.hc1525773, hpExp := Block43264.hpExp525773, ht := by decide },
  { original := ⟨43376, by norm_num⟩, p := 525809, hp := Block43264.hp525809, r := 362325, t := 199843, hrt := by decide, hc1 := Block43264.hc1525809, hpExp := Block43264.hpExp525809, ht := by decide },
  { original := ⟨43377, by norm_num⟩, p := 525809, hp := Block43264.hp525809, r := 393099, t := 103253, hrt := by decide, hc1 := Block43264.hc1525809, hpExp := Block43264.hpExp525809, ht := by decide },
  { original := ⟨43378, by norm_num⟩, p := 525809, hp := Block43264.hp525809, r := 451719, t := 222713, hrt := by decide, hc1 := Block43264.hc1525809, hpExp := Block43264.hpExp525809, ht := by decide },
  { original := ⟨43379, by norm_num⟩, p := 525817, hp := Block43264.hp525817, r := 154989, t := 182132, hrt := by decide, hc1 := Block43264.hc1525817, hpExp := Block43264.hpExp525817, ht := by decide },
  { original := ⟨43380, by norm_num⟩, p := 525869, hp := Block43264.hp525869, r := 245371, t := 419491, hrt := by decide, hc1 := Block43264.hc1525869, hpExp := Block43264.hpExp525869, ht := by decide },
  { original := ⟨43381, by norm_num⟩, p := 525871, hp := Block43264.hp525871, r := 164063, t := 365246, hrt := by decide, hc1 := Block43264.hc1525871, hpExp := Block43264.hpExp525871, ht := by decide },
  { original := ⟨43382, by norm_num⟩, p := 525871, hp := Block43264.hp525871, r := 498972, t := 289933, hrt := by decide, hc1 := Block43264.hc1525871, hpExp := Block43264.hpExp525871, ht := by decide },
  { original := ⟨43383, by norm_num⟩, p := 525871, hp := Block43264.hp525871, r := 509872, t := 396563, hrt := by decide, hc1 := Block43264.hc1525871, hpExp := Block43264.hpExp525871, ht := by decide },
  { original := ⟨43384, by norm_num⟩, p := 525887, hp := Block43264.hp525887, r := 286464, t := 501024, hrt := by decide, hc1 := Block43264.hc1525887, hpExp := Block43264.hpExp525887, ht := by decide },
  { original := ⟨43385, by norm_num⟩, p := 525893, hp := Block43264.hp525893, r := 278977, t := 22340, hrt := by decide, hc1 := Block43264.hc1525893, hpExp := Block43264.hpExp525893, ht := by decide },
  { original := ⟨43386, by norm_num⟩, p := 525913, hp := Block43264.hp525913, r := 115203, t := 56338, hrt := by decide, hc1 := Block43264.hc1525913, hpExp := Block43264.hpExp525913, ht := by decide },
  { original := ⟨43387, by norm_num⟩, p := 525913, hp := Block43264.hp525913, r := 208950, t := 234578, hrt := by decide, hc1 := Block43264.hc1525913, hpExp := Block43264.hpExp525913, ht := by decide },
  { original := ⟨43388, by norm_num⟩, p := 525913, hp := Block43264.hp525913, r := 482510, t := 234997, hrt := by decide, hc1 := Block43264.hc1525913, hpExp := Block43264.hpExp525913, ht := by decide },
  { original := ⟨43389, by norm_num⟩, p := 525937, hp := Block43264.hp525937, r := 33140, t := 105853, hrt := by decide, hc1 := Block43264.hc1525937, hpExp := Block43264.hpExp525937, ht := by decide },
  { original := ⟨43390, by norm_num⟩, p := 525949, hp := Block43264.hp525949, r := 17175, t := 137213, hrt := by decide, hc1 := Block43264.hc1525949, hpExp := Block43264.hpExp525949, ht := by decide },
  { original := ⟨43391, by norm_num⟩, p := 525961, hp := Block43264.hp525961, r := 235780, t := 10711, hrt := by decide, hc1 := Block43264.hc1525961, hpExp := Block43264.hpExp525961, ht := by decide },
  { original := ⟨43392, by norm_num⟩, p := 525961, hp := Block43264.hp525961, r := 254835, t := 275516, hrt := by decide, hc1 := Block43264.hc1525961, hpExp := Block43264.hpExp525961, ht := by decide },
  { original := ⟨43393, by norm_num⟩, p := 525961, hp := Block43264.hp525961, r := 371344, t := 239734, hrt := by decide, hc1 := Block43264.hc1525961, hpExp := Block43264.hpExp525961, ht := by decide },
  { original := ⟨43394, by norm_num⟩, p := 525983, hp := Block43264.hp525983, r := 39103, t := 167984, hrt := by decide, hc1 := Block43264.hc1525983, hpExp := Block43264.hpExp525983, ht := by decide },
  { original := ⟨43395, by norm_num⟩, p := 526049, hp := Block43264.hp526049, r := 403034, t := 293023, hrt := by decide, hc1 := Block43264.hc1526049, hpExp := Block43264.hpExp526049, ht := by decide },
  { original := ⟨43396, by norm_num⟩, p := 526063, hp := Block43264.hp526063, r := 86939, t := 252297, hrt := by decide, hc1 := Block43264.hc1526063, hpExp := Block43264.hpExp526063, ht := by decide },
  { original := ⟨43397, by norm_num⟩, p := 526073, hp := Block43264.hp526073, r := 446797, t := 242397, hrt := by decide, hc1 := Block43264.hc1526073, hpExp := Block43264.hpExp526073, ht := by decide },
  { original := ⟨43398, by norm_num⟩, p := 526121, hp := Block43264.hp526121, r := 452326, t := 101025, hrt := by decide, hc1 := Block43264.hc1526121, hpExp := Block43264.hpExp526121, ht := by decide },
  { original := ⟨43399, by norm_num⟩, p := 526159, hp := Block43264.hp526159, r := 384059, t := 431374, hrt := by decide, hc1 := Block43264.hc1526159, hpExp := Block43264.hpExp526159, ht := by decide },
  { original := ⟨43400, by norm_num⟩, p := 526189, hp := Block43264.hp526189, r := 66871, t := 126971, hrt := by decide, hc1 := Block43264.hc1526189, hpExp := Block43264.hpExp526189, ht := by decide },
  { original := ⟨43401, by norm_num⟩, p := 526189, hp := Block43264.hp526189, r := 68656, t := 226091, hrt := by decide, hc1 := Block43264.hc1526189, hpExp := Block43264.hpExp526189, ht := by decide },
  { original := ⟨43402, by norm_num⟩, p := 526189, hp := Block43264.hp526189, r := 346404, t := 173127, hrt := by decide, hc1 := Block43264.hc1526189, hpExp := Block43264.hpExp526189, ht := by decide },
  { original := ⟨43403, by norm_num⟩, p := 526193, hp := Block43264.hp526193, r := 227619, t := 58261, hrt := by decide, hc1 := Block43264.hc1526193, hpExp := Block43264.hpExp526193, ht := by decide },
  { original := ⟨43404, by norm_num⟩, p := 526213, hp := Block43264.hp526213, r := 129227, t := 360426, hrt := by decide, hc1 := Block43264.hc1526213, hpExp := Block43264.hpExp526213, ht := by decide },
  { original := ⟨43405, by norm_num⟩, p := 526223, hp := Block43264.hp526223, r := 367767, t := 280647, hrt := by decide, hc1 := Block43264.hc1526223, hpExp := Block43264.hpExp526223, ht := by decide },
  { original := ⟨43406, by norm_num⟩, p := 526223, hp := Block43264.hp526223, r := 424209, t := 99503, hrt := by decide, hc1 := Block43264.hc1526223, hpExp := Block43264.hpExp526223, ht := by decide },
  { original := ⟨43407, by norm_num⟩, p := 526223, hp := Block43264.hp526223, r := 480592, t := 146073, hrt := by decide, hc1 := Block43264.hc1526223, hpExp := Block43264.hpExp526223, ht := by decide },
  { original := ⟨43408, by norm_num⟩, p := 526231, hp := Block43264.hp526231, r := 327434, t := 446847, hrt := by decide, hc1 := Block43264.hc1526231, hpExp := Block43264.hpExp526231, ht := by decide },
  { original := ⟨43409, by norm_num⟩, p := 526271, hp := Block43264.hp526271, r := 139257, t := 502825, hrt := by decide, hc1 := Block43264.hc1526271, hpExp := Block43264.hpExp526271, ht := by decide },
  { original := ⟨43410, by norm_num⟩, p := 526283, hp := Block43264.hp526283, r := 406056, t := 227325, hrt := by decide, hc1 := Block43264.hc1526283, hpExp := Block43264.hpExp526283, ht := by decide },
  { original := ⟨43411, by norm_num⟩, p := 526297, hp := Block43264.hp526297, r := 215983, t := 365596, hrt := by decide, hc1 := Block43264.hc1526297, hpExp := Block43264.hpExp526297, ht := by decide },
  { original := ⟨43412, by norm_num⟩, p := 526307, hp := Block43264.hp526307, r := 308511, t := 154698, hrt := by decide, hc1 := Block43264.hc1526307, hpExp := Block43264.hpExp526307, ht := by decide },
  { original := ⟨43413, by norm_num⟩, p := 526367, hp := Block43264.hp526367, r := 185429, t := 361576, hrt := by decide, hc1 := Block43264.hc1526367, hpExp := Block43264.hpExp526367, ht := by decide },
  { original := ⟨43414, by norm_num⟩, p := 526367, hp := Block43264.hp526367, r := 382000, t := 344900, hrt := by decide, hc1 := Block43264.hc1526367, hpExp := Block43264.hpExp526367, ht := by decide },
  { original := ⟨43415, by norm_num⟩, p := 526367, hp := Block43264.hp526367, r := 473248, t := 346258, hrt := by decide, hc1 := Block43264.hc1526367, hpExp := Block43264.hpExp526367, ht := by decide },
  { original := ⟨43416, by norm_num⟩, p := 526373, hp := Block43264.hp526373, r := 379607, t := 2426, hrt := by decide, hc1 := Block43264.hc1526373, hpExp := Block43264.hpExp526373, ht := by decide },
  { original := ⟨43417, by norm_num⟩, p := 526381, hp := Block43264.hp526381, r := 68086, t := 20283, hrt := by decide, hc1 := Block43264.hc1526381, hpExp := Block43264.hpExp526381, ht := by decide },
  { original := ⟨43418, by norm_num⟩, p := 526387, hp := Block43264.hp526387, r := 27955, t := 454614, hrt := by decide, hc1 := Block43264.hc1526387, hpExp := Block43264.hpExp526387, ht := by decide },
  { original := ⟨43419, by norm_num⟩, p := 526387, hp := Block43264.hp526387, r := 366990, t := 464145, hrt := by decide, hc1 := Block43264.hc1526387, hpExp := Block43264.hpExp526387, ht := by decide },
  { original := ⟨43420, by norm_num⟩, p := 526387, hp := Block43264.hp526387, r := 406428, t := 134015, hrt := by decide, hc1 := Block43264.hc1526387, hpExp := Block43264.hpExp526387, ht := by decide },
  { original := ⟨43421, by norm_num⟩, p := 526391, hp := Block43264.hp526391, r := 77695, t := 505429, hrt := by decide, hc1 := Block43264.hc1526391, hpExp := Block43264.hpExp526391, ht := by decide },
  { original := ⟨43422, by norm_num⟩, p := 526397, hp := Block43264.hp526397, r := 400533, t := 266776, hrt := by decide, hc1 := Block43264.hc1526397, hpExp := Block43264.hpExp526397, ht := by decide },
  { original := ⟨43423, by norm_num⟩, p := 526423, hp := Block43264.hp526423, r := 183294, t := 373908, hrt := by decide, hc1 := Block43264.hc1526423, hpExp := Block43264.hpExp526423, ht := by decide },
  { original := ⟨43424, by norm_num⟩, p := 526441, hp := Block43264.hp526441, r := 257802, t := 387923, hrt := by decide, hc1 := Block43264.hc1526441, hpExp := Block43264.hpExp526441, ht := by decide },
  { original := ⟨43425, by norm_num⟩, p := 526453, hp := Block43264.hp526453, r := 148742, t := 68907, hrt := by decide, hc1 := Block43264.hc1526453, hpExp := Block43264.hpExp526453, ht := by decide },
  { original := ⟨43426, by norm_num⟩, p := 526459, hp := Block43264.hp526459, r := 48490, t := 154693, hrt := by decide, hc1 := Block43264.hc1526459, hpExp := Block43264.hpExp526459, ht := by decide },
  { original := ⟨43427, by norm_num⟩, p := 526483, hp := Block43264.hp526483, r := 284502, t := 95078, hrt := by decide, hc1 := Block43264.hc1526483, hpExp := Block43264.hpExp526483, ht := by decide },
  { original := ⟨43428, by norm_num⟩, p := 526499, hp := Block43264.hp526499, r := 379805, t := 322054, hrt := by decide, hc1 := Block43264.hc1526499, hpExp := Block43264.hpExp526499, ht := by decide },
  { original := ⟨43429, by norm_num⟩, p := 526501, hp := Block43264.hp526501, r := 391113, t := 110726, hrt := by decide, hc1 := Block43264.hc1526501, hpExp := Block43264.hpExp526501, ht := by decide },
  { original := ⟨43430, by norm_num⟩, p := 526511, hp := Block43264.hp526511, r := 113773, t := 205225, hrt := by decide, hc1 := Block43264.hc1526511, hpExp := Block43264.hpExp526511, ht := by decide },
  { original := ⟨43431, by norm_num⟩, p := 526531, hp := Block43264.hp526531, r := 131897, t := 108036, hrt := by decide, hc1 := Block43264.hc1526531, hpExp := Block43264.hpExp526531, ht := by decide },
  { original := ⟨43432, by norm_num⟩, p := 526543, hp := Block43264.hp526543, r := 29512, t := 446936, hrt := by decide, hc1 := Block43264.hc1526543, hpExp := Block43264.hpExp526543, ht := by decide },
  { original := ⟨43433, by norm_num⟩, p := 526571, hp := Block43264.hp526571, r := 17921, t := 261130, hrt := by decide, hc1 := Block43264.hc1526571, hpExp := Block43264.hpExp526571, ht := by decide },
  { original := ⟨43434, by norm_num⟩, p := 526573, hp := Block43264.hp526573, r := 428545, t := 497635, hrt := by decide, hc1 := Block43264.hc1526573, hpExp := Block43264.hpExp526573, ht := by decide },
  { original := ⟨43435, by norm_num⟩, p := 526583, hp := Block43264.hp526583, r := 76947, t := 437686, hrt := by decide, hc1 := Block43264.hc1526583, hpExp := Block43264.hpExp526583, ht := by decide },
  { original := ⟨43436, by norm_num⟩, p := 526583, hp := Block43264.hp526583, r := 149691, t := 70387, hrt := by decide, hc1 := Block43264.hc1526583, hpExp := Block43264.hpExp526583, ht := by decide },
  { original := ⟨43437, by norm_num⟩, p := 526583, hp := Block43264.hp526583, r := 349983, t := 18510, hrt := by decide, hc1 := Block43264.hc1526583, hpExp := Block43264.hpExp526583, ht := by decide },
  { original := ⟨43438, by norm_num⟩, p := 526601, hp := Block43264.hp526601, r := 146315, t := 403144, hrt := by decide, hc1 := Block43264.hc1526601, hpExp := Block43264.hpExp526601, ht := by decide },
  { original := ⟨43439, by norm_num⟩, p := 526637, hp := Block43264.hp526637, r := 31842, t := 471462, hrt := by decide, hc1 := Block43264.hc1526637, hpExp := Block43264.hpExp526637, ht := by decide },
  { original := ⟨43440, by norm_num⟩, p := 526637, hp := Block43264.hp526637, r := 264781, t := 50191, hrt := by decide, hc1 := Block43264.hc1526637, hpExp := Block43264.hpExp526637, ht := by decide },
  { original := ⟨43441, by norm_num⟩, p := 526637, hp := Block43264.hp526637, r := 375347, t := 4984, hrt := by decide, hc1 := Block43264.hc1526637, hpExp := Block43264.hpExp526637, ht := by decide },
  { original := ⟨43442, by norm_num⟩, p := 526651, hp := Block43264.hp526651, r := 315668, t := 287281, hrt := by decide, hc1 := Block43264.hc1526651, hpExp := Block43264.hpExp526651, ht := by decide },
  { original := ⟨43443, by norm_num⟩, p := 526657, hp := Block43264.hp526657, r := 261980, t := 241644, hrt := by decide, hc1 := Block43264.hc1526657, hpExp := Block43264.hpExp526657, ht := by decide },
  { original := ⟨43444, by norm_num⟩, p := 526679, hp := Block43264.hp526679, r := 7916, t := 319933, hrt := by decide, hc1 := Block43264.hc1526679, hpExp := Block43264.hpExp526679, ht := by decide },
  { original := ⟨43445, by norm_num⟩, p := 526681, hp := Block43264.hp526681, r := 125827, t := 10814, hrt := by decide, hc1 := Block43264.hc1526681, hpExp := Block43264.hpExp526681, ht := by decide },
  { original := ⟨43446, by norm_num⟩, p := 526681, hp := Block43264.hp526681, r := 192777, t := 42737, hrt := by decide, hc1 := Block43264.hc1526681, hpExp := Block43264.hpExp526681, ht := by decide },
  { original := ⟨43447, by norm_num⟩, p := 526681, hp := Block43264.hp526681, r := 496187, t := 473130, hrt := by decide, hc1 := Block43264.hc1526681, hpExp := Block43264.hpExp526681, ht := by decide },
  { original := ⟨43448, by norm_num⟩, p := 526703, hp := Block43264.hp526703, r := 374372, t := 460264, hrt := by decide, hc1 := Block43264.hc1526703, hpExp := Block43264.hpExp526703, ht := by decide },
  { original := ⟨43449, by norm_num⟩, p := 526709, hp := Block43264.hp526709, r := 433703, t := 393484, hrt := by decide, hc1 := Block43264.hc1526709, hpExp := Block43264.hpExp526709, ht := by decide },
  { original := ⟨43450, by norm_num⟩, p := 526709, hp := Block43264.hp526709, r := 464634, t := 508498, hrt := by decide, hc1 := Block43264.hc1526709, hpExp := Block43264.hpExp526709, ht := by decide },
  { original := ⟨43451, by norm_num⟩, p := 526709, hp := Block43264.hp526709, r := 524477, t := 151436, hrt := by decide, hc1 := Block43264.hc1526709, hpExp := Block43264.hpExp526709, ht := by decide },
  { original := ⟨43452, by norm_num⟩, p := 526733, hp := Block43264.hp526733, r := 308528, t := 356237, hrt := by decide, hc1 := Block43264.hc1526733, hpExp := Block43264.hpExp526733, ht := by decide },
  { original := ⟨43453, by norm_num⟩, p := 526733, hp := Block43264.hp526733, r := 316161, t := 472733, hrt := by decide, hc1 := Block43264.hc1526733, hpExp := Block43264.hpExp526733, ht := by decide },
  { original := ⟨43454, by norm_num⟩, p := 526733, hp := Block43264.hp526733, r := 394960, t := 224496, hrt := by decide, hc1 := Block43264.hc1526733, hpExp := Block43264.hpExp526733, ht := by decide },
  { original := ⟨43455, by norm_num⟩, p := 526739, hp := Block43264.hp526739, r := 255554, t := 477665, hrt := by decide, hc1 := Block43264.hc1526739, hpExp := Block43264.hpExp526739, ht := by decide },
  { original := ⟨43456, by norm_num⟩, p := 526741, hp := Block43264.hp526741, r := 80892, t := 343872, hrt := by decide, hc1 := Block43264.hc1526741, hpExp := Block43264.hpExp526741, ht := by decide },
  { original := ⟨43457, by norm_num⟩, p := 526759, hp := Block43264.hp526759, r := 5612, t := 176730, hrt := by decide, hc1 := Block43264.hc1526759, hpExp := Block43264.hpExp526759, ht := by decide },
  { original := ⟨43458, by norm_num⟩, p := 526763, hp := Block43264.hp526763, r := 341447, t := 72909, hrt := by decide, hc1 := Block43264.hc1526763, hpExp := Block43264.hpExp526763, ht := by decide },
  { original := ⟨43459, by norm_num⟩, p := 526829, hp := Block43264.hp526829, r := 341851, t := 296534, hrt := by decide, hc1 := Block43264.hc1526829, hpExp := Block43264.hpExp526829, ht := by decide },
  { original := ⟨43460, by norm_num⟩, p := 526831, hp := Block43264.hp526831, r := 520177, t := 55137, hrt := by decide, hc1 := Block43264.hc1526831, hpExp := Block43264.hpExp526831, ht := by decide },
  { original := ⟨43461, by norm_num⟩, p := 526853, hp := Block43264.hp526853, r := 264891, t := 168179, hrt := by decide, hc1 := Block43264.hc1526853, hpExp := Block43264.hpExp526853, ht := by decide },
  { original := ⟨43462, by norm_num⟩, p := 526859, hp := Block43264.hp526859, r := 358887, t := 250563, hrt := by decide, hc1 := Block43264.hc1526859, hpExp := Block43264.hpExp526859, ht := by decide },
  { original := ⟨43463, by norm_num⟩, p := 526871, hp := Block43264.hp526871, r := 43835, t := 185117, hrt := by decide, hc1 := Block43264.hc1526871, hpExp := Block43264.hpExp526871, ht := by decide },
  { original := ⟨43464, by norm_num⟩, p := 526871, hp := Block43264.hp526871, r := 100103, t := 277492, hrt := by decide, hc1 := Block43264.hc1526871, hpExp := Block43264.hpExp526871, ht := by decide },
  { original := ⟨43465, by norm_num⟩, p := 526871, hp := Block43264.hp526871, r := 430586, t := 64262, hrt := by decide, hc1 := Block43264.hc1526871, hpExp := Block43264.hpExp526871, ht := by decide },
  { original := ⟨43466, by norm_num⟩, p := 526909, hp := Block43264.hp526909, r := 432334, t := 54416, hrt := by decide, hc1 := Block43264.hc1526909, hpExp := Block43264.hpExp526909, ht := by decide },
  { original := ⟨43467, by norm_num⟩, p := 526913, hp := Block43264.hp526913, r := 294734, t := 104404, hrt := by decide, hc1 := Block43264.hc1526913, hpExp := Block43264.hpExp526913, ht := by decide },
  { original := ⟨43468, by norm_num⟩, p := 526931, hp := Block43264.hp526931, r := 150440, t := 514579, hrt := by decide, hc1 := Block43264.hc1526931, hpExp := Block43264.hpExp526931, ht := by decide },
  { original := ⟨43469, by norm_num⟩, p := 526951, hp := Block43264.hp526951, r := 416879, t := 453527, hrt := by decide, hc1 := Block43264.hc1526951, hpExp := Block43264.hpExp526951, ht := by decide },
  { original := ⟨43470, by norm_num⟩, p := 526957, hp := Block43264.hp526957, r := 41394, t := 16433, hrt := by decide, hc1 := Block43264.hc1526957, hpExp := Block43264.hpExp526957, ht := by decide },
  { original := ⟨43471, by norm_num⟩, p := 526997, hp := Block43264.hp526997, r := 171758, t := 523714, hrt := by decide, hc1 := Block43264.hc1526997, hpExp := Block43264.hpExp526997, ht := by decide },
  { original := ⟨43472, by norm_num⟩, p := 527063, hp := Block43264.hp527063, r := 316790, t := 282078, hrt := by decide, hc1 := Block43264.hc1527063, hpExp := Block43264.hpExp527063, ht := by decide },
  { original := ⟨43473, by norm_num⟩, p := 527069, hp := Block43264.hp527069, r := 459592, t := 2450, hrt := by decide, hc1 := Block43264.hc1527069, hpExp := Block43264.hpExp527069, ht := by decide },
  { original := ⟨43474, by norm_num⟩, p := 527081, hp := Block43264.hp527081, r := 265894, t := 40019, hrt := by decide, hc1 := Block43264.hc1527081, hpExp := Block43264.hpExp527081, ht := by decide },
  { original := ⟨43475, by norm_num⟩, p := 527123, hp := Block43264.hp527123, r := 205789, t := 325746, hrt := by decide, hc1 := Block43264.hc1527123, hpExp := Block43264.hpExp527123, ht := by decide },
  { original := ⟨43476, by norm_num⟩, p := 527123, hp := Block43264.hp527123, r := 330577, t := 526313, hrt := by decide, hc1 := Block43264.hc1527123, hpExp := Block43264.hpExp527123, ht := by decide },
  { original := ⟨43477, by norm_num⟩, p := 527123, hp := Block43264.hp527123, r := 469429, t := 202187, hrt := by decide, hc1 := Block43264.hc1527123, hpExp := Block43264.hpExp527123, ht := by decide },
  { original := ⟨43478, by norm_num⟩, p := 527129, hp := Block43264.hp527129, r := 131785, t := 330959, hrt := by decide, hc1 := Block43264.hc1527129, hpExp := Block43264.hpExp527129, ht := by decide },
  { original := ⟨43479, by norm_num⟩, p := 527129, hp := Block43264.hp527129, r := 487912, t := 133371, hrt := by decide, hc1 := Block43264.hc1527129, hpExp := Block43264.hpExp527129, ht := by decide },
  { original := ⟨43480, by norm_num⟩, p := 527129, hp := Block43264.hp527129, r := 520252, t := 62799, hrt := by decide, hc1 := Block43264.hc1527129, hpExp := Block43264.hpExp527129, ht := by decide },
  { original := ⟨43481, by norm_num⟩, p := 527143, hp := Block43264.hp527143, r := 125221, t := 512002, hrt := by decide, hc1 := Block43264.hc1527143, hpExp := Block43264.hpExp527143, ht := by decide },
  { original := ⟨43482, by norm_num⟩, p := 527161, hp := Block43264.hp527161, r := 329761, t := 264964, hrt := by decide, hc1 := Block43264.hc1527161, hpExp := Block43264.hpExp527161, ht := by decide },
  { original := ⟨43483, by norm_num⟩, p := 527179, hp := Block43264.hp527179, r := 453205, t := 297239, hrt := by decide, hc1 := Block43264.hc1527179, hpExp := Block43264.hpExp527179, ht := by decide },
  { original := ⟨43484, by norm_num⟩, p := 527237, hp := Block43264.hp527237, r := 168221, t := 51353, hrt := by decide, hc1 := Block43264.hc1527237, hpExp := Block43264.hpExp527237, ht := by decide },
  { original := ⟨43485, by norm_num⟩, p := 527237, hp := Block43264.hp527237, r := 480104, t := 240514, hrt := by decide, hc1 := Block43264.hc1527237, hpExp := Block43264.hpExp527237, ht := by decide },
  { original := ⟨43486, by norm_num⟩, p := 527237, hp := Block43264.hp527237, r := 513894, t := 235370, hrt := by decide, hc1 := Block43264.hc1527237, hpExp := Block43264.hpExp527237, ht := by decide },
  { original := ⟨43487, by norm_num⟩, p := 527251, hp := Block43264.hp527251, r := 459771, t := 171546, hrt := by decide, hc1 := Block43264.hc1527251, hpExp := Block43264.hpExp527251, ht := by decide },
  { original := ⟨43488, by norm_num⟩, p := 527273, hp := Block43264.hp527273, r := 304916, t := 150692, hrt := by decide, hc1 := Block43264.hc1527273, hpExp := Block43264.hpExp527273, ht := by decide },
  { original := ⟨43489, by norm_num⟩, p := 527281, hp := Block43264.hp527281, r := 6664, t := 144233, hrt := by decide, hc1 := Block43264.hc1527281, hpExp := Block43264.hpExp527281, ht := by decide },
  { original := ⟨43490, by norm_num⟩, p := 527291, hp := Block43264.hp527291, r := 96644, t := 350614, hrt := by decide, hc1 := Block43264.hc1527291, hpExp := Block43264.hpExp527291, ht := by decide },
  { original := ⟨43491, by norm_num⟩, p := 527327, hp := Block43264.hp527327, r := 469917, t := 217965, hrt := by decide, hc1 := Block43264.hc1527327, hpExp := Block43264.hpExp527327, ht := by decide },
  { original := ⟨43492, by norm_num⟩, p := 527333, hp := Block43264.hp527333, r := 175764, t := 32296, hrt := by decide, hc1 := Block43264.hc1527333, hpExp := Block43264.hpExp527333, ht := by decide },
  { original := ⟨43493, by norm_num⟩, p := 527333, hp := Block43264.hp527333, r := 236200, t := 146714, hrt := by decide, hc1 := Block43264.hc1527333, hpExp := Block43264.hpExp527333, ht := by decide },
  { original := ⟨43494, by norm_num⟩, p := 527333, hp := Block43264.hp527333, r := 455653, t := 348323, hrt := by decide, hc1 := Block43264.hc1527333, hpExp := Block43264.hpExp527333, ht := by decide },
  { original := ⟨43495, by norm_num⟩, p := 527347, hp := Block43264.hp527347, r := 484217, t := 262693, hrt := by decide, hc1 := Block43264.hc1527347, hpExp := Block43264.hpExp527347, ht := by decide },
  { original := ⟨43496, by norm_num⟩, p := 527353, hp := Block43264.hp527353, r := 363805, t := 141547, hrt := by decide, hc1 := Block43264.hc1527353, hpExp := Block43264.hpExp527353, ht := by decide },
  { original := ⟨43497, by norm_num⟩, p := 527393, hp := Block43264.hp527393, r := 233930, t := 204507, hrt := by decide, hc1 := Block43264.hc1527393, hpExp := Block43264.hpExp527393, ht := by decide },
  { original := ⟨43498, by norm_num⟩, p := 527399, hp := Block43264.hp527399, r := 176457, t := 346670, hrt := by decide, hc1 := Block43264.hc1527399, hpExp := Block43264.hpExp527399, ht := by decide },
  { original := ⟨43499, by norm_num⟩, p := 527407, hp := Block43264.hp527407, r := 366277, t := 96366, hrt := by decide, hc1 := Block43264.hc1527407, hpExp := Block43264.hpExp527407, ht := by decide },
  { original := ⟨43500, by norm_num⟩, p := 527419, hp := Block43264.hp527419, r := 188156, t := 217167, hrt := by decide, hc1 := Block43264.hc1527419, hpExp := Block43264.hpExp527419, ht := by decide },
  { original := ⟨43501, by norm_num⟩, p := 527419, hp := Block43264.hp527419, r := 267633, t := 267740, hrt := by decide, hc1 := Block43264.hc1527419, hpExp := Block43264.hpExp527419, ht := by decide },
  { original := ⟨43502, by norm_num⟩, p := 527419, hp := Block43264.hp527419, r := 280474, t := 42512, hrt := by decide, hc1 := Block43264.hc1527419, hpExp := Block43264.hpExp527419, ht := by decide },
  { original := ⟨43503, by norm_num⟩, p := 527441, hp := Block43264.hp527441, r := 350278, t := 68889, hrt := by decide, hc1 := Block43264.hc1527441, hpExp := Block43264.hpExp527441, ht := by decide },
  { original := ⟨43504, by norm_num⟩, p := 527453, hp := Block43264.hp527453, r := 69214, t := 40073, hrt := by decide, hc1 := Block43264.hc1527453, hpExp := Block43264.hpExp527453, ht := by decide },
  { original := ⟨43505, by norm_num⟩, p := 527489, hp := Block43264.hp527489, r := 128317, t := 121793, hrt := by decide, hc1 := Block43264.hc1527489, hpExp := Block43264.hpExp527489, ht := by decide },
  { original := ⟨43506, by norm_num⟩, p := 527489, hp := Block43264.hp527489, r := 207070, t := 495602, hrt := by decide, hc1 := Block43264.hc1527489, hpExp := Block43264.hpExp527489, ht := by decide },
  { original := ⟨43507, by norm_num⟩, p := 527489, hp := Block43264.hp527489, r := 279353, t := 437583, hrt := by decide, hc1 := Block43264.hc1527489, hpExp := Block43264.hpExp527489, ht := by decide },
  { original := ⟨43508, by norm_num⟩, p := 527563, hp := Block43264.hp527563, r := 359814, t := 24389, hrt := by decide, hc1 := Block43264.hc1527563, hpExp := Block43264.hpExp527563, ht := by decide },
  { original := ⟨43509, by norm_num⟩, p := 527563, hp := Block43264.hp527563, r := 378691, t := 313950, hrt := by decide, hc1 := Block43264.hc1527563, hpExp := Block43264.hpExp527563, ht := by decide },
  { original := ⟨43510, by norm_num⟩, p := 527563, hp := Block43264.hp527563, r := 408684, t := 189224, hrt := by decide, hc1 := Block43264.hc1527563, hpExp := Block43264.hpExp527563, ht := by decide },
  { original := ⟨43511, by norm_num⟩, p := 527581, hp := Block43264.hp527581, r := 62486, t := 6700, hrt := by decide, hc1 := Block43264.hc1527581, hpExp := Block43264.hpExp527581, ht := by decide },
  { original := ⟨43512, by norm_num⟩, p := 527581, hp := Block43264.hp527581, r := 358210, t := 222200, hrt := by decide, hc1 := Block43264.hc1527581, hpExp := Block43264.hpExp527581, ht := by decide },
  { original := ⟨43513, by norm_num⟩, p := 527581, hp := Block43264.hp527581, r := 515005, t := 298681, hrt := by decide, hc1 := Block43264.hc1527581, hpExp := Block43264.hpExp527581, ht := by decide },
  { original := ⟨43514, by norm_num⟩, p := 527591, hp := Block43264.hp527591, r := 10527, t := 314573, hrt := by decide, hc1 := Block43264.hc1527591, hpExp := Block43264.hpExp527591, ht := by decide },
  { original := ⟨43515, by norm_num⟩, p := 527591, hp := Block43264.hp527591, r := 273896, t := 326790, hrt := by decide, hc1 := Block43264.hc1527591, hpExp := Block43264.hpExp527591, ht := by decide },
  { original := ⟨43516, by norm_num⟩, p := 527591, hp := Block43264.hp527591, r := 426734, t := 413819, hrt := by decide, hc1 := Block43264.hc1527591, hpExp := Block43264.hpExp527591, ht := by decide },
  { original := ⟨43517, by norm_num⟩, p := 527599, hp := Block43264.hp527599, r := 109864, t := 148209, hrt := by decide, hc1 := Block43264.hc1527599, hpExp := Block43264.hpExp527599, ht := by decide },
  { original := ⟨43518, by norm_num⟩, p := 527603, hp := Block43264.hp527603, r := 327477, t := 189176, hrt := by decide, hc1 := Block43264.hc1527603, hpExp := Block43264.hpExp527603, ht := by decide },
  { original := ⟨43519, by norm_num⟩, p := 527623, hp := Block43264.hp527623, r := 159098, t := 123721, hrt := by decide, hc1 := Block43264.hc1527623, hpExp := Block43264.hpExp527623, ht := by decide },
  { original := ⟨43520, by norm_num⟩, p := 527671, hp := Block43264.hp527671, r := 215621, t := 189124, hrt := by decide, hc1 := Block43264.hc1527671, hpExp := Block43264.hpExp527671, ht := by decide },
  { original := ⟨43521, by norm_num⟩, p := 527699, hp := Block43264.hp527699, r := 485086, t := 182556, hrt := by decide, hc1 := Block43264.hc1527699, hpExp := Block43264.hpExp527699, ht := by decide },
  { original := ⟨43522, by norm_num⟩, p := 527701, hp := Block43264.hp527701, r := 195924, t := 142407, hrt := by decide, hc1 := Block43264.hc1527701, hpExp := Block43264.hpExp527701, ht := by decide },
  { original := ⟨43523, by norm_num⟩, p := 527701, hp := Block43264.hp527701, r := 233447, t := 522106, hrt := by decide, hc1 := Block43264.hc1527701, hpExp := Block43264.hpExp527701, ht := by decide },
  { original := ⟨43524, by norm_num⟩, p := 527701, hp := Block43264.hp527701, r := 248370, t := 390889, hrt := by decide, hc1 := Block43264.hc1527701, hpExp := Block43264.hpExp527701, ht := by decide },
  { original := ⟨43525, by norm_num⟩, p := 527729, hp := Block43264.hp527729, r := 378007, t := 412294, hrt := by decide, hc1 := Block43264.hc1527729, hpExp := Block43264.hpExp527729, ht := by decide },
  { original := ⟨43526, by norm_num⟩, p := 527741, hp := Block43264.hp527741, r := 209295, t := 333102, hrt := by decide, hc1 := Block43264.hc1527741, hpExp := Block43264.hpExp527741, ht := by decide },
  { original := ⟨43527, by norm_num⟩, p := 527749, hp := Block43264.hp527749, r := 304993, t := 197637, hrt := by decide, hc1 := Block43264.hc1527749, hpExp := Block43264.hpExp527749, ht := by decide },
  { original := ⟨43528, by norm_num⟩, p := 527753, hp := Block43264.hp527753, r := 299514, t := 239857, hrt := by decide, hc1 := Block43264.hc1527753, hpExp := Block43264.hpExp527753, ht := by decide },
  { original := ⟨43529, by norm_num⟩, p := 527789, hp := Block43264.hp527789, r := 111987, t := 288488, hrt := by decide, hc1 := Block43264.hc1527789, hpExp := Block43264.hpExp527789, ht := by decide },
  { original := ⟨43530, by norm_num⟩, p := 527789, hp := Block43264.hp527789, r := 208888, t := 470817, hrt := by decide, hc1 := Block43264.hc1527789, hpExp := Block43264.hpExp527789, ht := by decide },
  { original := ⟨43531, by norm_num⟩, p := 527789, hp := Block43264.hp527789, r := 300112, t := 296273, hrt := by decide, hc1 := Block43264.hc1527789, hpExp := Block43264.hpExp527789, ht := by decide },
  { original := ⟨43532, by norm_num⟩, p := 527819, hp := Block43264.hp527819, r := 296110, t := 512284, hrt := by decide, hc1 := Block43264.hc1527819, hpExp := Block43264.hpExp527819, ht := by decide },
  { original := ⟨43533, by norm_num⟩, p := 527843, hp := Block43264.hp527843, r := 114668, t := 108528, hrt := by decide, hc1 := Block43264.hc1527843, hpExp := Block43264.hpExp527843, ht := by decide },
  { original := ⟨43534, by norm_num⟩, p := 527909, hp := Block43264.hp527909, r := 202546, t := 32683, hrt := by decide, hc1 := Block43264.hc1527909, hpExp := Block43264.hpExp527909, ht := by decide },
  { original := ⟨43535, by norm_num⟩, p := 527909, hp := Block43264.hp527909, r := 449489, t := 486476, hrt := by decide, hc1 := Block43264.hc1527909, hpExp := Block43264.hpExp527909, ht := by decide },
  { original := ⟨43536, by norm_num⟩, p := 527909, hp := Block43264.hp527909, r := 456146, t := 8750, hrt := by decide, hc1 := Block43264.hc1527909, hpExp := Block43264.hpExp527909, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime43264 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert43264 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert43264_original : CertSeq 43264 cert43264 := by intro i; fin_cases i <;> rfl

theorem cert43264_rawRoot (i : Fin 256) : rawEval (cert43264 i).p (cert43264 i).r = 0 := by
  exact cert_rawRoot (cert43264 i)

@[simp] theorem prime43264_absNorm (i : Fin 256) :
    (prime43264 i).asIdeal.absNorm = (cert43264 i).p := by
  simp [prime43264]

@[simp] theorem prime43264_inertiaDeg (i : Fin 256) :
    (prime43264 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime43264]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert43264_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert43264_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime43264_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime43264_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
