import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block56576
theorem hp703127 : Nat.Prime 703127 := by norm_num
theorem hc1703127 : (K28Cubic.c1 : ZMod 703127) ≠ 0 := by decide
theorem hpExp703127 : ¬ 703127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 703127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp703193 : Nat.Prime 703193 := by norm_num
theorem hc1703193 : (K28Cubic.c1 : ZMod 703193) ≠ 0 := by decide
theorem hpExp703193 : ¬ 703193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 703193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp703211 : Nat.Prime 703211 := by norm_num
theorem hc1703211 : (K28Cubic.c1 : ZMod 703211) ≠ 0 := by decide
theorem hpExp703211 : ¬ 703211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 703211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp703217 : Nat.Prime 703217 := by norm_num
theorem hc1703217 : (K28Cubic.c1 : ZMod 703217) ≠ 0 := by decide
theorem hpExp703217 : ¬ 703217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 703217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp703231 : Nat.Prime 703231 := by norm_num
theorem hc1703231 : (K28Cubic.c1 : ZMod 703231) ≠ 0 := by decide
theorem hpExp703231 : ¬ 703231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 703231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp703267 : Nat.Prime 703267 := by norm_num
theorem hc1703267 : (K28Cubic.c1 : ZMod 703267) ≠ 0 := by decide
theorem hpExp703267 : ¬ 703267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 703267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp703277 : Nat.Prime 703277 := by norm_num
theorem hc1703277 : (K28Cubic.c1 : ZMod 703277) ≠ 0 := by decide
theorem hpExp703277 : ¬ 703277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 703277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp703301 : Nat.Prime 703301 := by norm_num
theorem hc1703301 : (K28Cubic.c1 : ZMod 703301) ≠ 0 := by decide
theorem hpExp703301 : ¬ 703301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 703301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp703321 : Nat.Prime 703321 := by norm_num
theorem hc1703321 : (K28Cubic.c1 : ZMod 703321) ≠ 0 := by decide
theorem hpExp703321 : ¬ 703321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 703321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp703331 : Nat.Prime 703331 := by norm_num
theorem hc1703331 : (K28Cubic.c1 : ZMod 703331) ≠ 0 := by decide
theorem hpExp703331 : ¬ 703331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 703331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp703357 : Nat.Prime 703357 := by norm_num
theorem hc1703357 : (K28Cubic.c1 : ZMod 703357) ≠ 0 := by decide
theorem hpExp703357 : ¬ 703357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 703357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp703379 : Nat.Prime 703379 := by norm_num
theorem hc1703379 : (K28Cubic.c1 : ZMod 703379) ≠ 0 := by decide
theorem hpExp703379 : ¬ 703379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 703379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp703411 : Nat.Prime 703411 := by norm_num
theorem hc1703411 : (K28Cubic.c1 : ZMod 703411) ≠ 0 := by decide
theorem hpExp703411 : ¬ 703411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 703411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp703441 : Nat.Prime 703441 := by norm_num
theorem hc1703441 : (K28Cubic.c1 : ZMod 703441) ≠ 0 := by decide
theorem hpExp703441 : ¬ 703441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 703441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp703447 : Nat.Prime 703447 := by norm_num
theorem hc1703447 : (K28Cubic.c1 : ZMod 703447) ≠ 0 := by decide
theorem hpExp703447 : ¬ 703447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 703447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp703459 : Nat.Prime 703459 := by norm_num
theorem hc1703459 : (K28Cubic.c1 : ZMod 703459) ≠ 0 := by decide
theorem hpExp703459 : ¬ 703459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 703459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp703463 : Nat.Prime 703463 := by norm_num
theorem hc1703463 : (K28Cubic.c1 : ZMod 703463) ≠ 0 := by decide
theorem hpExp703463 : ¬ 703463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 703463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp703471 : Nat.Prime 703471 := by norm_num
theorem hc1703471 : (K28Cubic.c1 : ZMod 703471) ≠ 0 := by decide
theorem hpExp703471 : ¬ 703471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 703471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp703489 : Nat.Prime 703489 := by norm_num
theorem hc1703489 : (K28Cubic.c1 : ZMod 703489) ≠ 0 := by decide
theorem hpExp703489 : ¬ 703489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 703489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp703531 : Nat.Prime 703531 := by norm_num
theorem hc1703531 : (K28Cubic.c1 : ZMod 703531) ≠ 0 := by decide
theorem hpExp703531 : ¬ 703531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 703531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp703537 : Nat.Prime 703537 := by norm_num
theorem hc1703537 : (K28Cubic.c1 : ZMod 703537) ≠ 0 := by decide
theorem hpExp703537 : ¬ 703537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 703537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp703559 : Nat.Prime 703559 := by norm_num
theorem hc1703559 : (K28Cubic.c1 : ZMod 703559) ≠ 0 := by decide
theorem hpExp703559 : ¬ 703559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 703559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp703631 : Nat.Prime 703631 := by norm_num
theorem hc1703631 : (K28Cubic.c1 : ZMod 703631) ≠ 0 := by decide
theorem hpExp703631 : ¬ 703631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 703631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp703663 : Nat.Prime 703663 := by norm_num
theorem hc1703663 : (K28Cubic.c1 : ZMod 703663) ≠ 0 := by decide
theorem hpExp703663 : ¬ 703663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 703663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp703673 : Nat.Prime 703673 := by norm_num
theorem hc1703673 : (K28Cubic.c1 : ZMod 703673) ≠ 0 := by decide
theorem hpExp703673 : ¬ 703673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 703673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp703691 : Nat.Prime 703691 := by norm_num
theorem hc1703691 : (K28Cubic.c1 : ZMod 703691) ≠ 0 := by decide
theorem hpExp703691 : ¬ 703691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 703691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp703709 : Nat.Prime 703709 := by norm_num
theorem hc1703709 : (K28Cubic.c1 : ZMod 703709) ≠ 0 := by decide
theorem hpExp703709 : ¬ 703709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 703709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp703711 : Nat.Prime 703711 := by norm_num
theorem hc1703711 : (K28Cubic.c1 : ZMod 703711) ≠ 0 := by decide
theorem hpExp703711 : ¬ 703711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 703711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp703721 : Nat.Prime 703721 := by norm_num
theorem hc1703721 : (K28Cubic.c1 : ZMod 703721) ≠ 0 := by decide
theorem hpExp703721 : ¬ 703721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 703721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp703753 : Nat.Prime 703753 := by norm_num
theorem hc1703753 : (K28Cubic.c1 : ZMod 703753) ≠ 0 := by decide
theorem hpExp703753 : ¬ 703753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 703753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp703763 : Nat.Prime 703763 := by norm_num
theorem hc1703763 : (K28Cubic.c1 : ZMod 703763) ≠ 0 := by decide
theorem hpExp703763 : ¬ 703763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 703763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp703789 : Nat.Prime 703789 := by norm_num
theorem hc1703789 : (K28Cubic.c1 : ZMod 703789) ≠ 0 := by decide
theorem hpExp703789 : ¬ 703789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 703789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp703819 : Nat.Prime 703819 := by norm_num
theorem hc1703819 : (K28Cubic.c1 : ZMod 703819) ≠ 0 := by decide
theorem hpExp703819 : ¬ 703819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 703819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp703837 : Nat.Prime 703837 := by norm_num
theorem hc1703837 : (K28Cubic.c1 : ZMod 703837) ≠ 0 := by decide
theorem hpExp703837 : ¬ 703837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 703837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp703861 : Nat.Prime 703861 := by norm_num
theorem hc1703861 : (K28Cubic.c1 : ZMod 703861) ≠ 0 := by decide
theorem hpExp703861 : ¬ 703861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 703861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp703873 : Nat.Prime 703873 := by norm_num
theorem hc1703873 : (K28Cubic.c1 : ZMod 703873) ≠ 0 := by decide
theorem hpExp703873 : ¬ 703873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 703873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp703897 : Nat.Prime 703897 := by norm_num
theorem hc1703897 : (K28Cubic.c1 : ZMod 703897) ≠ 0 := by decide
theorem hpExp703897 : ¬ 703897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 703897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp703903 : Nat.Prime 703903 := by norm_num
theorem hc1703903 : (K28Cubic.c1 : ZMod 703903) ≠ 0 := by decide
theorem hpExp703903 : ¬ 703903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 703903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp703943 : Nat.Prime 703943 := by norm_num
theorem hc1703943 : (K28Cubic.c1 : ZMod 703943) ≠ 0 := by decide
theorem hpExp703943 : ¬ 703943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 703943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp703949 : Nat.Prime 703949 := by norm_num
theorem hc1703949 : (K28Cubic.c1 : ZMod 703949) ≠ 0 := by decide
theorem hpExp703949 : ¬ 703949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 703949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp703957 : Nat.Prime 703957 := by norm_num
theorem hc1703957 : (K28Cubic.c1 : ZMod 703957) ≠ 0 := by decide
theorem hpExp703957 : ¬ 703957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 703957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp704003 : Nat.Prime 704003 := by norm_num
theorem hc1704003 : (K28Cubic.c1 : ZMod 704003) ≠ 0 := by decide
theorem hpExp704003 : ¬ 704003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 704003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp704009 : Nat.Prime 704009 := by norm_num
theorem hc1704009 : (K28Cubic.c1 : ZMod 704009) ≠ 0 := by decide
theorem hpExp704009 : ¬ 704009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 704009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp704017 : Nat.Prime 704017 := by norm_num
theorem hc1704017 : (K28Cubic.c1 : ZMod 704017) ≠ 0 := by decide
theorem hpExp704017 : ¬ 704017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 704017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp704023 : Nat.Prime 704023 := by norm_num
theorem hc1704023 : (K28Cubic.c1 : ZMod 704023) ≠ 0 := by decide
theorem hpExp704023 : ¬ 704023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 704023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp704027 : Nat.Prime 704027 := by norm_num
theorem hc1704027 : (K28Cubic.c1 : ZMod 704027) ≠ 0 := by decide
theorem hpExp704027 : ¬ 704027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 704027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp704029 : Nat.Prime 704029 := by norm_num
theorem hc1704029 : (K28Cubic.c1 : ZMod 704029) ≠ 0 := by decide
theorem hpExp704029 : ¬ 704029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 704029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp704087 : Nat.Prime 704087 := by norm_num
theorem hc1704087 : (K28Cubic.c1 : ZMod 704087) ≠ 0 := by decide
theorem hpExp704087 : ¬ 704087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 704087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp704101 : Nat.Prime 704101 := by norm_num
theorem hc1704101 : (K28Cubic.c1 : ZMod 704101) ≠ 0 := by decide
theorem hpExp704101 : ¬ 704101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 704101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp704111 : Nat.Prime 704111 := by norm_num
theorem hc1704111 : (K28Cubic.c1 : ZMod 704111) ≠ 0 := by decide
theorem hpExp704111 : ¬ 704111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 704111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp704117 : Nat.Prime 704117 := by norm_num
theorem hc1704117 : (K28Cubic.c1 : ZMod 704117) ≠ 0 := by decide
theorem hpExp704117 : ¬ 704117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 704117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp704131 : Nat.Prime 704131 := by norm_num
theorem hc1704131 : (K28Cubic.c1 : ZMod 704131) ≠ 0 := by decide
theorem hpExp704131 : ¬ 704131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 704131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp704141 : Nat.Prime 704141 := by norm_num
theorem hc1704141 : (K28Cubic.c1 : ZMod 704141) ≠ 0 := by decide
theorem hpExp704141 : ¬ 704141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 704141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp704153 : Nat.Prime 704153 := by norm_num
theorem hc1704153 : (K28Cubic.c1 : ZMod 704153) ≠ 0 := by decide
theorem hpExp704153 : ¬ 704153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 704153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp704161 : Nat.Prime 704161 := by norm_num
theorem hc1704161 : (K28Cubic.c1 : ZMod 704161) ≠ 0 := by decide
theorem hpExp704161 : ¬ 704161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 704161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp704177 : Nat.Prime 704177 := by norm_num
theorem hc1704177 : (K28Cubic.c1 : ZMod 704177) ≠ 0 := by decide
theorem hpExp704177 : ¬ 704177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 704177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp704189 : Nat.Prime 704189 := by norm_num
theorem hc1704189 : (K28Cubic.c1 : ZMod 704189) ≠ 0 := by decide
theorem hpExp704189 : ¬ 704189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 704189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp704213 : Nat.Prime 704213 := by norm_num
theorem hc1704213 : (K28Cubic.c1 : ZMod 704213) ≠ 0 := by decide
theorem hpExp704213 : ¬ 704213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 704213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp704219 : Nat.Prime 704219 := by norm_num
theorem hc1704219 : (K28Cubic.c1 : ZMod 704219) ≠ 0 := by decide
theorem hpExp704219 : ¬ 704219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 704219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp704233 : Nat.Prime 704233 := by norm_num
theorem hc1704233 : (K28Cubic.c1 : ZMod 704233) ≠ 0 := by decide
theorem hpExp704233 : ¬ 704233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 704233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp704243 : Nat.Prime 704243 := by norm_num
theorem hc1704243 : (K28Cubic.c1 : ZMod 704243) ≠ 0 := by decide
theorem hpExp704243 : ¬ 704243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 704243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp704269 : Nat.Prime 704269 := by norm_num
theorem hc1704269 : (K28Cubic.c1 : ZMod 704269) ≠ 0 := by decide
theorem hpExp704269 : ¬ 704269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 704269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp704281 : Nat.Prime 704281 := by norm_num
theorem hc1704281 : (K28Cubic.c1 : ZMod 704281) ≠ 0 := by decide
theorem hpExp704281 : ¬ 704281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 704281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp704299 : Nat.Prime 704299 := by norm_num
theorem hc1704299 : (K28Cubic.c1 : ZMod 704299) ≠ 0 := by decide
theorem hpExp704299 : ¬ 704299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 704299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp704303 : Nat.Prime 704303 := by norm_num
theorem hc1704303 : (K28Cubic.c1 : ZMod 704303) ≠ 0 := by decide
theorem hpExp704303 : ¬ 704303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 704303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp704309 : Nat.Prime 704309 := by norm_num
theorem hc1704309 : (K28Cubic.c1 : ZMod 704309) ≠ 0 := by decide
theorem hpExp704309 : ¬ 704309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 704309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp704321 : Nat.Prime 704321 := by norm_num
theorem hc1704321 : (K28Cubic.c1 : ZMod 704321) ≠ 0 := by decide
theorem hpExp704321 : ¬ 704321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 704321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp704357 : Nat.Prime 704357 := by norm_num
theorem hc1704357 : (K28Cubic.c1 : ZMod 704357) ≠ 0 := by decide
theorem hpExp704357 : ¬ 704357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 704357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp704393 : Nat.Prime 704393 := by norm_num
theorem hc1704393 : (K28Cubic.c1 : ZMod 704393) ≠ 0 := by decide
theorem hpExp704393 : ¬ 704393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 704393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp704399 : Nat.Prime 704399 := by norm_num
theorem hc1704399 : (K28Cubic.c1 : ZMod 704399) ≠ 0 := by decide
theorem hpExp704399 : ¬ 704399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 704399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp704441 : Nat.Prime 704441 := by norm_num
theorem hc1704441 : (K28Cubic.c1 : ZMod 704441) ≠ 0 := by decide
theorem hpExp704441 : ¬ 704441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 704441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp704447 : Nat.Prime 704447 := by norm_num
theorem hc1704447 : (K28Cubic.c1 : ZMod 704447) ≠ 0 := by decide
theorem hpExp704447 : ¬ 704447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 704447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp704453 : Nat.Prime 704453 := by norm_num
theorem hc1704453 : (K28Cubic.c1 : ZMod 704453) ≠ 0 := by decide
theorem hpExp704453 : ¬ 704453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 704453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp704507 : Nat.Prime 704507 := by norm_num
theorem hc1704507 : (K28Cubic.c1 : ZMod 704507) ≠ 0 := by decide
theorem hpExp704507 : ¬ 704507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 704507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp704521 : Nat.Prime 704521 := by norm_num
theorem hc1704521 : (K28Cubic.c1 : ZMod 704521) ≠ 0 := by decide
theorem hpExp704521 : ¬ 704521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 704521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp704527 : Nat.Prime 704527 := by norm_num
theorem hc1704527 : (K28Cubic.c1 : ZMod 704527) ≠ 0 := by decide
theorem hpExp704527 : ¬ 704527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 704527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp704567 : Nat.Prime 704567 := by norm_num
theorem hc1704567 : (K28Cubic.c1 : ZMod 704567) ≠ 0 := by decide
theorem hpExp704567 : ¬ 704567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 704567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp704593 : Nat.Prime 704593 := by norm_num
theorem hc1704593 : (K28Cubic.c1 : ZMod 704593) ≠ 0 := by decide
theorem hpExp704593 : ¬ 704593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 704593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp704617 : Nat.Prime 704617 := by norm_num
theorem hc1704617 : (K28Cubic.c1 : ZMod 704617) ≠ 0 := by decide
theorem hpExp704617 : ¬ 704617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 704617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp704647 : Nat.Prime 704647 := by norm_num
theorem hc1704647 : (K28Cubic.c1 : ZMod 704647) ≠ 0 := by decide
theorem hpExp704647 : ¬ 704647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 704647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp704663 : Nat.Prime 704663 := by norm_num
theorem hc1704663 : (K28Cubic.c1 : ZMod 704663) ≠ 0 := by decide
theorem hpExp704663 : ¬ 704663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 704663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp704681 : Nat.Prime 704681 := by norm_num
theorem hc1704681 : (K28Cubic.c1 : ZMod 704681) ≠ 0 := by decide
theorem hpExp704681 : ¬ 704681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 704681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp704713 : Nat.Prime 704713 := by norm_num
theorem hc1704713 : (K28Cubic.c1 : ZMod 704713) ≠ 0 := by decide
theorem hpExp704713 : ¬ 704713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 704713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp704719 : Nat.Prime 704719 := by norm_num
theorem hc1704719 : (K28Cubic.c1 : ZMod 704719) ≠ 0 := by decide
theorem hpExp704719 : ¬ 704719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 704719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp704761 : Nat.Prime 704761 := by norm_num
theorem hc1704761 : (K28Cubic.c1 : ZMod 704761) ≠ 0 := by decide
theorem hpExp704761 : ¬ 704761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 704761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp704771 : Nat.Prime 704771 := by norm_num
theorem hc1704771 : (K28Cubic.c1 : ZMod 704771) ≠ 0 := by decide
theorem hpExp704771 : ¬ 704771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 704771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp704777 : Nat.Prime 704777 := by norm_num
theorem hc1704777 : (K28Cubic.c1 : ZMod 704777) ≠ 0 := by decide
theorem hpExp704777 : ¬ 704777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 704777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp704779 : Nat.Prime 704779 := by norm_num
theorem hc1704779 : (K28Cubic.c1 : ZMod 704779) ≠ 0 := by decide
theorem hpExp704779 : ¬ 704779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 704779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp704783 : Nat.Prime 704783 := by norm_num
theorem hc1704783 : (K28Cubic.c1 : ZMod 704783) ≠ 0 := by decide
theorem hpExp704783 : ¬ 704783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 704783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp704807 : Nat.Prime 704807 := by norm_num
theorem hc1704807 : (K28Cubic.c1 : ZMod 704807) ≠ 0 := by decide
theorem hpExp704807 : ¬ 704807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 704807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp704819 : Nat.Prime 704819 := by norm_num
theorem hc1704819 : (K28Cubic.c1 : ZMod 704819) ≠ 0 := by decide
theorem hpExp704819 : ¬ 704819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 704819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp704833 : Nat.Prime 704833 := by norm_num
theorem hc1704833 : (K28Cubic.c1 : ZMod 704833) ≠ 0 := by decide
theorem hpExp704833 : ¬ 704833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 704833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp704839 : Nat.Prime 704839 := by norm_num
theorem hc1704839 : (K28Cubic.c1 : ZMod 704839) ≠ 0 := by decide
theorem hpExp704839 : ¬ 704839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 704839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp704857 : Nat.Prime 704857 := by norm_num
theorem hc1704857 : (K28Cubic.c1 : ZMod 704857) ≠ 0 := by decide
theorem hpExp704857 : ¬ 704857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 704857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp704867 : Nat.Prime 704867 := by norm_num
theorem hc1704867 : (K28Cubic.c1 : ZMod 704867) ≠ 0 := by decide
theorem hpExp704867 : ¬ 704867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 704867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp704897 : Nat.Prime 704897 := by norm_num
theorem hc1704897 : (K28Cubic.c1 : ZMod 704897) ≠ 0 := by decide
theorem hpExp704897 : ¬ 704897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 704897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp704929 : Nat.Prime 704929 := by norm_num
theorem hc1704929 : (K28Cubic.c1 : ZMod 704929) ≠ 0 := by decide
theorem hpExp704929 : ¬ 704929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 704929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp704933 : Nat.Prime 704933 := by norm_num
theorem hc1704933 : (K28Cubic.c1 : ZMod 704933) ≠ 0 := by decide
theorem hpExp704933 : ¬ 704933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 704933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp704947 : Nat.Prime 704947 := by norm_num
theorem hc1704947 : (K28Cubic.c1 : ZMod 704947) ≠ 0 := by decide
theorem hpExp704947 : ¬ 704947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 704947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp704989 : Nat.Prime 704989 := by norm_num
theorem hc1704989 : (K28Cubic.c1 : ZMod 704989) ≠ 0 := by decide
theorem hpExp704989 : ¬ 704989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 704989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp704993 : Nat.Prime 704993 := by norm_num
theorem hc1704993 : (K28Cubic.c1 : ZMod 704993) ≠ 0 := by decide
theorem hpExp704993 : ¬ 704993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 704993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp705013 : Nat.Prime 705013 := by norm_num
theorem hc1705013 : (K28Cubic.c1 : ZMod 705013) ≠ 0 := by decide
theorem hpExp705013 : ¬ 705013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 705013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp705017 : Nat.Prime 705017 := by norm_num
theorem hc1705017 : (K28Cubic.c1 : ZMod 705017) ≠ 0 := by decide
theorem hpExp705017 : ¬ 705017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 705017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp705031 : Nat.Prime 705031 := by norm_num
theorem hc1705031 : (K28Cubic.c1 : ZMod 705031) ≠ 0 := by decide
theorem hpExp705031 : ¬ 705031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 705031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp705043 : Nat.Prime 705043 := by norm_num
theorem hc1705043 : (K28Cubic.c1 : ZMod 705043) ≠ 0 := by decide
theorem hpExp705043 : ¬ 705043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 705043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp705053 : Nat.Prime 705053 := by norm_num
theorem hc1705053 : (K28Cubic.c1 : ZMod 705053) ≠ 0 := by decide
theorem hpExp705053 : ¬ 705053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 705053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp705073 : Nat.Prime 705073 := by norm_num
theorem hc1705073 : (K28Cubic.c1 : ZMod 705073) ≠ 0 := by decide
theorem hpExp705073 : ¬ 705073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 705073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp705079 : Nat.Prime 705079 := by norm_num
theorem hc1705079 : (K28Cubic.c1 : ZMod 705079) ≠ 0 := by decide
theorem hpExp705079 : ¬ 705079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 705079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp705097 : Nat.Prime 705097 := by norm_num
theorem hc1705097 : (K28Cubic.c1 : ZMod 705097) ≠ 0 := by decide
theorem hpExp705097 : ¬ 705097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 705097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp705113 : Nat.Prime 705113 := by norm_num
theorem hc1705113 : (K28Cubic.c1 : ZMod 705113) ≠ 0 := by decide
theorem hpExp705113 : ¬ 705113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 705113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp705119 : Nat.Prime 705119 := by norm_num
theorem hc1705119 : (K28Cubic.c1 : ZMod 705119) ≠ 0 := by decide
theorem hpExp705119 : ¬ 705119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 705119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp705137 : Nat.Prime 705137 := by norm_num
theorem hc1705137 : (K28Cubic.c1 : ZMod 705137) ≠ 0 := by decide
theorem hpExp705137 : ¬ 705137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 705137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp705161 : Nat.Prime 705161 := by norm_num
theorem hc1705161 : (K28Cubic.c1 : ZMod 705161) ≠ 0 := by decide
theorem hpExp705161 : ¬ 705161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 705161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp705169 : Nat.Prime 705169 := by norm_num
theorem hc1705169 : (K28Cubic.c1 : ZMod 705169) ≠ 0 := by decide
theorem hpExp705169 : ¬ 705169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 705169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp705181 : Nat.Prime 705181 := by norm_num
theorem hc1705181 : (K28Cubic.c1 : ZMod 705181) ≠ 0 := by decide
theorem hpExp705181 : ¬ 705181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 705181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp705197 : Nat.Prime 705197 := by norm_num
theorem hc1705197 : (K28Cubic.c1 : ZMod 705197) ≠ 0 := by decide
theorem hpExp705197 : ¬ 705197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 705197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp705269 : Nat.Prime 705269 := by norm_num
theorem hc1705269 : (K28Cubic.c1 : ZMod 705269) ≠ 0 := by decide
theorem hpExp705269 : ¬ 705269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 705269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp705277 : Nat.Prime 705277 := by norm_num
theorem hc1705277 : (K28Cubic.c1 : ZMod 705277) ≠ 0 := by decide
theorem hpExp705277 : ¬ 705277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 705277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp705293 : Nat.Prime 705293 := by norm_num
theorem hc1705293 : (K28Cubic.c1 : ZMod 705293) ≠ 0 := by decide
theorem hpExp705293 : ¬ 705293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 705293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp705389 : Nat.Prime 705389 := by norm_num
theorem hc1705389 : (K28Cubic.c1 : ZMod 705389) ≠ 0 := by decide
theorem hpExp705389 : ¬ 705389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 705389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp705403 : Nat.Prime 705403 := by norm_num
theorem hc1705403 : (K28Cubic.c1 : ZMod 705403) ≠ 0 := by decide
theorem hpExp705403 : ¬ 705403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 705403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp705421 : Nat.Prime 705421 := by norm_num
theorem hc1705421 : (K28Cubic.c1 : ZMod 705421) ≠ 0 := by decide
theorem hpExp705421 : ¬ 705421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 705421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp705427 : Nat.Prime 705427 := by norm_num
theorem hc1705427 : (K28Cubic.c1 : ZMod 705427) ≠ 0 := by decide
theorem hpExp705427 : ¬ 705427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 705427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp705437 : Nat.Prime 705437 := by norm_num
theorem hc1705437 : (K28Cubic.c1 : ZMod 705437) ≠ 0 := by decide
theorem hpExp705437 : ¬ 705437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 705437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp705491 : Nat.Prime 705491 := by norm_num
theorem hc1705491 : (K28Cubic.c1 : ZMod 705491) ≠ 0 := by decide
theorem hpExp705491 : ¬ 705491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 705491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp705493 : Nat.Prime 705493 := by norm_num
theorem hc1705493 : (K28Cubic.c1 : ZMod 705493) ≠ 0 := by decide
theorem hpExp705493 : ¬ 705493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 705493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp705499 : Nat.Prime 705499 := by norm_num
theorem hc1705499 : (K28Cubic.c1 : ZMod 705499) ≠ 0 := by decide
theorem hpExp705499 : ¬ 705499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 705499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp705521 : Nat.Prime 705521 := by norm_num
theorem hc1705521 : (K28Cubic.c1 : ZMod 705521) ≠ 0 := by decide
theorem hpExp705521 : ¬ 705521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 705521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp705533 : Nat.Prime 705533 := by norm_num
theorem hc1705533 : (K28Cubic.c1 : ZMod 705533) ≠ 0 := by decide
theorem hpExp705533 : ¬ 705533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 705533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp705559 : Nat.Prime 705559 := by norm_num
theorem hc1705559 : (K28Cubic.c1 : ZMod 705559) ≠ 0 := by decide
theorem hpExp705559 : ¬ 705559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 705559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp705631 : Nat.Prime 705631 := by norm_num
theorem hc1705631 : (K28Cubic.c1 : ZMod 705631) ≠ 0 := by decide
theorem hpExp705631 : ¬ 705631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 705631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp705643 : Nat.Prime 705643 := by norm_num
theorem hc1705643 : (K28Cubic.c1 : ZMod 705643) ≠ 0 := by decide
theorem hpExp705643 : ¬ 705643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 705643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp705689 : Nat.Prime 705689 := by norm_num
theorem hc1705689 : (K28Cubic.c1 : ZMod 705689) ≠ 0 := by decide
theorem hpExp705689 : ¬ 705689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 705689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp705737 : Nat.Prime 705737 := by norm_num
theorem hc1705737 : (K28Cubic.c1 : ZMod 705737) ≠ 0 := by decide
theorem hpExp705737 : ¬ 705737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 705737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp705751 : Nat.Prime 705751 := by norm_num
theorem hc1705751 : (K28Cubic.c1 : ZMod 705751) ≠ 0 := by decide
theorem hpExp705751 : ¬ 705751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 705751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp705763 : Nat.Prime 705763 := by norm_num
theorem hc1705763 : (K28Cubic.c1 : ZMod 705763) ≠ 0 := by decide
theorem hpExp705763 : ¬ 705763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 705763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp705779 : Nat.Prime 705779 := by norm_num
theorem hc1705779 : (K28Cubic.c1 : ZMod 705779) ≠ 0 := by decide
theorem hpExp705779 : ¬ 705779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 705779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp705781 : Nat.Prime 705781 := by norm_num
theorem hc1705781 : (K28Cubic.c1 : ZMod 705781) ≠ 0 := by decide
theorem hpExp705781 : ¬ 705781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 705781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp705827 : Nat.Prime 705827 := by norm_num
theorem hc1705827 : (K28Cubic.c1 : ZMod 705827) ≠ 0 := by decide
theorem hpExp705827 : ¬ 705827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 705827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp705841 : Nat.Prime 705841 := by norm_num
theorem hc1705841 : (K28Cubic.c1 : ZMod 705841) ≠ 0 := by decide
theorem hpExp705841 : ¬ 705841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 705841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp705863 : Nat.Prime 705863 := by norm_num
theorem hc1705863 : (K28Cubic.c1 : ZMod 705863) ≠ 0 := by decide
theorem hpExp705863 : ¬ 705863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 705863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp705871 : Nat.Prime 705871 := by norm_num
theorem hc1705871 : (K28Cubic.c1 : ZMod 705871) ≠ 0 := by decide
theorem hpExp705871 : ¬ 705871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 705871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp705937 : Nat.Prime 705937 := by norm_num
theorem hc1705937 : (K28Cubic.c1 : ZMod 705937) ≠ 0 := by decide
theorem hpExp705937 : ¬ 705937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 705937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp705973 : Nat.Prime 705973 := by norm_num
theorem hc1705973 : (K28Cubic.c1 : ZMod 705973) ≠ 0 := by decide
theorem hpExp705973 : ¬ 705973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 705973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp705989 : Nat.Prime 705989 := by norm_num
theorem hc1705989 : (K28Cubic.c1 : ZMod 705989) ≠ 0 := by decide
theorem hpExp705989 : ¬ 705989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 705989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp706001 : Nat.Prime 706001 := by norm_num
theorem hc1706001 : (K28Cubic.c1 : ZMod 706001) ≠ 0 := by decide
theorem hpExp706001 : ¬ 706001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 706001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp706003 : Nat.Prime 706003 := by norm_num
theorem hc1706003 : (K28Cubic.c1 : ZMod 706003) ≠ 0 := by decide
theorem hpExp706003 : ¬ 706003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 706003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp706033 : Nat.Prime 706033 := by norm_num
theorem hc1706033 : (K28Cubic.c1 : ZMod 706033) ≠ 0 := by decide
theorem hpExp706033 : ¬ 706033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 706033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp706067 : Nat.Prime 706067 := by norm_num
theorem hc1706067 : (K28Cubic.c1 : ZMod 706067) ≠ 0 := by decide
theorem hpExp706067 : ¬ 706067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 706067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp706099 : Nat.Prime 706099 := by norm_num
theorem hc1706099 : (K28Cubic.c1 : ZMod 706099) ≠ 0 := by decide
theorem hpExp706099 : ¬ 706099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 706099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp706109 : Nat.Prime 706109 := by norm_num
theorem hc1706109 : (K28Cubic.c1 : ZMod 706109) ≠ 0 := by decide
theorem hpExp706109 : ¬ 706109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 706109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp706117 : Nat.Prime 706117 := by norm_num
theorem hc1706117 : (K28Cubic.c1 : ZMod 706117) ≠ 0 := by decide
theorem hpExp706117 : ¬ 706117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 706117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp706141 : Nat.Prime 706141 := by norm_num
theorem hc1706141 : (K28Cubic.c1 : ZMod 706141) ≠ 0 := by decide
theorem hpExp706141 : ¬ 706141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 706141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp706151 : Nat.Prime 706151 := by norm_num
theorem hc1706151 : (K28Cubic.c1 : ZMod 706151) ≠ 0 := by decide
theorem hpExp706151 : ¬ 706151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 706151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp706157 : Nat.Prime 706157 := by norm_num
theorem hc1706157 : (K28Cubic.c1 : ZMod 706157) ≠ 0 := by decide
theorem hpExp706157 : ¬ 706157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 706157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp706159 : Nat.Prime 706159 := by norm_num
theorem hc1706159 : (K28Cubic.c1 : ZMod 706159) ≠ 0 := by decide
theorem hpExp706159 : ¬ 706159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 706159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp706193 : Nat.Prime 706193 := by norm_num
theorem hc1706193 : (K28Cubic.c1 : ZMod 706193) ≠ 0 := by decide
theorem hpExp706193 : ¬ 706193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 706193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp706213 : Nat.Prime 706213 := by norm_num
theorem hc1706213 : (K28Cubic.c1 : ZMod 706213) ≠ 0 := by decide
theorem hpExp706213 : ¬ 706213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 706213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp706229 : Nat.Prime 706229 := by norm_num
theorem hc1706229 : (K28Cubic.c1 : ZMod 706229) ≠ 0 := by decide
theorem hpExp706229 : ¬ 706229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 706229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp706253 : Nat.Prime 706253 := by norm_num
theorem hc1706253 : (K28Cubic.c1 : ZMod 706253) ≠ 0 := by decide
theorem hpExp706253 : ¬ 706253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 706253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp706267 : Nat.Prime 706267 := by norm_num
theorem hc1706267 : (K28Cubic.c1 : ZMod 706267) ≠ 0 := by decide
theorem hpExp706267 : ¬ 706267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 706267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp706283 : Nat.Prime 706283 := by norm_num
theorem hc1706283 : (K28Cubic.c1 : ZMod 706283) ≠ 0 := by decide
theorem hpExp706283 : ¬ 706283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 706283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp706313 : Nat.Prime 706313 := by norm_num
theorem hc1706313 : (K28Cubic.c1 : ZMod 706313) ≠ 0 := by decide
theorem hpExp706313 : ¬ 706313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 706313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp706337 : Nat.Prime 706337 := by norm_num
theorem hc1706337 : (K28Cubic.c1 : ZMod 706337) ≠ 0 := by decide
theorem hpExp706337 : ¬ 706337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 706337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp706357 : Nat.Prime 706357 := by norm_num
theorem hc1706357 : (K28Cubic.c1 : ZMod 706357) ≠ 0 := by decide
theorem hpExp706357 : ¬ 706357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 706357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp706369 : Nat.Prime 706369 := by norm_num
theorem hc1706369 : (K28Cubic.c1 : ZMod 706369) ≠ 0 := by decide
theorem hpExp706369 : ¬ 706369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 706369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp706373 : Nat.Prime 706373 := by norm_num
theorem hc1706373 : (K28Cubic.c1 : ZMod 706373) ≠ 0 := by decide
theorem hpExp706373 : ¬ 706373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 706373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp706403 : Nat.Prime 706403 := by norm_num
theorem hc1706403 : (K28Cubic.c1 : ZMod 706403) ≠ 0 := by decide
theorem hpExp706403 : ¬ 706403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 706403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp706417 : Nat.Prime 706417 := by norm_num
theorem hc1706417 : (K28Cubic.c1 : ZMod 706417) ≠ 0 := by decide
theorem hpExp706417 : ¬ 706417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 706417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp706427 : Nat.Prime 706427 := by norm_num
theorem hc1706427 : (K28Cubic.c1 : ZMod 706427) ≠ 0 := by decide
theorem hpExp706427 : ¬ 706427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 706427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp706463 : Nat.Prime 706463 := by norm_num
theorem hc1706463 : (K28Cubic.c1 : ZMod 706463) ≠ 0 := by decide
theorem hpExp706463 : ¬ 706463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 706463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp706481 : Nat.Prime 706481 := by norm_num
theorem hc1706481 : (K28Cubic.c1 : ZMod 706481) ≠ 0 := by decide
theorem hpExp706481 : ¬ 706481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 706481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp706487 : Nat.Prime 706487 := by norm_num
theorem hc1706487 : (K28Cubic.c1 : ZMod 706487) ≠ 0 := by decide
theorem hpExp706487 : ¬ 706487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 706487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp706499 : Nat.Prime 706499 := by norm_num
theorem hc1706499 : (K28Cubic.c1 : ZMod 706499) ≠ 0 := by decide
theorem hpExp706499 : ¬ 706499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 706499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp706507 : Nat.Prime 706507 := by norm_num
theorem hc1706507 : (K28Cubic.c1 : ZMod 706507) ≠ 0 := by decide
theorem hpExp706507 : ¬ 706507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 706507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp706547 : Nat.Prime 706547 := by norm_num
theorem hc1706547 : (K28Cubic.c1 : ZMod 706547) ≠ 0 := by decide
theorem hpExp706547 : ¬ 706547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 706547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp706561 : Nat.Prime 706561 := by norm_num
theorem hc1706561 : (K28Cubic.c1 : ZMod 706561) ≠ 0 := by decide
theorem hpExp706561 : ¬ 706561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 706561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp706603 : Nat.Prime 706603 := by norm_num
theorem hc1706603 : (K28Cubic.c1 : ZMod 706603) ≠ 0 := by decide
theorem hpExp706603 : ¬ 706603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 706603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp706613 : Nat.Prime 706613 := by norm_num
theorem hc1706613 : (K28Cubic.c1 : ZMod 706613) ≠ 0 := by decide
theorem hpExp706613 : ¬ 706613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 706613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp706621 : Nat.Prime 706621 := by norm_num
theorem hc1706621 : (K28Cubic.c1 : ZMod 706621) ≠ 0 := by decide
theorem hpExp706621 : ¬ 706621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 706621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp706631 : Nat.Prime 706631 := by norm_num
theorem hc1706631 : (K28Cubic.c1 : ZMod 706631) ≠ 0 := by decide
theorem hpExp706631 : ¬ 706631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 706631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp706633 : Nat.Prime 706633 := by norm_num
theorem hc1706633 : (K28Cubic.c1 : ZMod 706633) ≠ 0 := by decide
theorem hpExp706633 : ¬ 706633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 706633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp706661 : Nat.Prime 706661 := by norm_num
theorem hc1706661 : (K28Cubic.c1 : ZMod 706661) ≠ 0 := by decide
theorem hpExp706661 : ¬ 706661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 706661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp706669 : Nat.Prime 706669 := by norm_num
theorem hc1706669 : (K28Cubic.c1 : ZMod 706669) ≠ 0 := by decide
theorem hpExp706669 : ¬ 706669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 706669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block56576

/-- Raw-root certificates 56576 through 56831; original columns are stored explicitly. -/
def cert56576 : Fin 256 → RootCert := ![
  { original := ⟨56593, by norm_num⟩, p := 703127, hp := Block56576.hp703127, r := 117755, t := 46426, hrt := by decide, hc1 := Block56576.hc1703127, hpExp := Block56576.hpExp703127, ht := by decide },
  { original := ⟨56594, by norm_num⟩, p := 703127, hp := Block56576.hp703127, r := 229561, t := 261820, hrt := by decide, hc1 := Block56576.hc1703127, hpExp := Block56576.hpExp703127, ht := by decide },
  { original := ⟨56595, by norm_num⟩, p := 703127, hp := Block56576.hp703127, r := 358949, t := 394881, hrt := by decide, hc1 := Block56576.hc1703127, hpExp := Block56576.hpExp703127, ht := by decide },
  { original := ⟨56596, by norm_num⟩, p := 703193, hp := Block56576.hp703193, r := 42072, t := 248985, hrt := by decide, hc1 := Block56576.hc1703193, hpExp := Block56576.hpExp703193, ht := by decide },
  { original := ⟨56597, by norm_num⟩, p := 703193, hp := Block56576.hp703193, r := 206191, t := 323293, hrt := by decide, hc1 := Block56576.hc1703193, hpExp := Block56576.hpExp703193, ht := by decide },
  { original := ⟨56598, by norm_num⟩, p := 703193, hp := Block56576.hp703193, r := 233849, t := 130915, hrt := by decide, hc1 := Block56576.hc1703193, hpExp := Block56576.hpExp703193, ht := by decide },
  { original := ⟨56599, by norm_num⟩, p := 703211, hp := Block56576.hp703211, r := 498817, t := 81834, hrt := by decide, hc1 := Block56576.hc1703211, hpExp := Block56576.hpExp703211, ht := by decide },
  { original := ⟨56600, by norm_num⟩, p := 703211, hp := Block56576.hp703211, r := 670659, t := 66163, hrt := by decide, hc1 := Block56576.hc1703211, hpExp := Block56576.hpExp703211, ht := by decide },
  { original := ⟨56601, by norm_num⟩, p := 703211, hp := Block56576.hp703211, r := 686130, t := 555214, hrt := by decide, hc1 := Block56576.hc1703211, hpExp := Block56576.hpExp703211, ht := by decide },
  { original := ⟨56602, by norm_num⟩, p := 703217, hp := Block56576.hp703217, r := 243542, t := 331955, hrt := by decide, hc1 := Block56576.hc1703217, hpExp := Block56576.hpExp703217, ht := by decide },
  { original := ⟨56603, by norm_num⟩, p := 703231, hp := Block56576.hp703231, r := 552394, t := 321541, hrt := by decide, hc1 := Block56576.hc1703231, hpExp := Block56576.hpExp703231, ht := by decide },
  { original := ⟨56604, by norm_num⟩, p := 703267, hp := Block56576.hp703267, r := 111898, t := 584880, hrt := by decide, hc1 := Block56576.hc1703267, hpExp := Block56576.hpExp703267, ht := by decide },
  { original := ⟨56605, by norm_num⟩, p := 703277, hp := Block56576.hp703277, r := 117478, t := 455394, hrt := by decide, hc1 := Block56576.hc1703277, hpExp := Block56576.hpExp703277, ht := by decide },
  { original := ⟨56606, by norm_num⟩, p := 703301, hp := Block56576.hp703301, r := 604425, t := 19702, hrt := by decide, hc1 := Block56576.hc1703301, hpExp := Block56576.hpExp703301, ht := by decide },
  { original := ⟨56607, by norm_num⟩, p := 703321, hp := Block56576.hp703321, r := 631643, t := 478900, hrt := by decide, hc1 := Block56576.hc1703321, hpExp := Block56576.hpExp703321, ht := by decide },
  { original := ⟨56608, by norm_num⟩, p := 703331, hp := Block56576.hp703331, r := 232623, t := 594374, hrt := by decide, hc1 := Block56576.hc1703331, hpExp := Block56576.hpExp703331, ht := by decide },
  { original := ⟨56609, by norm_num⟩, p := 703357, hp := Block56576.hp703357, r := 86622, t := 516304, hrt := by decide, hc1 := Block56576.hc1703357, hpExp := Block56576.hpExp703357, ht := by decide },
  { original := ⟨56610, by norm_num⟩, p := 703357, hp := Block56576.hp703357, r := 122921, t := 590861, hrt := by decide, hc1 := Block56576.hc1703357, hpExp := Block56576.hpExp703357, ht := by decide },
  { original := ⟨56611, by norm_num⟩, p := 703357, hp := Block56576.hp703357, r := 435953, t := 299549, hrt := by decide, hc1 := Block56576.hc1703357, hpExp := Block56576.hpExp703357, ht := by decide },
  { original := ⟨56612, by norm_num⟩, p := 703379, hp := Block56576.hp703379, r := 393635, t := 425198, hrt := by decide, hc1 := Block56576.hc1703379, hpExp := Block56576.hpExp703379, ht := by decide },
  { original := ⟨56613, by norm_num⟩, p := 703379, hp := Block56576.hp703379, r := 445529, t := 428244, hrt := by decide, hc1 := Block56576.hc1703379, hpExp := Block56576.hpExp703379, ht := by decide },
  { original := ⟨56614, by norm_num⟩, p := 703379, hp := Block56576.hp703379, r := 499929, t := 553316, hrt := by decide, hc1 := Block56576.hc1703379, hpExp := Block56576.hpExp703379, ht := by decide },
  { original := ⟨56615, by norm_num⟩, p := 703411, hp := Block56576.hp703411, r := 535588, t := 389700, hrt := by decide, hc1 := Block56576.hc1703411, hpExp := Block56576.hpExp703411, ht := by decide },
  { original := ⟨56616, by norm_num⟩, p := 703441, hp := Block56576.hp703441, r := 694865, t := 178695, hrt := by decide, hc1 := Block56576.hc1703441, hpExp := Block56576.hpExp703441, ht := by decide },
  { original := ⟨56617, by norm_num⟩, p := 703447, hp := Block56576.hp703447, r := 476739, t := 111407, hrt := by decide, hc1 := Block56576.hc1703447, hpExp := Block56576.hpExp703447, ht := by decide },
  { original := ⟨56618, by norm_num⟩, p := 703459, hp := Block56576.hp703459, r := 508502, t := 547817, hrt := by decide, hc1 := Block56576.hc1703459, hpExp := Block56576.hpExp703459, ht := by decide },
  { original := ⟨56619, by norm_num⟩, p := 703463, hp := Block56576.hp703463, r := 483230, t := 541040, hrt := by decide, hc1 := Block56576.hc1703463, hpExp := Block56576.hpExp703463, ht := by decide },
  { original := ⟨56620, by norm_num⟩, p := 703471, hp := Block56576.hp703471, r := 241234, t := 179649, hrt := by decide, hc1 := Block56576.hc1703471, hpExp := Block56576.hpExp703471, ht := by decide },
  { original := ⟨56621, by norm_num⟩, p := 703489, hp := Block56576.hp703489, r := 411823, t := 592776, hrt := by decide, hc1 := Block56576.hc1703489, hpExp := Block56576.hpExp703489, ht := by decide },
  { original := ⟨56622, by norm_num⟩, p := 703531, hp := Block56576.hp703531, r := 529650, t := 89118, hrt := by decide, hc1 := Block56576.hc1703531, hpExp := Block56576.hpExp703531, ht := by decide },
  { original := ⟨56623, by norm_num⟩, p := 703537, hp := Block56576.hp703537, r := 679621, t := 19440, hrt := by decide, hc1 := Block56576.hc1703537, hpExp := Block56576.hpExp703537, ht := by decide },
  { original := ⟨56624, by norm_num⟩, p := 703559, hp := Block56576.hp703559, r := 379, t := 578717, hrt := by decide, hc1 := Block56576.hc1703559, hpExp := Block56576.hpExp703559, ht := by decide },
  { original := ⟨56625, by norm_num⟩, p := 703559, hp := Block56576.hp703559, r := 22233, t := 342716, hrt := by decide, hc1 := Block56576.hc1703559, hpExp := Block56576.hpExp703559, ht := by decide },
  { original := ⟨56626, by norm_num⟩, p := 703559, hp := Block56576.hp703559, r := 702244, t := 485685, hrt := by decide, hc1 := Block56576.hc1703559, hpExp := Block56576.hpExp703559, ht := by decide },
  { original := ⟨56627, by norm_num⟩, p := 703631, hp := Block56576.hp703631, r := 304235, t := 156178, hrt := by decide, hc1 := Block56576.hc1703631, hpExp := Block56576.hpExp703631, ht := by decide },
  { original := ⟨56628, by norm_num⟩, p := 703663, hp := Block56576.hp703663, r := 489412, t := 44313, hrt := by decide, hc1 := Block56576.hc1703663, hpExp := Block56576.hpExp703663, ht := by decide },
  { original := ⟨56629, by norm_num⟩, p := 703673, hp := Block56576.hp703673, r := 367907, t := 605867, hrt := by decide, hc1 := Block56576.hc1703673, hpExp := Block56576.hpExp703673, ht := by decide },
  { original := ⟨56630, by norm_num⟩, p := 703691, hp := Block56576.hp703691, r := 239310, t := 254171, hrt := by decide, hc1 := Block56576.hc1703691, hpExp := Block56576.hpExp703691, ht := by decide },
  { original := ⟨56631, by norm_num⟩, p := 703709, hp := Block56576.hp703709, r := 359866, t := 636976, hrt := by decide, hc1 := Block56576.hc1703709, hpExp := Block56576.hpExp703709, ht := by decide },
  { original := ⟨56632, by norm_num⟩, p := 703711, hp := Block56576.hp703711, r := 626389, t := 429412, hrt := by decide, hc1 := Block56576.hc1703711, hpExp := Block56576.hpExp703711, ht := by decide },
  { original := ⟨56633, by norm_num⟩, p := 703721, hp := Block56576.hp703721, r := 297603, t := 42226, hrt := by decide, hc1 := Block56576.hc1703721, hpExp := Block56576.hpExp703721, ht := by decide },
  { original := ⟨56634, by norm_num⟩, p := 703753, hp := Block56576.hp703753, r := 234397, t := 652337, hrt := by decide, hc1 := Block56576.hc1703753, hpExp := Block56576.hpExp703753, ht := by decide },
  { original := ⟨56635, by norm_num⟩, p := 703763, hp := Block56576.hp703763, r := 589803, t := 642495, hrt := by decide, hc1 := Block56576.hc1703763, hpExp := Block56576.hpExp703763, ht := by decide },
  { original := ⟨56636, by norm_num⟩, p := 703789, hp := Block56576.hp703789, r := 57088, t := 66521, hrt := by decide, hc1 := Block56576.hc1703789, hpExp := Block56576.hpExp703789, ht := by decide },
  { original := ⟨56637, by norm_num⟩, p := 703789, hp := Block56576.hp703789, r := 256475, t := 697951, hrt := by decide, hc1 := Block56576.hc1703789, hpExp := Block56576.hpExp703789, ht := by decide },
  { original := ⟨56638, by norm_num⟩, p := 703789, hp := Block56576.hp703789, r := 656110, t := 643106, hrt := by decide, hc1 := Block56576.hc1703789, hpExp := Block56576.hpExp703789, ht := by decide },
  { original := ⟨56639, by norm_num⟩, p := 703819, hp := Block56576.hp703819, r := 141191, t := 588028, hrt := by decide, hc1 := Block56576.hc1703819, hpExp := Block56576.hpExp703819, ht := by decide },
  { original := ⟨56640, by norm_num⟩, p := 703837, hp := Block56576.hp703837, r := 237811, t := 663762, hrt := by decide, hc1 := Block56576.hc1703837, hpExp := Block56576.hpExp703837, ht := by decide },
  { original := ⟨56641, by norm_num⟩, p := 703861, hp := Block56576.hp703861, r := 306842, t := 391677, hrt := by decide, hc1 := Block56576.hc1703861, hpExp := Block56576.hpExp703861, ht := by decide },
  { original := ⟨56642, by norm_num⟩, p := 703873, hp := Block56576.hp703873, r := 497056, t := 249204, hrt := by decide, hc1 := Block56576.hc1703873, hpExp := Block56576.hpExp703873, ht := by decide },
  { original := ⟨56643, by norm_num⟩, p := 703897, hp := Block56576.hp703897, r := 268487, t := 430643, hrt := by decide, hc1 := Block56576.hc1703897, hpExp := Block56576.hpExp703897, ht := by decide },
  { original := ⟨56644, by norm_num⟩, p := 703903, hp := Block56576.hp703903, r := 48855, t := 102835, hrt := by decide, hc1 := Block56576.hc1703903, hpExp := Block56576.hpExp703903, ht := by decide },
  { original := ⟨56645, by norm_num⟩, p := 703903, hp := Block56576.hp703903, r := 447048, t := 551382, hrt := by decide, hc1 := Block56576.hc1703903, hpExp := Block56576.hpExp703903, ht := by decide },
  { original := ⟨56646, by norm_num⟩, p := 703903, hp := Block56576.hp703903, r := 672319, t := 49686, hrt := by decide, hc1 := Block56576.hc1703903, hpExp := Block56576.hpExp703903, ht := by decide },
  { original := ⟨56647, by norm_num⟩, p := 703943, hp := Block56576.hp703943, r := 621792, t := 194244, hrt := by decide, hc1 := Block56576.hc1703943, hpExp := Block56576.hpExp703943, ht := by decide },
  { original := ⟨56648, by norm_num⟩, p := 703949, hp := Block56576.hp703949, r := 509641, t := 81930, hrt := by decide, hc1 := Block56576.hc1703949, hpExp := Block56576.hpExp703949, ht := by decide },
  { original := ⟨56649, by norm_num⟩, p := 703957, hp := Block56576.hp703957, r := 47128, t := 147825, hrt := by decide, hc1 := Block56576.hc1703957, hpExp := Block56576.hpExp703957, ht := by decide },
  { original := ⟨56650, by norm_num⟩, p := 704003, hp := Block56576.hp704003, r := 233194, t := 64528, hrt := by decide, hc1 := Block56576.hc1704003, hpExp := Block56576.hpExp704003, ht := by decide },
  { original := ⟨56651, by norm_num⟩, p := 704009, hp := Block56576.hp704009, r := 376537, t := 459749, hrt := by decide, hc1 := Block56576.hc1704009, hpExp := Block56576.hpExp704009, ht := by decide },
  { original := ⟨56652, by norm_num⟩, p := 704017, hp := Block56576.hp704017, r := 98788, t := 589677, hrt := by decide, hc1 := Block56576.hc1704017, hpExp := Block56576.hpExp704017, ht := by decide },
  { original := ⟨56653, by norm_num⟩, p := 704017, hp := Block56576.hp704017, r := 209945, t := 360072, hrt := by decide, hc1 := Block56576.hc1704017, hpExp := Block56576.hpExp704017, ht := by decide },
  { original := ⟨56654, by norm_num⟩, p := 704017, hp := Block56576.hp704017, r := 285684, t := 458285, hrt := by decide, hc1 := Block56576.hc1704017, hpExp := Block56576.hpExp704017, ht := by decide },
  { original := ⟨56655, by norm_num⟩, p := 704023, hp := Block56576.hp704023, r := 485257, t := 225439, hrt := by decide, hc1 := Block56576.hc1704023, hpExp := Block56576.hpExp704023, ht := by decide },
  { original := ⟨56656, by norm_num⟩, p := 704027, hp := Block56576.hp704027, r := 335721, t := 289203, hrt := by decide, hc1 := Block56576.hc1704027, hpExp := Block56576.hpExp704027, ht := by decide },
  { original := ⟨56657, by norm_num⟩, p := 704029, hp := Block56576.hp704029, r := 417052, t := 119018, hrt := by decide, hc1 := Block56576.hc1704029, hpExp := Block56576.hpExp704029, ht := by decide },
  { original := ⟨56658, by norm_num⟩, p := 704087, hp := Block56576.hp704087, r := 514732, t := 559971, hrt := by decide, hc1 := Block56576.hc1704087, hpExp := Block56576.hpExp704087, ht := by decide },
  { original := ⟨56659, by norm_num⟩, p := 704101, hp := Block56576.hp704101, r := 64189, t := 9226, hrt := by decide, hc1 := Block56576.hc1704101, hpExp := Block56576.hpExp704101, ht := by decide },
  { original := ⟨56660, by norm_num⟩, p := 704111, hp := Block56576.hp704111, r := 219573, t := 471832, hrt := by decide, hc1 := Block56576.hc1704111, hpExp := Block56576.hpExp704111, ht := by decide },
  { original := ⟨56661, by norm_num⟩, p := 704111, hp := Block56576.hp704111, r := 237719, t := 392427, hrt := by decide, hc1 := Block56576.hc1704111, hpExp := Block56576.hpExp704111, ht := by decide },
  { original := ⟨56662, by norm_num⟩, p := 704111, hp := Block56576.hp704111, r := 447482, t := 543963, hrt := by decide, hc1 := Block56576.hc1704111, hpExp := Block56576.hpExp704111, ht := by decide },
  { original := ⟨56663, by norm_num⟩, p := 704117, hp := Block56576.hp704117, r := 140568, t := 166388, hrt := by decide, hc1 := Block56576.hc1704117, hpExp := Block56576.hpExp704117, ht := by decide },
  { original := ⟨56664, by norm_num⟩, p := 704131, hp := Block56576.hp704131, r := 18631, t := 626607, hrt := by decide, hc1 := Block56576.hc1704131, hpExp := Block56576.hpExp704131, ht := by decide },
  { original := ⟨56665, by norm_num⟩, p := 704141, hp := Block56576.hp704141, r := 659106, t := 282231, hrt := by decide, hc1 := Block56576.hc1704141, hpExp := Block56576.hpExp704141, ht := by decide },
  { original := ⟨56666, by norm_num⟩, p := 704153, hp := Block56576.hp704153, r := 223131, t := 464156, hrt := by decide, hc1 := Block56576.hc1704153, hpExp := Block56576.hpExp704153, ht := by decide },
  { original := ⟨56667, by norm_num⟩, p := 704153, hp := Block56576.hp704153, r := 566822, t := 300596, hrt := by decide, hc1 := Block56576.hc1704153, hpExp := Block56576.hpExp704153, ht := by decide },
  { original := ⟨56668, by norm_num⟩, p := 704153, hp := Block56576.hp704153, r := 650993, t := 643554, hrt := by decide, hc1 := Block56576.hc1704153, hpExp := Block56576.hpExp704153, ht := by decide },
  { original := ⟨56669, by norm_num⟩, p := 704161, hp := Block56576.hp704161, r := 3258, t := 594468, hrt := by decide, hc1 := Block56576.hc1704161, hpExp := Block56576.hpExp704161, ht := by decide },
  { original := ⟨56670, by norm_num⟩, p := 704177, hp := Block56576.hp704177, r := 559699, t := 65251, hrt := by decide, hc1 := Block56576.hc1704177, hpExp := Block56576.hpExp704177, ht := by decide },
  { original := ⟨56671, by norm_num⟩, p := 704189, hp := Block56576.hp704189, r := 232919, t := 695260, hrt := by decide, hc1 := Block56576.hc1704189, hpExp := Block56576.hpExp704189, ht := by decide },
  { original := ⟨56672, by norm_num⟩, p := 704213, hp := Block56576.hp704213, r := 154301, t := 114182, hrt := by decide, hc1 := Block56576.hc1704213, hpExp := Block56576.hpExp704213, ht := by decide },
  { original := ⟨56673, by norm_num⟩, p := 704219, hp := Block56576.hp704219, r := 589451, t := 452285, hrt := by decide, hc1 := Block56576.hc1704219, hpExp := Block56576.hpExp704219, ht := by decide },
  { original := ⟨56674, by norm_num⟩, p := 704233, hp := Block56576.hp704233, r := 20381, t := 442371, hrt := by decide, hc1 := Block56576.hc1704233, hpExp := Block56576.hpExp704233, ht := by decide },
  { original := ⟨56675, by norm_num⟩, p := 704243, hp := Block56576.hp704243, r := 73040, t := 698863, hrt := by decide, hc1 := Block56576.hc1704243, hpExp := Block56576.hpExp704243, ht := by decide },
  { original := ⟨56676, by norm_num⟩, p := 704269, hp := Block56576.hp704269, r := 294363, t := 146549, hrt := by decide, hc1 := Block56576.hc1704269, hpExp := Block56576.hpExp704269, ht := by decide },
  { original := ⟨56677, by norm_num⟩, p := 704281, hp := Block56576.hp704281, r := 319449, t := 188176, hrt := by decide, hc1 := Block56576.hc1704281, hpExp := Block56576.hpExp704281, ht := by decide },
  { original := ⟨56678, by norm_num⟩, p := 704281, hp := Block56576.hp704281, r := 569084, t := 322395, hrt := by decide, hc1 := Block56576.hc1704281, hpExp := Block56576.hpExp704281, ht := by decide },
  { original := ⟨56679, by norm_num⟩, p := 704281, hp := Block56576.hp704281, r := 583247, t := 193710, hrt := by decide, hc1 := Block56576.hc1704281, hpExp := Block56576.hpExp704281, ht := by decide },
  { original := ⟨56680, by norm_num⟩, p := 704299, hp := Block56576.hp704299, r := 143942, t := 416939, hrt := by decide, hc1 := Block56576.hc1704299, hpExp := Block56576.hpExp704299, ht := by decide },
  { original := ⟨56681, by norm_num⟩, p := 704299, hp := Block56576.hp704299, r := 222414, t := 612818, hrt := by decide, hc1 := Block56576.hc1704299, hpExp := Block56576.hpExp704299, ht := by decide },
  { original := ⟨56682, by norm_num⟩, p := 704299, hp := Block56576.hp704299, r := 436623, t := 378841, hrt := by decide, hc1 := Block56576.hc1704299, hpExp := Block56576.hpExp704299, ht := by decide },
  { original := ⟨56683, by norm_num⟩, p := 704303, hp := Block56576.hp704303, r := 374046, t := 320587, hrt := by decide, hc1 := Block56576.hc1704303, hpExp := Block56576.hpExp704303, ht := by decide },
  { original := ⟨56684, by norm_num⟩, p := 704309, hp := Block56576.hp704309, r := 231015, t := 121848, hrt := by decide, hc1 := Block56576.hc1704309, hpExp := Block56576.hpExp704309, ht := by decide },
  { original := ⟨56685, by norm_num⟩, p := 704321, hp := Block56576.hp704321, r := 18090, t := 294737, hrt := by decide, hc1 := Block56576.hc1704321, hpExp := Block56576.hpExp704321, ht := by decide },
  { original := ⟨56686, by norm_num⟩, p := 704357, hp := Block56576.hp704357, r := 253440, t := 628112, hrt := by decide, hc1 := Block56576.hc1704357, hpExp := Block56576.hpExp704357, ht := by decide },
  { original := ⟨56687, by norm_num⟩, p := 704393, hp := Block56576.hp704393, r := 100698, t := 269950, hrt := by decide, hc1 := Block56576.hc1704393, hpExp := Block56576.hpExp704393, ht := by decide },
  { original := ⟨56688, by norm_num⟩, p := 704399, hp := Block56576.hp704399, r := 462245, t := 260333, hrt := by decide, hc1 := Block56576.hc1704399, hpExp := Block56576.hpExp704399, ht := by decide },
  { original := ⟨56689, by norm_num⟩, p := 704441, hp := Block56576.hp704441, r := 138060, t := 28689, hrt := by decide, hc1 := Block56576.hc1704441, hpExp := Block56576.hpExp704441, ht := by decide },
  { original := ⟨56690, by norm_num⟩, p := 704447, hp := Block56576.hp704447, r := 71340, t := 523110, hrt := by decide, hc1 := Block56576.hc1704447, hpExp := Block56576.hpExp704447, ht := by decide },
  { original := ⟨56691, by norm_num⟩, p := 704447, hp := Block56576.hp704447, r := 213035, t := 414083, hrt := by decide, hc1 := Block56576.hc1704447, hpExp := Block56576.hpExp704447, ht := by decide },
  { original := ⟨56692, by norm_num⟩, p := 704447, hp := Block56576.hp704447, r := 602585, t := 471701, hrt := by decide, hc1 := Block56576.hc1704447, hpExp := Block56576.hpExp704447, ht := by decide },
  { original := ⟨56693, by norm_num⟩, p := 704453, hp := Block56576.hp704453, r := 155763, t := 438563, hrt := by decide, hc1 := Block56576.hc1704453, hpExp := Block56576.hpExp704453, ht := by decide },
  { original := ⟨56694, by norm_num⟩, p := 704507, hp := Block56576.hp704507, r := 530850, t := 118371, hrt := by decide, hc1 := Block56576.hc1704507, hpExp := Block56576.hpExp704507, ht := by decide },
  { original := ⟨56695, by norm_num⟩, p := 704521, hp := Block56576.hp704521, r := 347764, t := 447875, hrt := by decide, hc1 := Block56576.hc1704521, hpExp := Block56576.hpExp704521, ht := by decide },
  { original := ⟨56696, by norm_num⟩, p := 704527, hp := Block56576.hp704527, r := 640166, t := 554099, hrt := by decide, hc1 := Block56576.hc1704527, hpExp := Block56576.hpExp704527, ht := by decide },
  { original := ⟨56697, by norm_num⟩, p := 704567, hp := Block56576.hp704567, r := 438739, t := 434487, hrt := by decide, hc1 := Block56576.hc1704567, hpExp := Block56576.hpExp704567, ht := by decide },
  { original := ⟨56698, by norm_num⟩, p := 704593, hp := Block56576.hp704593, r := 246205, t := 85971, hrt := by decide, hc1 := Block56576.hc1704593, hpExp := Block56576.hpExp704593, ht := by decide },
  { original := ⟨56699, by norm_num⟩, p := 704617, hp := Block56576.hp704617, r := 366413, t := 568284, hrt := by decide, hc1 := Block56576.hc1704617, hpExp := Block56576.hpExp704617, ht := by decide },
  { original := ⟨56700, by norm_num⟩, p := 704617, hp := Block56576.hp704617, r := 630311, t := 312328, hrt := by decide, hc1 := Block56576.hc1704617, hpExp := Block56576.hpExp704617, ht := by decide },
  { original := ⟨56701, by norm_num⟩, p := 704617, hp := Block56576.hp704617, r := 694057, t := 528622, hrt := by decide, hc1 := Block56576.hc1704617, hpExp := Block56576.hpExp704617, ht := by decide },
  { original := ⟨56702, by norm_num⟩, p := 704647, hp := Block56576.hp704647, r := 42659, t := 493557, hrt := by decide, hc1 := Block56576.hc1704647, hpExp := Block56576.hpExp704647, ht := by decide },
  { original := ⟨56703, by norm_num⟩, p := 704663, hp := Block56576.hp704663, r := 505491, t := 490012, hrt := by decide, hc1 := Block56576.hc1704663, hpExp := Block56576.hpExp704663, ht := by decide },
  { original := ⟨56704, by norm_num⟩, p := 704681, hp := Block56576.hp704681, r := 318726, t := 187282, hrt := by decide, hc1 := Block56576.hc1704681, hpExp := Block56576.hpExp704681, ht := by decide },
  { original := ⟨56705, by norm_num⟩, p := 704713, hp := Block56576.hp704713, r := 233114, t := 322117, hrt := by decide, hc1 := Block56576.hc1704713, hpExp := Block56576.hpExp704713, ht := by decide },
  { original := ⟨56706, by norm_num⟩, p := 704719, hp := Block56576.hp704719, r := 629199, t := 537646, hrt := by decide, hc1 := Block56576.hc1704719, hpExp := Block56576.hpExp704719, ht := by decide },
  { original := ⟨56707, by norm_num⟩, p := 704761, hp := Block56576.hp704761, r := 151286, t := 486199, hrt := by decide, hc1 := Block56576.hc1704761, hpExp := Block56576.hpExp704761, ht := by decide },
  { original := ⟨56708, by norm_num⟩, p := 704771, hp := Block56576.hp704771, r := 448465, t := 255853, hrt := by decide, hc1 := Block56576.hc1704771, hpExp := Block56576.hpExp704771, ht := by decide },
  { original := ⟨56709, by norm_num⟩, p := 704771, hp := Block56576.hp704771, r := 575080, t := 274340, hrt := by decide, hc1 := Block56576.hc1704771, hpExp := Block56576.hpExp704771, ht := by decide },
  { original := ⟨56710, by norm_num⟩, p := 704771, hp := Block56576.hp704771, r := 682675, t := 174578, hrt := by decide, hc1 := Block56576.hc1704771, hpExp := Block56576.hpExp704771, ht := by decide },
  { original := ⟨56711, by norm_num⟩, p := 704777, hp := Block56576.hp704777, r := 469274, t := 687616, hrt := by decide, hc1 := Block56576.hc1704777, hpExp := Block56576.hpExp704777, ht := by decide },
  { original := ⟨56712, by norm_num⟩, p := 704779, hp := Block56576.hp704779, r := 107809, t := 205465, hrt := by decide, hc1 := Block56576.hc1704779, hpExp := Block56576.hpExp704779, ht := by decide },
  { original := ⟨56713, by norm_num⟩, p := 704783, hp := Block56576.hp704783, r := 682720, t := 638453, hrt := by decide, hc1 := Block56576.hc1704783, hpExp := Block56576.hpExp704783, ht := by decide },
  { original := ⟨56714, by norm_num⟩, p := 704807, hp := Block56576.hp704807, r := 58357, t := 533562, hrt := by decide, hc1 := Block56576.hc1704807, hpExp := Block56576.hpExp704807, ht := by decide },
  { original := ⟨56715, by norm_num⟩, p := 704819, hp := Block56576.hp704819, r := 153730, t := 253183, hrt := by decide, hc1 := Block56576.hc1704819, hpExp := Block56576.hpExp704819, ht := by decide },
  { original := ⟨56716, by norm_num⟩, p := 704819, hp := Block56576.hp704819, r := 436223, t := 32383, hrt := by decide, hc1 := Block56576.hc1704819, hpExp := Block56576.hpExp704819, ht := by decide },
  { original := ⟨56717, by norm_num⟩, p := 704819, hp := Block56576.hp704819, r := 540387, t := 419253, hrt := by decide, hc1 := Block56576.hc1704819, hpExp := Block56576.hpExp704819, ht := by decide },
  { original := ⟨56718, by norm_num⟩, p := 704833, hp := Block56576.hp704833, r := 616248, t := 583578, hrt := by decide, hc1 := Block56576.hc1704833, hpExp := Block56576.hpExp704833, ht := by decide },
  { original := ⟨56719, by norm_num⟩, p := 704839, hp := Block56576.hp704839, r := 104035, t := 397737, hrt := by decide, hc1 := Block56576.hc1704839, hpExp := Block56576.hpExp704839, ht := by decide },
  { original := ⟨56720, by norm_num⟩, p := 704857, hp := Block56576.hp704857, r := 14437, t := 367862, hrt := by decide, hc1 := Block56576.hc1704857, hpExp := Block56576.hpExp704857, ht := by decide },
  { original := ⟨56721, by norm_num⟩, p := 704867, hp := Block56576.hp704867, r := 522449, t := 172449, hrt := by decide, hc1 := Block56576.hc1704867, hpExp := Block56576.hpExp704867, ht := by decide },
  { original := ⟨56722, by norm_num⟩, p := 704897, hp := Block56576.hp704897, r := 8253, t := 56695, hrt := by decide, hc1 := Block56576.hc1704897, hpExp := Block56576.hpExp704897, ht := by decide },
  { original := ⟨56723, by norm_num⟩, p := 704929, hp := Block56576.hp704929, r := 148226, t := 222390, hrt := by decide, hc1 := Block56576.hc1704929, hpExp := Block56576.hpExp704929, ht := by decide },
  { original := ⟨56724, by norm_num⟩, p := 704929, hp := Block56576.hp704929, r := 331146, t := 684758, hrt := by decide, hc1 := Block56576.hc1704929, hpExp := Block56576.hpExp704929, ht := by decide },
  { original := ⟨56725, by norm_num⟩, p := 704929, hp := Block56576.hp704929, r := 461739, t := 502710, hrt := by decide, hc1 := Block56576.hc1704929, hpExp := Block56576.hpExp704929, ht := by decide },
  { original := ⟨56726, by norm_num⟩, p := 704933, hp := Block56576.hp704933, r := 183162, t := 581710, hrt := by decide, hc1 := Block56576.hc1704933, hpExp := Block56576.hpExp704933, ht := by decide },
  { original := ⟨56727, by norm_num⟩, p := 704947, hp := Block56576.hp704947, r := 161715, t := 589896, hrt := by decide, hc1 := Block56576.hc1704947, hpExp := Block56576.hpExp704947, ht := by decide },
  { original := ⟨56728, by norm_num⟩, p := 704989, hp := Block56576.hp704989, r := 251688, t := 565471, hrt := by decide, hc1 := Block56576.hc1704989, hpExp := Block56576.hpExp704989, ht := by decide },
  { original := ⟨56729, by norm_num⟩, p := 704993, hp := Block56576.hp704993, r := 390950, t := 592008, hrt := by decide, hc1 := Block56576.hc1704993, hpExp := Block56576.hpExp704993, ht := by decide },
  { original := ⟨56730, by norm_num⟩, p := 705013, hp := Block56576.hp705013, r := 15316, t := 428878, hrt := by decide, hc1 := Block56576.hc1705013, hpExp := Block56576.hpExp705013, ht := by decide },
  { original := ⟨56731, by norm_num⟩, p := 705017, hp := Block56576.hp705017, r := 569356, t := 656434, hrt := by decide, hc1 := Block56576.hc1705017, hpExp := Block56576.hpExp705017, ht := by decide },
  { original := ⟨56732, by norm_num⟩, p := 705031, hp := Block56576.hp705031, r := 174554, t := 416552, hrt := by decide, hc1 := Block56576.hc1705031, hpExp := Block56576.hpExp705031, ht := by decide },
  { original := ⟨56733, by norm_num⟩, p := 705031, hp := Block56576.hp705031, r := 298258, t := 100122, hrt := by decide, hc1 := Block56576.hc1705031, hpExp := Block56576.hpExp705031, ht := by decide },
  { original := ⟨56734, by norm_num⟩, p := 705031, hp := Block56576.hp705031, r := 472557, t := 188357, hrt := by decide, hc1 := Block56576.hc1705031, hpExp := Block56576.hpExp705031, ht := by decide },
  { original := ⟨56735, by norm_num⟩, p := 705043, hp := Block56576.hp705043, r := 362167, t := 10244, hrt := by decide, hc1 := Block56576.hc1705043, hpExp := Block56576.hpExp705043, ht := by decide },
  { original := ⟨56736, by norm_num⟩, p := 705053, hp := Block56576.hp705053, r := 304989, t := 606366, hrt := by decide, hc1 := Block56576.hc1705053, hpExp := Block56576.hpExp705053, ht := by decide },
  { original := ⟨56737, by norm_num⟩, p := 705073, hp := Block56576.hp705073, r := 478497, t := 113090, hrt := by decide, hc1 := Block56576.hc1705073, hpExp := Block56576.hpExp705073, ht := by decide },
  { original := ⟨56738, by norm_num⟩, p := 705079, hp := Block56576.hp705079, r := 679789, t := 585665, hrt := by decide, hc1 := Block56576.hc1705079, hpExp := Block56576.hpExp705079, ht := by decide },
  { original := ⟨56739, by norm_num⟩, p := 705097, hp := Block56576.hp705097, r := 150707, t := 21133, hrt := by decide, hc1 := Block56576.hc1705097, hpExp := Block56576.hpExp705097, ht := by decide },
  { original := ⟨56740, by norm_num⟩, p := 705113, hp := Block56576.hp705113, r := 481434, t := 90230, hrt := by decide, hc1 := Block56576.hc1705113, hpExp := Block56576.hpExp705113, ht := by decide },
  { original := ⟨56741, by norm_num⟩, p := 705119, hp := Block56576.hp705119, r := 14673, t := 697251, hrt := by decide, hc1 := Block56576.hc1705119, hpExp := Block56576.hpExp705119, ht := by decide },
  { original := ⟨56742, by norm_num⟩, p := 705119, hp := Block56576.hp705119, r := 65382, t := 651396, hrt := by decide, hc1 := Block56576.hc1705119, hpExp := Block56576.hpExp705119, ht := by decide },
  { original := ⟨56743, by norm_num⟩, p := 705119, hp := Block56576.hp705119, r := 394701, t := 61591, hrt := by decide, hc1 := Block56576.hc1705119, hpExp := Block56576.hpExp705119, ht := by decide },
  { original := ⟨56744, by norm_num⟩, p := 705137, hp := Block56576.hp705137, r := 322956, t := 688072, hrt := by decide, hc1 := Block56576.hc1705137, hpExp := Block56576.hpExp705137, ht := by decide },
  { original := ⟨56745, by norm_num⟩, p := 705161, hp := Block56576.hp705161, r := 51906, t := 222267, hrt := by decide, hc1 := Block56576.hc1705161, hpExp := Block56576.hpExp705161, ht := by decide },
  { original := ⟨56746, by norm_num⟩, p := 705169, hp := Block56576.hp705169, r := 175748, t := 121718, hrt := by decide, hc1 := Block56576.hc1705169, hpExp := Block56576.hpExp705169, ht := by decide },
  { original := ⟨56747, by norm_num⟩, p := 705181, hp := Block56576.hp705181, r := 603665, t := 686159, hrt := by decide, hc1 := Block56576.hc1705181, hpExp := Block56576.hpExp705181, ht := by decide },
  { original := ⟨56748, by norm_num⟩, p := 705197, hp := Block56576.hp705197, r := 13194, t := 461607, hrt := by decide, hc1 := Block56576.hc1705197, hpExp := Block56576.hpExp705197, ht := by decide },
  { original := ⟨56749, by norm_num⟩, p := 705269, hp := Block56576.hp705269, r := 594409, t := 314348, hrt := by decide, hc1 := Block56576.hc1705269, hpExp := Block56576.hpExp705269, ht := by decide },
  { original := ⟨56750, by norm_num⟩, p := 705277, hp := Block56576.hp705277, r := 572289, t := 685739, hrt := by decide, hc1 := Block56576.hc1705277, hpExp := Block56576.hpExp705277, ht := by decide },
  { original := ⟨56751, by norm_num⟩, p := 705293, hp := Block56576.hp705293, r := 98973, t := 84063, hrt := by decide, hc1 := Block56576.hc1705293, hpExp := Block56576.hpExp705293, ht := by decide },
  { original := ⟨56752, by norm_num⟩, p := 705389, hp := Block56576.hp705389, r := 537765, t := 568944, hrt := by decide, hc1 := Block56576.hc1705389, hpExp := Block56576.hpExp705389, ht := by decide },
  { original := ⟨56753, by norm_num⟩, p := 705403, hp := Block56576.hp705403, r := 463583, t := 690548, hrt := by decide, hc1 := Block56576.hc1705403, hpExp := Block56576.hpExp705403, ht := by decide },
  { original := ⟨56754, by norm_num⟩, p := 705421, hp := Block56576.hp705421, r := 213429, t := 73264, hrt := by decide, hc1 := Block56576.hc1705421, hpExp := Block56576.hpExp705421, ht := by decide },
  { original := ⟨56755, by norm_num⟩, p := 705421, hp := Block56576.hp705421, r := 650827, t := 248386, hrt := by decide, hc1 := Block56576.hc1705421, hpExp := Block56576.hpExp705421, ht := by decide },
  { original := ⟨56756, by norm_num⟩, p := 705421, hp := Block56576.hp705421, r := 656949, t := 383771, hrt := by decide, hc1 := Block56576.hc1705421, hpExp := Block56576.hpExp705421, ht := by decide },
  { original := ⟨56757, by norm_num⟩, p := 705427, hp := Block56576.hp705427, r := 614594, t := 26062, hrt := by decide, hc1 := Block56576.hc1705427, hpExp := Block56576.hpExp705427, ht := by decide },
  { original := ⟨56758, by norm_num⟩, p := 705437, hp := Block56576.hp705437, r := 58571, t := 191673, hrt := by decide, hc1 := Block56576.hc1705437, hpExp := Block56576.hpExp705437, ht := by decide },
  { original := ⟨56759, by norm_num⟩, p := 705491, hp := Block56576.hp705491, r := 254790, t := 463693, hrt := by decide, hc1 := Block56576.hc1705491, hpExp := Block56576.hpExp705491, ht := by decide },
  { original := ⟨56760, by norm_num⟩, p := 705493, hp := Block56576.hp705493, r := 154311, t := 52500, hrt := by decide, hc1 := Block56576.hc1705493, hpExp := Block56576.hpExp705493, ht := by decide },
  { original := ⟨56761, by norm_num⟩, p := 705499, hp := Block56576.hp705499, r := 106441, t := 417462, hrt := by decide, hc1 := Block56576.hc1705499, hpExp := Block56576.hpExp705499, ht := by decide },
  { original := ⟨56762, by norm_num⟩, p := 705521, hp := Block56576.hp705521, r := 578106, t := 470462, hrt := by decide, hc1 := Block56576.hc1705521, hpExp := Block56576.hpExp705521, ht := by decide },
  { original := ⟨56763, by norm_num⟩, p := 705533, hp := Block56576.hp705533, r := 353402, t := 67283, hrt := by decide, hc1 := Block56576.hc1705533, hpExp := Block56576.hpExp705533, ht := by decide },
  { original := ⟨56764, by norm_num⟩, p := 705533, hp := Block56576.hp705533, r := 404998, t := 174158, hrt := by decide, hc1 := Block56576.hc1705533, hpExp := Block56576.hpExp705533, ht := by decide },
  { original := ⟨56765, by norm_num⟩, p := 705533, hp := Block56576.hp705533, r := 676616, t := 464092, hrt := by decide, hc1 := Block56576.hc1705533, hpExp := Block56576.hpExp705533, ht := by decide },
  { original := ⟨56766, by norm_num⟩, p := 705559, hp := Block56576.hp705559, r := 329334, t := 11704, hrt := by decide, hc1 := Block56576.hc1705559, hpExp := Block56576.hpExp705559, ht := by decide },
  { original := ⟨56767, by norm_num⟩, p := 705559, hp := Block56576.hp705559, r := 598987, t := 248082, hrt := by decide, hc1 := Block56576.hc1705559, hpExp := Block56576.hpExp705559, ht := by decide },
  { original := ⟨56768, by norm_num⟩, p := 705559, hp := Block56576.hp705559, r := 672347, t := 445773, hrt := by decide, hc1 := Block56576.hc1705559, hpExp := Block56576.hpExp705559, ht := by decide },
  { original := ⟨56769, by norm_num⟩, p := 705631, hp := Block56576.hp705631, r := 468617, t := 493591, hrt := by decide, hc1 := Block56576.hc1705631, hpExp := Block56576.hpExp705631, ht := by decide },
  { original := ⟨56770, by norm_num⟩, p := 705643, hp := Block56576.hp705643, r := 56874, t := 420798, hrt := by decide, hc1 := Block56576.hc1705643, hpExp := Block56576.hpExp705643, ht := by decide },
  { original := ⟨56771, by norm_num⟩, p := 705643, hp := Block56576.hp705643, r := 75540, t := 170022, hrt := by decide, hc1 := Block56576.hc1705643, hpExp := Block56576.hpExp705643, ht := by decide },
  { original := ⟨56772, by norm_num⟩, p := 705643, hp := Block56576.hp705643, r := 563398, t := 114823, hrt := by decide, hc1 := Block56576.hc1705643, hpExp := Block56576.hpExp705643, ht := by decide },
  { original := ⟨56773, by norm_num⟩, p := 705689, hp := Block56576.hp705689, r := 634510, t := 635081, hrt := by decide, hc1 := Block56576.hc1705689, hpExp := Block56576.hpExp705689, ht := by decide },
  { original := ⟨56774, by norm_num⟩, p := 705737, hp := Block56576.hp705737, r := 426512, t := 61784, hrt := by decide, hc1 := Block56576.hc1705737, hpExp := Block56576.hpExp705737, ht := by decide },
  { original := ⟨56775, by norm_num⟩, p := 705751, hp := Block56576.hp705751, r := 641898, t := 463174, hrt := by decide, hc1 := Block56576.hc1705751, hpExp := Block56576.hpExp705751, ht := by decide },
  { original := ⟨56776, by norm_num⟩, p := 705763, hp := Block56576.hp705763, r := 531063, t := 48758, hrt := by decide, hc1 := Block56576.hc1705763, hpExp := Block56576.hpExp705763, ht := by decide },
  { original := ⟨56777, by norm_num⟩, p := 705779, hp := Block56576.hp705779, r := 497590, t := 630687, hrt := by decide, hc1 := Block56576.hc1705779, hpExp := Block56576.hpExp705779, ht := by decide },
  { original := ⟨56778, by norm_num⟩, p := 705781, hp := Block56576.hp705781, r := 17409, t := 630141, hrt := by decide, hc1 := Block56576.hc1705781, hpExp := Block56576.hpExp705781, ht := by decide },
  { original := ⟨56779, by norm_num⟩, p := 705827, hp := Block56576.hp705827, r := 124464, t := 265730, hrt := by decide, hc1 := Block56576.hc1705827, hpExp := Block56576.hpExp705827, ht := by decide },
  { original := ⟨56780, by norm_num⟩, p := 705827, hp := Block56576.hp705827, r := 195237, t := 119418, hrt := by decide, hc1 := Block56576.hc1705827, hpExp := Block56576.hpExp705827, ht := by decide },
  { original := ⟨56781, by norm_num⟩, p := 705827, hp := Block56576.hp705827, r := 621953, t := 320679, hrt := by decide, hc1 := Block56576.hc1705827, hpExp := Block56576.hpExp705827, ht := by decide },
  { original := ⟨56782, by norm_num⟩, p := 705841, hp := Block56576.hp705841, r := 65199, t := 122063, hrt := by decide, hc1 := Block56576.hc1705841, hpExp := Block56576.hpExp705841, ht := by decide },
  { original := ⟨56783, by norm_num⟩, p := 705863, hp := Block56576.hp705863, r := 486648, t := 632422, hrt := by decide, hc1 := Block56576.hc1705863, hpExp := Block56576.hpExp705863, ht := by decide },
  { original := ⟨56784, by norm_num⟩, p := 705871, hp := Block56576.hp705871, r := 223814, t := 147180, hrt := by decide, hc1 := Block56576.hc1705871, hpExp := Block56576.hpExp705871, ht := by decide },
  { original := ⟨56785, by norm_num⟩, p := 705937, hp := Block56576.hp705937, r := 153230, t := 463716, hrt := by decide, hc1 := Block56576.hc1705937, hpExp := Block56576.hpExp705937, ht := by decide },
  { original := ⟨56786, by norm_num⟩, p := 705973, hp := Block56576.hp705973, r := 248181, t := 203464, hrt := by decide, hc1 := Block56576.hc1705973, hpExp := Block56576.hpExp705973, ht := by decide },
  { original := ⟨56787, by norm_num⟩, p := 705973, hp := Block56576.hp705973, r := 402380, t := 133063, hrt := by decide, hc1 := Block56576.hc1705973, hpExp := Block56576.hpExp705973, ht := by decide },
  { original := ⟨56788, by norm_num⟩, p := 705973, hp := Block56576.hp705973, r := 527539, t := 369446, hrt := by decide, hc1 := Block56576.hc1705973, hpExp := Block56576.hpExp705973, ht := by decide },
  { original := ⟨56789, by norm_num⟩, p := 705989, hp := Block56576.hp705989, r := 577406, t := 604829, hrt := by decide, hc1 := Block56576.hc1705989, hpExp := Block56576.hpExp705989, ht := by decide },
  { original := ⟨56790, by norm_num⟩, p := 706001, hp := Block56576.hp706001, r := 253534, t := 123756, hrt := by decide, hc1 := Block56576.hc1706001, hpExp := Block56576.hpExp706001, ht := by decide },
  { original := ⟨56791, by norm_num⟩, p := 706003, hp := Block56576.hp706003, r := 368138, t := 30188, hrt := by decide, hc1 := Block56576.hc1706003, hpExp := Block56576.hpExp706003, ht := by decide },
  { original := ⟨56792, by norm_num⟩, p := 706033, hp := Block56576.hp706033, r := 482099, t := 373377, hrt := by decide, hc1 := Block56576.hc1706033, hpExp := Block56576.hpExp706033, ht := by decide },
  { original := ⟨56793, by norm_num⟩, p := 706067, hp := Block56576.hp706067, r := 661363, t := 138331, hrt := by decide, hc1 := Block56576.hc1706067, hpExp := Block56576.hpExp706067, ht := by decide },
  { original := ⟨56794, by norm_num⟩, p := 706099, hp := Block56576.hp706099, r := 270161, t := 446068, hrt := by decide, hc1 := Block56576.hc1706099, hpExp := Block56576.hpExp706099, ht := by decide },
  { original := ⟨56795, by norm_num⟩, p := 706109, hp := Block56576.hp706109, r := 307011, t := 633411, hrt := by decide, hc1 := Block56576.hc1706109, hpExp := Block56576.hpExp706109, ht := by decide },
  { original := ⟨56796, by norm_num⟩, p := 706117, hp := Block56576.hp706117, r := 110376, t := 539770, hrt := by decide, hc1 := Block56576.hc1706117, hpExp := Block56576.hpExp706117, ht := by decide },
  { original := ⟨56797, by norm_num⟩, p := 706141, hp := Block56576.hp706141, r := 661946, t := 698810, hrt := by decide, hc1 := Block56576.hc1706141, hpExp := Block56576.hpExp706141, ht := by decide },
  { original := ⟨56798, by norm_num⟩, p := 706151, hp := Block56576.hp706151, r := 349778, t := 478712, hrt := by decide, hc1 := Block56576.hc1706151, hpExp := Block56576.hpExp706151, ht := by decide },
  { original := ⟨56799, by norm_num⟩, p := 706151, hp := Block56576.hp706151, r := 354754, t := 515549, hrt := by decide, hc1 := Block56576.hc1706151, hpExp := Block56576.hpExp706151, ht := by decide },
  { original := ⟨56800, by norm_num⟩, p := 706151, hp := Block56576.hp706151, r := 359161, t := 418041, hrt := by decide, hc1 := Block56576.hc1706151, hpExp := Block56576.hpExp706151, ht := by decide },
  { original := ⟨56801, by norm_num⟩, p := 706157, hp := Block56576.hp706157, r := 182395, t := 442923, hrt := by decide, hc1 := Block56576.hc1706157, hpExp := Block56576.hpExp706157, ht := by decide },
  { original := ⟨56802, by norm_num⟩, p := 706159, hp := Block56576.hp706159, r := 225514, t := 638703, hrt := by decide, hc1 := Block56576.hc1706159, hpExp := Block56576.hpExp706159, ht := by decide },
  { original := ⟨56803, by norm_num⟩, p := 706193, hp := Block56576.hp706193, r := 664938, t := 290840, hrt := by decide, hc1 := Block56576.hc1706193, hpExp := Block56576.hpExp706193, ht := by decide },
  { original := ⟨56804, by norm_num⟩, p := 706213, hp := Block56576.hp706213, r := 67448, t := 278190, hrt := by decide, hc1 := Block56576.hc1706213, hpExp := Block56576.hpExp706213, ht := by decide },
  { original := ⟨56805, by norm_num⟩, p := 706213, hp := Block56576.hp706213, r := 186970, t := 19267, hrt := by decide, hc1 := Block56576.hc1706213, hpExp := Block56576.hpExp706213, ht := by decide },
  { original := ⟨56806, by norm_num⟩, p := 706213, hp := Block56576.hp706213, r := 594812, t := 408756, hrt := by decide, hc1 := Block56576.hc1706213, hpExp := Block56576.hpExp706213, ht := by decide },
  { original := ⟨56807, by norm_num⟩, p := 706229, hp := Block56576.hp706229, r := 237665, t := 149650, hrt := by decide, hc1 := Block56576.hc1706229, hpExp := Block56576.hpExp706229, ht := by decide },
  { original := ⟨56808, by norm_num⟩, p := 706253, hp := Block56576.hp706253, r := 375917, t := 46304, hrt := by decide, hc1 := Block56576.hc1706253, hpExp := Block56576.hpExp706253, ht := by decide },
  { original := ⟨56809, by norm_num⟩, p := 706267, hp := Block56576.hp706267, r := 380547, t := 279221, hrt := by decide, hc1 := Block56576.hc1706267, hpExp := Block56576.hpExp706267, ht := by decide },
  { original := ⟨56810, by norm_num⟩, p := 706283, hp := Block56576.hp706283, r := 292055, t := 699051, hrt := by decide, hc1 := Block56576.hc1706283, hpExp := Block56576.hpExp706283, ht := by decide },
  { original := ⟨56811, by norm_num⟩, p := 706313, hp := Block56576.hp706313, r := 315489, t := 306057, hrt := by decide, hc1 := Block56576.hc1706313, hpExp := Block56576.hpExp706313, ht := by decide },
  { original := ⟨56812, by norm_num⟩, p := 706337, hp := Block56576.hp706337, r := 101375, t := 357729, hrt := by decide, hc1 := Block56576.hc1706337, hpExp := Block56576.hpExp706337, ht := by decide },
  { original := ⟨56813, by norm_num⟩, p := 706337, hp := Block56576.hp706337, r := 537433, t := 144273, hrt := by decide, hc1 := Block56576.hc1706337, hpExp := Block56576.hpExp706337, ht := by decide },
  { original := ⟨56814, by norm_num⟩, p := 706337, hp := Block56576.hp706337, r := 628037, t := 204335, hrt := by decide, hc1 := Block56576.hc1706337, hpExp := Block56576.hpExp706337, ht := by decide },
  { original := ⟨56815, by norm_num⟩, p := 706357, hp := Block56576.hp706357, r := 145046, t := 66134, hrt := by decide, hc1 := Block56576.hc1706357, hpExp := Block56576.hpExp706357, ht := by decide },
  { original := ⟨56816, by norm_num⟩, p := 706369, hp := Block56576.hp706369, r := 478793, t := 354917, hrt := by decide, hc1 := Block56576.hc1706369, hpExp := Block56576.hpExp706369, ht := by decide },
  { original := ⟨56817, by norm_num⟩, p := 706373, hp := Block56576.hp706373, r := 628510, t := 466534, hrt := by decide, hc1 := Block56576.hc1706373, hpExp := Block56576.hpExp706373, ht := by decide },
  { original := ⟨56818, by norm_num⟩, p := 706403, hp := Block56576.hp706403, r := 139891, t := 361075, hrt := by decide, hc1 := Block56576.hc1706403, hpExp := Block56576.hpExp706403, ht := by decide },
  { original := ⟨56819, by norm_num⟩, p := 706403, hp := Block56576.hp706403, r := 395350, t := 199171, hrt := by decide, hc1 := Block56576.hc1706403, hpExp := Block56576.hpExp706403, ht := by decide },
  { original := ⟨56820, by norm_num⟩, p := 706403, hp := Block56576.hp706403, r := 498239, t := 146157, hrt := by decide, hc1 := Block56576.hc1706403, hpExp := Block56576.hpExp706403, ht := by decide },
  { original := ⟨56821, by norm_num⟩, p := 706417, hp := Block56576.hp706417, r := 554940, t := 403782, hrt := by decide, hc1 := Block56576.hc1706417, hpExp := Block56576.hpExp706417, ht := by decide },
  { original := ⟨56822, by norm_num⟩, p := 706427, hp := Block56576.hp706427, r := 549658, t := 390747, hrt := by decide, hc1 := Block56576.hc1706427, hpExp := Block56576.hpExp706427, ht := by decide },
  { original := ⟨56823, by norm_num⟩, p := 706463, hp := Block56576.hp706463, r := 132365, t := 236522, hrt := by decide, hc1 := Block56576.hc1706463, hpExp := Block56576.hpExp706463, ht := by decide },
  { original := ⟨56824, by norm_num⟩, p := 706463, hp := Block56576.hp706463, r := 275183, t := 198896, hrt := by decide, hc1 := Block56576.hc1706463, hpExp := Block56576.hpExp706463, ht := by decide },
  { original := ⟨56825, by norm_num⟩, p := 706463, hp := Block56576.hp706463, r := 354275, t := 271045, hrt := by decide, hc1 := Block56576.hc1706463, hpExp := Block56576.hpExp706463, ht := by decide },
  { original := ⟨56826, by norm_num⟩, p := 706481, hp := Block56576.hp706481, r := 101917, t := 116163, hrt := by decide, hc1 := Block56576.hc1706481, hpExp := Block56576.hpExp706481, ht := by decide },
  { original := ⟨56827, by norm_num⟩, p := 706481, hp := Block56576.hp706481, r := 148453, t := 616437, hrt := by decide, hc1 := Block56576.hc1706481, hpExp := Block56576.hpExp706481, ht := by decide },
  { original := ⟨56828, by norm_num⟩, p := 706481, hp := Block56576.hp706481, r := 701128, t := 680362, hrt := by decide, hc1 := Block56576.hc1706481, hpExp := Block56576.hpExp706481, ht := by decide },
  { original := ⟨56829, by norm_num⟩, p := 706487, hp := Block56576.hp706487, r := 440484, t := 364918, hrt := by decide, hc1 := Block56576.hc1706487, hpExp := Block56576.hpExp706487, ht := by decide },
  { original := ⟨56830, by norm_num⟩, p := 706499, hp := Block56576.hp706499, r := 117155, t := 31335, hrt := by decide, hc1 := Block56576.hc1706499, hpExp := Block56576.hpExp706499, ht := by decide },
  { original := ⟨56831, by norm_num⟩, p := 706507, hp := Block56576.hp706507, r := 704106, t := 572351, hrt := by decide, hc1 := Block56576.hc1706507, hpExp := Block56576.hpExp706507, ht := by decide },
  { original := ⟨56832, by norm_num⟩, p := 706547, hp := Block56576.hp706547, r := 5032, t := 347398, hrt := by decide, hc1 := Block56576.hc1706547, hpExp := Block56576.hpExp706547, ht := by decide },
  { original := ⟨56833, by norm_num⟩, p := 706547, hp := Block56576.hp706547, r := 81103, t := 567401, hrt := by decide, hc1 := Block56576.hc1706547, hpExp := Block56576.hpExp706547, ht := by decide },
  { original := ⟨56834, by norm_num⟩, p := 706547, hp := Block56576.hp706547, r := 232789, t := 498295, hrt := by decide, hc1 := Block56576.hc1706547, hpExp := Block56576.hpExp706547, ht := by decide },
  { original := ⟨56835, by norm_num⟩, p := 706561, hp := Block56576.hp706561, r := 584877, t := 120257, hrt := by decide, hc1 := Block56576.hc1706561, hpExp := Block56576.hpExp706561, ht := by decide },
  { original := ⟨56836, by norm_num⟩, p := 706603, hp := Block56576.hp706603, r := 197134, t := 321513, hrt := by decide, hc1 := Block56576.hc1706603, hpExp := Block56576.hpExp706603, ht := by decide },
  { original := ⟨56837, by norm_num⟩, p := 706603, hp := Block56576.hp706603, r := 469061, t := 669962, hrt := by decide, hc1 := Block56576.hc1706603, hpExp := Block56576.hpExp706603, ht := by decide },
  { original := ⟨56838, by norm_num⟩, p := 706603, hp := Block56576.hp706603, r := 635352, t := 421731, hrt := by decide, hc1 := Block56576.hc1706603, hpExp := Block56576.hpExp706603, ht := by decide },
  { original := ⟨56839, by norm_num⟩, p := 706613, hp := Block56576.hp706613, r := 35420, t := 453402, hrt := by decide, hc1 := Block56576.hc1706613, hpExp := Block56576.hpExp706613, ht := by decide },
  { original := ⟨56840, by norm_num⟩, p := 706613, hp := Block56576.hp706613, r := 119397, t := 76343, hrt := by decide, hc1 := Block56576.hc1706613, hpExp := Block56576.hpExp706613, ht := by decide },
  { original := ⟨56841, by norm_num⟩, p := 706613, hp := Block56576.hp706613, r := 450895, t := 176868, hrt := by decide, hc1 := Block56576.hc1706613, hpExp := Block56576.hpExp706613, ht := by decide },
  { original := ⟨56842, by norm_num⟩, p := 706621, hp := Block56576.hp706621, r := 585524, t := 230471, hrt := by decide, hc1 := Block56576.hc1706621, hpExp := Block56576.hpExp706621, ht := by decide },
  { original := ⟨56843, by norm_num⟩, p := 706631, hp := Block56576.hp706631, r := 18211, t := 83219, hrt := by decide, hc1 := Block56576.hc1706631, hpExp := Block56576.hpExp706631, ht := by decide },
  { original := ⟨56844, by norm_num⟩, p := 706631, hp := Block56576.hp706631, r := 111640, t := 694577, hrt := by decide, hc1 := Block56576.hc1706631, hpExp := Block56576.hpExp706631, ht := by decide },
  { original := ⟨56845, by norm_num⟩, p := 706631, hp := Block56576.hp706631, r := 383021, t := 635466, hrt := by decide, hc1 := Block56576.hc1706631, hpExp := Block56576.hpExp706631, ht := by decide },
  { original := ⟨56846, by norm_num⟩, p := 706633, hp := Block56576.hp706633, r := 83708, t := 267863, hrt := by decide, hc1 := Block56576.hc1706633, hpExp := Block56576.hpExp706633, ht := by decide },
  { original := ⟨56847, by norm_num⟩, p := 706661, hp := Block56576.hp706661, r := 334291, t := 529749, hrt := by decide, hc1 := Block56576.hc1706661, hpExp := Block56576.hpExp706661, ht := by decide },
  { original := ⟨56848, by norm_num⟩, p := 706669, hp := Block56576.hp706669, r := 177291, t := 366764, hrt := by decide, hc1 := Block56576.hc1706669, hpExp := Block56576.hpExp706669, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime56576 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert56576 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert56576_original : CertSeq 56576 cert56576 := by intro i; fin_cases i <;> rfl

theorem cert56576_rawRoot (i : Fin 256) : rawEval (cert56576 i).p (cert56576 i).r = 0 := by
  exact cert_rawRoot (cert56576 i)

@[simp] theorem prime56576_absNorm (i : Fin 256) :
    (prime56576 i).asIdeal.absNorm = (cert56576 i).p := by
  simp [prime56576]

@[simp] theorem prime56576_inertiaDeg (i : Fin 256) :
    (prime56576 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime56576]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert56576_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert56576_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime56576_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime56576_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
