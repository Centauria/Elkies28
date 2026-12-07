import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block28928
theorem hp337301 : Nat.Prime 337301 := by norm_num
theorem hc1337301 : (K28Cubic.c1 : ZMod 337301) ≠ 0 := by decide
theorem hpExp337301 : ¬ 337301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 337301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp337339 : Nat.Prime 337339 := by norm_num
theorem hc1337339 : (K28Cubic.c1 : ZMod 337339) ≠ 0 := by decide
theorem hpExp337339 : ¬ 337339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 337339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp337349 : Nat.Prime 337349 := by norm_num
theorem hc1337349 : (K28Cubic.c1 : ZMod 337349) ≠ 0 := by decide
theorem hpExp337349 : ¬ 337349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 337349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp337361 : Nat.Prime 337361 := by norm_num
theorem hc1337361 : (K28Cubic.c1 : ZMod 337361) ≠ 0 := by decide
theorem hpExp337361 : ¬ 337361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 337361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp337367 : Nat.Prime 337367 := by norm_num
theorem hc1337367 : (K28Cubic.c1 : ZMod 337367) ≠ 0 := by decide
theorem hpExp337367 : ¬ 337367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 337367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp337397 : Nat.Prime 337397 := by norm_num
theorem hc1337397 : (K28Cubic.c1 : ZMod 337397) ≠ 0 := by decide
theorem hpExp337397 : ¬ 337397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 337397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp337427 : Nat.Prime 337427 := by norm_num
theorem hc1337427 : (K28Cubic.c1 : ZMod 337427) ≠ 0 := by decide
theorem hpExp337427 : ¬ 337427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 337427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp337457 : Nat.Prime 337457 := by norm_num
theorem hc1337457 : (K28Cubic.c1 : ZMod 337457) ≠ 0 := by decide
theorem hpExp337457 : ¬ 337457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 337457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp337487 : Nat.Prime 337487 := by norm_num
theorem hc1337487 : (K28Cubic.c1 : ZMod 337487) ≠ 0 := by decide
theorem hpExp337487 : ¬ 337487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 337487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp337489 : Nat.Prime 337489 := by norm_num
theorem hc1337489 : (K28Cubic.c1 : ZMod 337489) ≠ 0 := by decide
theorem hpExp337489 : ¬ 337489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 337489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp337511 : Nat.Prime 337511 := by norm_num
theorem hc1337511 : (K28Cubic.c1 : ZMod 337511) ≠ 0 := by decide
theorem hpExp337511 : ¬ 337511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 337511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp337537 : Nat.Prime 337537 := by norm_num
theorem hc1337537 : (K28Cubic.c1 : ZMod 337537) ≠ 0 := by decide
theorem hpExp337537 : ¬ 337537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 337537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp337541 : Nat.Prime 337541 := by norm_num
theorem hc1337541 : (K28Cubic.c1 : ZMod 337541) ≠ 0 := by decide
theorem hpExp337541 : ¬ 337541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 337541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp337543 : Nat.Prime 337543 := by norm_num
theorem hc1337543 : (K28Cubic.c1 : ZMod 337543) ≠ 0 := by decide
theorem hpExp337543 : ¬ 337543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 337543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp337583 : Nat.Prime 337583 := by norm_num
theorem hc1337583 : (K28Cubic.c1 : ZMod 337583) ≠ 0 := by decide
theorem hpExp337583 : ¬ 337583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 337583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp337607 : Nat.Prime 337607 := by norm_num
theorem hc1337607 : (K28Cubic.c1 : ZMod 337607) ≠ 0 := by decide
theorem hpExp337607 : ¬ 337607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 337607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp337609 : Nat.Prime 337609 := by norm_num
theorem hc1337609 : (K28Cubic.c1 : ZMod 337609) ≠ 0 := by decide
theorem hpExp337609 : ¬ 337609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 337609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp337651 : Nat.Prime 337651 := by norm_num
theorem hc1337651 : (K28Cubic.c1 : ZMod 337651) ≠ 0 := by decide
theorem hpExp337651 : ¬ 337651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 337651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp337669 : Nat.Prime 337669 := by norm_num
theorem hc1337669 : (K28Cubic.c1 : ZMod 337669) ≠ 0 := by decide
theorem hpExp337669 : ¬ 337669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 337669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp337681 : Nat.Prime 337681 := by norm_num
theorem hc1337681 : (K28Cubic.c1 : ZMod 337681) ≠ 0 := by decide
theorem hpExp337681 : ¬ 337681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 337681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp337691 : Nat.Prime 337691 := by norm_num
theorem hc1337691 : (K28Cubic.c1 : ZMod 337691) ≠ 0 := by decide
theorem hpExp337691 : ¬ 337691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 337691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp337697 : Nat.Prime 337697 := by norm_num
theorem hc1337697 : (K28Cubic.c1 : ZMod 337697) ≠ 0 := by decide
theorem hpExp337697 : ¬ 337697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 337697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp337721 : Nat.Prime 337721 := by norm_num
theorem hc1337721 : (K28Cubic.c1 : ZMod 337721) ≠ 0 := by decide
theorem hpExp337721 : ¬ 337721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 337721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp337741 : Nat.Prime 337741 := by norm_num
theorem hc1337741 : (K28Cubic.c1 : ZMod 337741) ≠ 0 := by decide
theorem hpExp337741 : ¬ 337741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 337741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp337751 : Nat.Prime 337751 := by norm_num
theorem hc1337751 : (K28Cubic.c1 : ZMod 337751) ≠ 0 := by decide
theorem hpExp337751 : ¬ 337751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 337751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp337759 : Nat.Prime 337759 := by norm_num
theorem hc1337759 : (K28Cubic.c1 : ZMod 337759) ≠ 0 := by decide
theorem hpExp337759 : ¬ 337759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 337759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp337817 : Nat.Prime 337817 := by norm_num
theorem hc1337817 : (K28Cubic.c1 : ZMod 337817) ≠ 0 := by decide
theorem hpExp337817 : ¬ 337817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 337817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp337853 : Nat.Prime 337853 := by norm_num
theorem hc1337853 : (K28Cubic.c1 : ZMod 337853) ≠ 0 := by decide
theorem hpExp337853 : ¬ 337853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 337853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp337859 : Nat.Prime 337859 := by norm_num
theorem hc1337859 : (K28Cubic.c1 : ZMod 337859) ≠ 0 := by decide
theorem hpExp337859 : ¬ 337859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 337859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp337873 : Nat.Prime 337873 := by norm_num
theorem hc1337873 : (K28Cubic.c1 : ZMod 337873) ≠ 0 := by decide
theorem hpExp337873 : ¬ 337873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 337873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp337903 : Nat.Prime 337903 := by norm_num
theorem hc1337903 : (K28Cubic.c1 : ZMod 337903) ≠ 0 := by decide
theorem hpExp337903 : ¬ 337903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 337903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp337919 : Nat.Prime 337919 := by norm_num
theorem hc1337919 : (K28Cubic.c1 : ZMod 337919) ≠ 0 := by decide
theorem hpExp337919 : ¬ 337919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 337919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp337957 : Nat.Prime 337957 := by norm_num
theorem hc1337957 : (K28Cubic.c1 : ZMod 337957) ≠ 0 := by decide
theorem hpExp337957 : ¬ 337957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 337957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp337969 : Nat.Prime 337969 := by norm_num
theorem hc1337969 : (K28Cubic.c1 : ZMod 337969) ≠ 0 := by decide
theorem hpExp337969 : ¬ 337969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 337969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp337999 : Nat.Prime 337999 := by norm_num
theorem hc1337999 : (K28Cubic.c1 : ZMod 337999) ≠ 0 := by decide
theorem hpExp337999 : ¬ 337999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 337999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp338027 : Nat.Prime 338027 := by norm_num
theorem hc1338027 : (K28Cubic.c1 : ZMod 338027) ≠ 0 := by decide
theorem hpExp338027 : ¬ 338027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 338027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp338033 : Nat.Prime 338033 := by norm_num
theorem hc1338033 : (K28Cubic.c1 : ZMod 338033) ≠ 0 := by decide
theorem hpExp338033 : ¬ 338033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 338033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp338119 : Nat.Prime 338119 := by norm_num
theorem hc1338119 : (K28Cubic.c1 : ZMod 338119) ≠ 0 := by decide
theorem hpExp338119 : ¬ 338119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 338119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp338137 : Nat.Prime 338137 := by norm_num
theorem hc1338137 : (K28Cubic.c1 : ZMod 338137) ≠ 0 := by decide
theorem hpExp338137 : ¬ 338137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 338137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp338141 : Nat.Prime 338141 := by norm_num
theorem hc1338141 : (K28Cubic.c1 : ZMod 338141) ≠ 0 := by decide
theorem hpExp338141 : ¬ 338141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 338141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp338153 : Nat.Prime 338153 := by norm_num
theorem hc1338153 : (K28Cubic.c1 : ZMod 338153) ≠ 0 := by decide
theorem hpExp338153 : ¬ 338153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 338153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp338159 : Nat.Prime 338159 := by norm_num
theorem hc1338159 : (K28Cubic.c1 : ZMod 338159) ≠ 0 := by decide
theorem hpExp338159 : ¬ 338159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 338159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp338167 : Nat.Prime 338167 := by norm_num
theorem hc1338167 : (K28Cubic.c1 : ZMod 338167) ≠ 0 := by decide
theorem hpExp338167 : ¬ 338167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 338167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp338171 : Nat.Prime 338171 := by norm_num
theorem hc1338171 : (K28Cubic.c1 : ZMod 338171) ≠ 0 := by decide
theorem hpExp338171 : ¬ 338171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 338171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp338183 : Nat.Prime 338183 := by norm_num
theorem hc1338183 : (K28Cubic.c1 : ZMod 338183) ≠ 0 := by decide
theorem hpExp338183 : ¬ 338183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 338183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp338203 : Nat.Prime 338203 := by norm_num
theorem hc1338203 : (K28Cubic.c1 : ZMod 338203) ≠ 0 := by decide
theorem hpExp338203 : ¬ 338203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 338203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp338207 : Nat.Prime 338207 := by norm_num
theorem hc1338207 : (K28Cubic.c1 : ZMod 338207) ≠ 0 := by decide
theorem hpExp338207 : ¬ 338207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 338207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp338213 : Nat.Prime 338213 := by norm_num
theorem hc1338213 : (K28Cubic.c1 : ZMod 338213) ≠ 0 := by decide
theorem hpExp338213 : ¬ 338213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 338213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp338231 : Nat.Prime 338231 := by norm_num
theorem hc1338231 : (K28Cubic.c1 : ZMod 338231) ≠ 0 := by decide
theorem hpExp338231 : ¬ 338231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 338231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp338237 : Nat.Prime 338237 := by norm_num
theorem hc1338237 : (K28Cubic.c1 : ZMod 338237) ≠ 0 := by decide
theorem hpExp338237 : ¬ 338237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 338237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp338251 : Nat.Prime 338251 := by norm_num
theorem hc1338251 : (K28Cubic.c1 : ZMod 338251) ≠ 0 := by decide
theorem hpExp338251 : ¬ 338251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 338251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp338263 : Nat.Prime 338263 := by norm_num
theorem hc1338263 : (K28Cubic.c1 : ZMod 338263) ≠ 0 := by decide
theorem hpExp338263 : ¬ 338263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 338263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp338269 : Nat.Prime 338269 := by norm_num
theorem hc1338269 : (K28Cubic.c1 : ZMod 338269) ≠ 0 := by decide
theorem hpExp338269 : ¬ 338269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 338269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp338293 : Nat.Prime 338293 := by norm_num
theorem hc1338293 : (K28Cubic.c1 : ZMod 338293) ≠ 0 := by decide
theorem hpExp338293 : ¬ 338293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 338293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp338297 : Nat.Prime 338297 := by norm_num
theorem hc1338297 : (K28Cubic.c1 : ZMod 338297) ≠ 0 := by decide
theorem hpExp338297 : ¬ 338297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 338297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp338309 : Nat.Prime 338309 := by norm_num
theorem hc1338309 : (K28Cubic.c1 : ZMod 338309) ≠ 0 := by decide
theorem hpExp338309 : ¬ 338309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 338309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp338321 : Nat.Prime 338321 := by norm_num
theorem hc1338321 : (K28Cubic.c1 : ZMod 338321) ≠ 0 := by decide
theorem hpExp338321 : ¬ 338321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 338321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp338323 : Nat.Prime 338323 := by norm_num
theorem hc1338323 : (K28Cubic.c1 : ZMod 338323) ≠ 0 := by decide
theorem hpExp338323 : ¬ 338323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 338323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp338383 : Nat.Prime 338383 := by norm_num
theorem hc1338383 : (K28Cubic.c1 : ZMod 338383) ≠ 0 := by decide
theorem hpExp338383 : ¬ 338383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 338383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp338389 : Nat.Prime 338389 := by norm_num
theorem hc1338389 : (K28Cubic.c1 : ZMod 338389) ≠ 0 := by decide
theorem hpExp338389 : ¬ 338389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 338389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp338407 : Nat.Prime 338407 := by norm_num
theorem hc1338407 : (K28Cubic.c1 : ZMod 338407) ≠ 0 := by decide
theorem hpExp338407 : ¬ 338407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 338407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp338413 : Nat.Prime 338413 := by norm_num
theorem hc1338413 : (K28Cubic.c1 : ZMod 338413) ≠ 0 := by decide
theorem hpExp338413 : ¬ 338413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 338413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp338423 : Nat.Prime 338423 := by norm_num
theorem hc1338423 : (K28Cubic.c1 : ZMod 338423) ≠ 0 := by decide
theorem hpExp338423 : ¬ 338423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 338423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp338431 : Nat.Prime 338431 := by norm_num
theorem hc1338431 : (K28Cubic.c1 : ZMod 338431) ≠ 0 := by decide
theorem hpExp338431 : ¬ 338431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 338431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp338449 : Nat.Prime 338449 := by norm_num
theorem hc1338449 : (K28Cubic.c1 : ZMod 338449) ≠ 0 := by decide
theorem hpExp338449 : ¬ 338449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 338449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp338461 : Nat.Prime 338461 := by norm_num
theorem hc1338461 : (K28Cubic.c1 : ZMod 338461) ≠ 0 := by decide
theorem hpExp338461 : ¬ 338461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 338461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp338473 : Nat.Prime 338473 := by norm_num
theorem hc1338473 : (K28Cubic.c1 : ZMod 338473) ≠ 0 := by decide
theorem hpExp338473 : ¬ 338473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 338473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp338477 : Nat.Prime 338477 := by norm_num
theorem hc1338477 : (K28Cubic.c1 : ZMod 338477) ≠ 0 := by decide
theorem hpExp338477 : ¬ 338477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 338477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp338497 : Nat.Prime 338497 := by norm_num
theorem hc1338497 : (K28Cubic.c1 : ZMod 338497) ≠ 0 := by decide
theorem hpExp338497 : ¬ 338497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 338497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp338543 : Nat.Prime 338543 := by norm_num
theorem hc1338543 : (K28Cubic.c1 : ZMod 338543) ≠ 0 := by decide
theorem hpExp338543 : ¬ 338543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 338543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp338563 : Nat.Prime 338563 := by norm_num
theorem hc1338563 : (K28Cubic.c1 : ZMod 338563) ≠ 0 := by decide
theorem hpExp338563 : ¬ 338563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 338563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp338567 : Nat.Prime 338567 := by norm_num
theorem hc1338567 : (K28Cubic.c1 : ZMod 338567) ≠ 0 := by decide
theorem hpExp338567 : ¬ 338567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 338567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp338573 : Nat.Prime 338573 := by norm_num
theorem hc1338573 : (K28Cubic.c1 : ZMod 338573) ≠ 0 := by decide
theorem hpExp338573 : ¬ 338573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 338573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp338579 : Nat.Prime 338579 := by norm_num
theorem hc1338579 : (K28Cubic.c1 : ZMod 338579) ≠ 0 := by decide
theorem hpExp338579 : ¬ 338579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 338579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp338581 : Nat.Prime 338581 := by norm_num
theorem hc1338581 : (K28Cubic.c1 : ZMod 338581) ≠ 0 := by decide
theorem hpExp338581 : ¬ 338581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 338581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp338659 : Nat.Prime 338659 := by norm_num
theorem hc1338659 : (K28Cubic.c1 : ZMod 338659) ≠ 0 := by decide
theorem hpExp338659 : ¬ 338659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 338659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp338669 : Nat.Prime 338669 := by norm_num
theorem hc1338669 : (K28Cubic.c1 : ZMod 338669) ≠ 0 := by decide
theorem hpExp338669 : ¬ 338669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 338669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp338687 : Nat.Prime 338687 := by norm_num
theorem hc1338687 : (K28Cubic.c1 : ZMod 338687) ≠ 0 := by decide
theorem hpExp338687 : ¬ 338687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 338687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp338707 : Nat.Prime 338707 := by norm_num
theorem hc1338707 : (K28Cubic.c1 : ZMod 338707) ≠ 0 := by decide
theorem hpExp338707 : ¬ 338707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 338707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp338753 : Nat.Prime 338753 := by norm_num
theorem hc1338753 : (K28Cubic.c1 : ZMod 338753) ≠ 0 := by decide
theorem hpExp338753 : ¬ 338753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 338753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp338761 : Nat.Prime 338761 := by norm_num
theorem hc1338761 : (K28Cubic.c1 : ZMod 338761) ≠ 0 := by decide
theorem hpExp338761 : ¬ 338761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 338761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp338773 : Nat.Prime 338773 := by norm_num
theorem hc1338773 : (K28Cubic.c1 : ZMod 338773) ≠ 0 := by decide
theorem hpExp338773 : ¬ 338773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 338773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp338791 : Nat.Prime 338791 := by norm_num
theorem hc1338791 : (K28Cubic.c1 : ZMod 338791) ≠ 0 := by decide
theorem hpExp338791 : ¬ 338791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 338791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp338803 : Nat.Prime 338803 := by norm_num
theorem hc1338803 : (K28Cubic.c1 : ZMod 338803) ≠ 0 := by decide
theorem hpExp338803 : ¬ 338803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 338803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp338839 : Nat.Prime 338839 := by norm_num
theorem hc1338839 : (K28Cubic.c1 : ZMod 338839) ≠ 0 := by decide
theorem hpExp338839 : ¬ 338839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 338839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp338851 : Nat.Prime 338851 := by norm_num
theorem hc1338851 : (K28Cubic.c1 : ZMod 338851) ≠ 0 := by decide
theorem hpExp338851 : ¬ 338851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 338851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp338857 : Nat.Prime 338857 := by norm_num
theorem hc1338857 : (K28Cubic.c1 : ZMod 338857) ≠ 0 := by decide
theorem hpExp338857 : ¬ 338857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 338857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp338867 : Nat.Prime 338867 := by norm_num
theorem hc1338867 : (K28Cubic.c1 : ZMod 338867) ≠ 0 := by decide
theorem hpExp338867 : ¬ 338867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 338867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp338927 : Nat.Prime 338927 := by norm_num
theorem hc1338927 : (K28Cubic.c1 : ZMod 338927) ≠ 0 := by decide
theorem hpExp338927 : ¬ 338927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 338927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp338993 : Nat.Prime 338993 := by norm_num
theorem hc1338993 : (K28Cubic.c1 : ZMod 338993) ≠ 0 := by decide
theorem hpExp338993 : ¬ 338993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 338993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp339023 : Nat.Prime 339023 := by norm_num
theorem hc1339023 : (K28Cubic.c1 : ZMod 339023) ≠ 0 := by decide
theorem hpExp339023 : ¬ 339023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 339023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp339067 : Nat.Prime 339067 := by norm_num
theorem hc1339067 : (K28Cubic.c1 : ZMod 339067) ≠ 0 := by decide
theorem hpExp339067 : ¬ 339067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 339067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp339071 : Nat.Prime 339071 := by norm_num
theorem hc1339071 : (K28Cubic.c1 : ZMod 339071) ≠ 0 := by decide
theorem hpExp339071 : ¬ 339071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 339071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp339103 : Nat.Prime 339103 := by norm_num
theorem hc1339103 : (K28Cubic.c1 : ZMod 339103) ≠ 0 := by decide
theorem hpExp339103 : ¬ 339103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 339103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp339121 : Nat.Prime 339121 := by norm_num
theorem hc1339121 : (K28Cubic.c1 : ZMod 339121) ≠ 0 := by decide
theorem hpExp339121 : ¬ 339121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 339121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp339127 : Nat.Prime 339127 := by norm_num
theorem hc1339127 : (K28Cubic.c1 : ZMod 339127) ≠ 0 := by decide
theorem hpExp339127 : ¬ 339127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 339127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp339137 : Nat.Prime 339137 := by norm_num
theorem hc1339137 : (K28Cubic.c1 : ZMod 339137) ≠ 0 := by decide
theorem hpExp339137 : ¬ 339137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 339137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp339151 : Nat.Prime 339151 := by norm_num
theorem hc1339151 : (K28Cubic.c1 : ZMod 339151) ≠ 0 := by decide
theorem hpExp339151 : ¬ 339151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 339151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp339173 : Nat.Prime 339173 := by norm_num
theorem hc1339173 : (K28Cubic.c1 : ZMod 339173) ≠ 0 := by decide
theorem hpExp339173 : ¬ 339173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 339173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp339187 : Nat.Prime 339187 := by norm_num
theorem hc1339187 : (K28Cubic.c1 : ZMod 339187) ≠ 0 := by decide
theorem hpExp339187 : ¬ 339187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 339187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp339211 : Nat.Prime 339211 := by norm_num
theorem hc1339211 : (K28Cubic.c1 : ZMod 339211) ≠ 0 := by decide
theorem hpExp339211 : ¬ 339211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 339211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp339223 : Nat.Prime 339223 := by norm_num
theorem hc1339223 : (K28Cubic.c1 : ZMod 339223) ≠ 0 := by decide
theorem hpExp339223 : ¬ 339223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 339223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp339239 : Nat.Prime 339239 := by norm_num
theorem hc1339239 : (K28Cubic.c1 : ZMod 339239) ≠ 0 := by decide
theorem hpExp339239 : ¬ 339239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 339239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp339247 : Nat.Prime 339247 := by norm_num
theorem hc1339247 : (K28Cubic.c1 : ZMod 339247) ≠ 0 := by decide
theorem hpExp339247 : ¬ 339247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 339247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp339263 : Nat.Prime 339263 := by norm_num
theorem hc1339263 : (K28Cubic.c1 : ZMod 339263) ≠ 0 := by decide
theorem hpExp339263 : ¬ 339263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 339263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp339289 : Nat.Prime 339289 := by norm_num
theorem hc1339289 : (K28Cubic.c1 : ZMod 339289) ≠ 0 := by decide
theorem hpExp339289 : ¬ 339289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 339289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp339323 : Nat.Prime 339323 := by norm_num
theorem hc1339323 : (K28Cubic.c1 : ZMod 339323) ≠ 0 := by decide
theorem hpExp339323 : ¬ 339323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 339323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp339331 : Nat.Prime 339331 := by norm_num
theorem hc1339331 : (K28Cubic.c1 : ZMod 339331) ≠ 0 := by decide
theorem hpExp339331 : ¬ 339331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 339331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp339341 : Nat.Prime 339341 := by norm_num
theorem hc1339341 : (K28Cubic.c1 : ZMod 339341) ≠ 0 := by decide
theorem hpExp339341 : ¬ 339341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 339341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp339373 : Nat.Prime 339373 := by norm_num
theorem hc1339373 : (K28Cubic.c1 : ZMod 339373) ≠ 0 := by decide
theorem hpExp339373 : ¬ 339373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 339373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp339433 : Nat.Prime 339433 := by norm_num
theorem hc1339433 : (K28Cubic.c1 : ZMod 339433) ≠ 0 := by decide
theorem hpExp339433 : ¬ 339433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 339433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp339467 : Nat.Prime 339467 := by norm_num
theorem hc1339467 : (K28Cubic.c1 : ZMod 339467) ≠ 0 := by decide
theorem hpExp339467 : ¬ 339467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 339467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp339491 : Nat.Prime 339491 := by norm_num
theorem hc1339491 : (K28Cubic.c1 : ZMod 339491) ≠ 0 := by decide
theorem hpExp339491 : ¬ 339491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 339491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp339517 : Nat.Prime 339517 := by norm_num
theorem hc1339517 : (K28Cubic.c1 : ZMod 339517) ≠ 0 := by decide
theorem hpExp339517 : ¬ 339517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 339517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp339527 : Nat.Prime 339527 := by norm_num
theorem hc1339527 : (K28Cubic.c1 : ZMod 339527) ≠ 0 := by decide
theorem hpExp339527 : ¬ 339527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 339527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp339557 : Nat.Prime 339557 := by norm_num
theorem hc1339557 : (K28Cubic.c1 : ZMod 339557) ≠ 0 := by decide
theorem hpExp339557 : ¬ 339557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 339557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp339583 : Nat.Prime 339583 := by norm_num
theorem hc1339583 : (K28Cubic.c1 : ZMod 339583) ≠ 0 := by decide
theorem hpExp339583 : ¬ 339583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 339583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp339617 : Nat.Prime 339617 := by norm_num
theorem hc1339617 : (K28Cubic.c1 : ZMod 339617) ≠ 0 := by decide
theorem hpExp339617 : ¬ 339617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 339617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp339649 : Nat.Prime 339649 := by norm_num
theorem hc1339649 : (K28Cubic.c1 : ZMod 339649) ≠ 0 := by decide
theorem hpExp339649 : ¬ 339649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 339649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp339653 : Nat.Prime 339653 := by norm_num
theorem hc1339653 : (K28Cubic.c1 : ZMod 339653) ≠ 0 := by decide
theorem hpExp339653 : ¬ 339653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 339653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp339671 : Nat.Prime 339671 := by norm_num
theorem hc1339671 : (K28Cubic.c1 : ZMod 339671) ≠ 0 := by decide
theorem hpExp339671 : ¬ 339671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 339671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp339673 : Nat.Prime 339673 := by norm_num
theorem hc1339673 : (K28Cubic.c1 : ZMod 339673) ≠ 0 := by decide
theorem hpExp339673 : ¬ 339673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 339673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp339679 : Nat.Prime 339679 := by norm_num
theorem hc1339679 : (K28Cubic.c1 : ZMod 339679) ≠ 0 := by decide
theorem hpExp339679 : ¬ 339679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 339679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp339749 : Nat.Prime 339749 := by norm_num
theorem hc1339749 : (K28Cubic.c1 : ZMod 339749) ≠ 0 := by decide
theorem hpExp339749 : ¬ 339749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 339749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp339751 : Nat.Prime 339751 := by norm_num
theorem hc1339751 : (K28Cubic.c1 : ZMod 339751) ≠ 0 := by decide
theorem hpExp339751 : ¬ 339751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 339751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp339761 : Nat.Prime 339761 := by norm_num
theorem hc1339761 : (K28Cubic.c1 : ZMod 339761) ≠ 0 := by decide
theorem hpExp339761 : ¬ 339761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 339761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp339769 : Nat.Prime 339769 := by norm_num
theorem hc1339769 : (K28Cubic.c1 : ZMod 339769) ≠ 0 := by decide
theorem hpExp339769 : ¬ 339769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 339769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp339799 : Nat.Prime 339799 := by norm_num
theorem hc1339799 : (K28Cubic.c1 : ZMod 339799) ≠ 0 := by decide
theorem hpExp339799 : ¬ 339799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 339799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp339811 : Nat.Prime 339811 := by norm_num
theorem hc1339811 : (K28Cubic.c1 : ZMod 339811) ≠ 0 := by decide
theorem hpExp339811 : ¬ 339811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 339811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp339817 : Nat.Prime 339817 := by norm_num
theorem hc1339817 : (K28Cubic.c1 : ZMod 339817) ≠ 0 := by decide
theorem hpExp339817 : ¬ 339817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 339817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp339821 : Nat.Prime 339821 := by norm_num
theorem hc1339821 : (K28Cubic.c1 : ZMod 339821) ≠ 0 := by decide
theorem hpExp339821 : ¬ 339821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 339821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp339827 : Nat.Prime 339827 := by norm_num
theorem hc1339827 : (K28Cubic.c1 : ZMod 339827) ≠ 0 := by decide
theorem hpExp339827 : ¬ 339827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 339827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp339839 : Nat.Prime 339839 := by norm_num
theorem hc1339839 : (K28Cubic.c1 : ZMod 339839) ≠ 0 := by decide
theorem hpExp339839 : ¬ 339839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 339839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp339841 : Nat.Prime 339841 := by norm_num
theorem hc1339841 : (K28Cubic.c1 : ZMod 339841) ≠ 0 := by decide
theorem hpExp339841 : ¬ 339841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 339841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp339887 : Nat.Prime 339887 := by norm_num
theorem hc1339887 : (K28Cubic.c1 : ZMod 339887) ≠ 0 := by decide
theorem hpExp339887 : ¬ 339887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 339887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp339907 : Nat.Prime 339907 := by norm_num
theorem hc1339907 : (K28Cubic.c1 : ZMod 339907) ≠ 0 := by decide
theorem hpExp339907 : ¬ 339907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 339907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp339959 : Nat.Prime 339959 := by norm_num
theorem hc1339959 : (K28Cubic.c1 : ZMod 339959) ≠ 0 := by decide
theorem hpExp339959 : ¬ 339959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 339959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp339991 : Nat.Prime 339991 := by norm_num
theorem hc1339991 : (K28Cubic.c1 : ZMod 339991) ≠ 0 := by decide
theorem hpExp339991 : ¬ 339991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 339991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp340007 : Nat.Prime 340007 := by norm_num
theorem hc1340007 : (K28Cubic.c1 : ZMod 340007) ≠ 0 := by decide
theorem hpExp340007 : ¬ 340007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 340007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp340031 : Nat.Prime 340031 := by norm_num
theorem hc1340031 : (K28Cubic.c1 : ZMod 340031) ≠ 0 := by decide
theorem hpExp340031 : ¬ 340031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 340031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp340037 : Nat.Prime 340037 := by norm_num
theorem hc1340037 : (K28Cubic.c1 : ZMod 340037) ≠ 0 := by decide
theorem hpExp340037 : ¬ 340037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 340037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp340049 : Nat.Prime 340049 := by norm_num
theorem hc1340049 : (K28Cubic.c1 : ZMod 340049) ≠ 0 := by decide
theorem hpExp340049 : ¬ 340049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 340049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp340057 : Nat.Prime 340057 := by norm_num
theorem hc1340057 : (K28Cubic.c1 : ZMod 340057) ≠ 0 := by decide
theorem hpExp340057 : ¬ 340057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 340057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp340061 : Nat.Prime 340061 := by norm_num
theorem hc1340061 : (K28Cubic.c1 : ZMod 340061) ≠ 0 := by decide
theorem hpExp340061 : ¬ 340061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 340061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp340103 : Nat.Prime 340103 := by norm_num
theorem hc1340103 : (K28Cubic.c1 : ZMod 340103) ≠ 0 := by decide
theorem hpExp340103 : ¬ 340103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 340103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp340111 : Nat.Prime 340111 := by norm_num
theorem hc1340111 : (K28Cubic.c1 : ZMod 340111) ≠ 0 := by decide
theorem hpExp340111 : ¬ 340111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 340111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp340129 : Nat.Prime 340129 := by norm_num
theorem hc1340129 : (K28Cubic.c1 : ZMod 340129) ≠ 0 := by decide
theorem hpExp340129 : ¬ 340129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 340129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp340183 : Nat.Prime 340183 := by norm_num
theorem hc1340183 : (K28Cubic.c1 : ZMod 340183) ≠ 0 := by decide
theorem hpExp340183 : ¬ 340183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 340183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp340261 : Nat.Prime 340261 := by norm_num
theorem hc1340261 : (K28Cubic.c1 : ZMod 340261) ≠ 0 := by decide
theorem hpExp340261 : ¬ 340261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 340261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp340267 : Nat.Prime 340267 := by norm_num
theorem hc1340267 : (K28Cubic.c1 : ZMod 340267) ≠ 0 := by decide
theorem hpExp340267 : ¬ 340267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 340267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp340297 : Nat.Prime 340297 := by norm_num
theorem hc1340297 : (K28Cubic.c1 : ZMod 340297) ≠ 0 := by decide
theorem hpExp340297 : ¬ 340297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 340297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp340321 : Nat.Prime 340321 := by norm_num
theorem hc1340321 : (K28Cubic.c1 : ZMod 340321) ≠ 0 := by decide
theorem hpExp340321 : ¬ 340321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 340321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp340337 : Nat.Prime 340337 := by norm_num
theorem hc1340337 : (K28Cubic.c1 : ZMod 340337) ≠ 0 := by decide
theorem hpExp340337 : ¬ 340337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 340337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp340369 : Nat.Prime 340369 := by norm_num
theorem hc1340369 : (K28Cubic.c1 : ZMod 340369) ≠ 0 := by decide
theorem hpExp340369 : ¬ 340369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 340369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp340381 : Nat.Prime 340381 := by norm_num
theorem hc1340381 : (K28Cubic.c1 : ZMod 340381) ≠ 0 := by decide
theorem hpExp340381 : ¬ 340381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 340381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp340387 : Nat.Prime 340387 := by norm_num
theorem hc1340387 : (K28Cubic.c1 : ZMod 340387) ≠ 0 := by decide
theorem hpExp340387 : ¬ 340387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 340387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp340393 : Nat.Prime 340393 := by norm_num
theorem hc1340393 : (K28Cubic.c1 : ZMod 340393) ≠ 0 := by decide
theorem hpExp340393 : ¬ 340393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 340393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp340409 : Nat.Prime 340409 := by norm_num
theorem hc1340409 : (K28Cubic.c1 : ZMod 340409) ≠ 0 := by decide
theorem hpExp340409 : ¬ 340409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 340409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp340447 : Nat.Prime 340447 := by norm_num
theorem hc1340447 : (K28Cubic.c1 : ZMod 340447) ≠ 0 := by decide
theorem hpExp340447 : ¬ 340447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 340447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp340451 : Nat.Prime 340451 := by norm_num
theorem hc1340451 : (K28Cubic.c1 : ZMod 340451) ≠ 0 := by decide
theorem hpExp340451 : ¬ 340451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 340451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block28928

/-- Raw-root certificates 28928 through 29183; original columns are stored explicitly. -/
def cert28928 : Fin 256 → RootCert := ![
  { original := ⟨28945, by norm_num⟩, p := 337301, hp := Block28928.hp337301, r := 191067, t := 333990, hrt := by decide, hc1 := Block28928.hc1337301, hpExp := Block28928.hpExp337301, ht := by decide },
  { original := ⟨28946, by norm_num⟩, p := 337301, hp := Block28928.hp337301, r := 197881, t := 287759, hrt := by decide, hc1 := Block28928.hc1337301, hpExp := Block28928.hpExp337301, ht := by decide },
  { original := ⟨28947, by norm_num⟩, p := 337301, hp := Block28928.hp337301, r := 258463, t := 52853, hrt := by decide, hc1 := Block28928.hc1337301, hpExp := Block28928.hpExp337301, ht := by decide },
  { original := ⟨28948, by norm_num⟩, p := 337339, hp := Block28928.hp337339, r := 83688, t := 41851, hrt := by decide, hc1 := Block28928.hc1337339, hpExp := Block28928.hpExp337339, ht := by decide },
  { original := ⟨28949, by norm_num⟩, p := 337349, hp := Block28928.hp337349, r := 308084, t := 85519, hrt := by decide, hc1 := Block28928.hc1337349, hpExp := Block28928.hpExp337349, ht := by decide },
  { original := ⟨28950, by norm_num⟩, p := 337349, hp := Block28928.hp337349, r := 321060, t := 230005, hrt := by decide, hc1 := Block28928.hc1337349, hpExp := Block28928.hpExp337349, ht := by decide },
  { original := ⟨28951, by norm_num⟩, p := 337349, hp := Block28928.hp337349, r := 333062, t := 21825, hrt := by decide, hc1 := Block28928.hc1337349, hpExp := Block28928.hpExp337349, ht := by decide },
  { original := ⟨28952, by norm_num⟩, p := 337361, hp := Block28928.hp337361, r := 104833, t := 189069, hrt := by decide, hc1 := Block28928.hc1337361, hpExp := Block28928.hpExp337361, ht := by decide },
  { original := ⟨28953, by norm_num⟩, p := 337361, hp := Block28928.hp337361, r := 179300, t := 195363, hrt := by decide, hc1 := Block28928.hc1337361, hpExp := Block28928.hpExp337361, ht := by decide },
  { original := ⟨28954, by norm_num⟩, p := 337361, hp := Block28928.hp337361, r := 336060, t := 290290, hrt := by decide, hc1 := Block28928.hc1337361, hpExp := Block28928.hpExp337361, ht := by decide },
  { original := ⟨28955, by norm_num⟩, p := 337367, hp := Block28928.hp337367, r := 87632, t := 20794, hrt := by decide, hc1 := Block28928.hc1337367, hpExp := Block28928.hpExp337367, ht := by decide },
  { original := ⟨28956, by norm_num⟩, p := 337367, hp := Block28928.hp337367, r := 193285, t := 128936, hrt := by decide, hc1 := Block28928.hc1337367, hpExp := Block28928.hpExp337367, ht := by decide },
  { original := ⟨28957, by norm_num⟩, p := 337367, hp := Block28928.hp337367, r := 276993, t := 187637, hrt := by decide, hc1 := Block28928.hc1337367, hpExp := Block28928.hpExp337367, ht := by decide },
  { original := ⟨28958, by norm_num⟩, p := 337397, hp := Block28928.hp337397, r := 271708, t := 107909, hrt := by decide, hc1 := Block28928.hc1337397, hpExp := Block28928.hpExp337397, ht := by decide },
  { original := ⟨28959, by norm_num⟩, p := 337427, hp := Block28928.hp337427, r := 206852, t := 312605, hrt := by decide, hc1 := Block28928.hc1337427, hpExp := Block28928.hpExp337427, ht := by decide },
  { original := ⟨28960, by norm_num⟩, p := 337457, hp := Block28928.hp337457, r := 336191, t := 125392, hrt := by decide, hc1 := Block28928.hc1337457, hpExp := Block28928.hpExp337457, ht := by decide },
  { original := ⟨28961, by norm_num⟩, p := 337487, hp := Block28928.hp337487, r := 5704, t := 103968, hrt := by decide, hc1 := Block28928.hc1337487, hpExp := Block28928.hpExp337487, ht := by decide },
  { original := ⟨28962, by norm_num⟩, p := 337489, hp := Block28928.hp337489, r := 20411, t := 182642, hrt := by decide, hc1 := Block28928.hc1337489, hpExp := Block28928.hpExp337489, ht := by decide },
  { original := ⟨28963, by norm_num⟩, p := 337511, hp := Block28928.hp337511, r := 7676, t := 9864, hrt := by decide, hc1 := Block28928.hc1337511, hpExp := Block28928.hpExp337511, ht := by decide },
  { original := ⟨28964, by norm_num⟩, p := 337511, hp := Block28928.hp337511, r := 164364, t := 191679, hrt := by decide, hc1 := Block28928.hc1337511, hpExp := Block28928.hpExp337511, ht := by decide },
  { original := ⟨28965, by norm_num⟩, p := 337511, hp := Block28928.hp337511, r := 324621, t := 135968, hrt := by decide, hc1 := Block28928.hc1337511, hpExp := Block28928.hpExp337511, ht := by decide },
  { original := ⟨28966, by norm_num⟩, p := 337537, hp := Block28928.hp337537, r := 320590, t := 140442, hrt := by decide, hc1 := Block28928.hc1337537, hpExp := Block28928.hpExp337537, ht := by decide },
  { original := ⟨28967, by norm_num⟩, p := 337541, hp := Block28928.hp337541, r := 18206, t := 52208, hrt := by decide, hc1 := Block28928.hc1337541, hpExp := Block28928.hpExp337541, ht := by decide },
  { original := ⟨28968, by norm_num⟩, p := 337541, hp := Block28928.hp337541, r := 33673, t := 274666, hrt := by decide, hc1 := Block28928.hc1337541, hpExp := Block28928.hpExp337541, ht := by decide },
  { original := ⟨28969, by norm_num⟩, p := 337541, hp := Block28928.hp337541, r := 188358, t := 10667, hrt := by decide, hc1 := Block28928.hc1337541, hpExp := Block28928.hpExp337541, ht := by decide },
  { original := ⟨28970, by norm_num⟩, p := 337543, hp := Block28928.hp337543, r := 197246, t := 171407, hrt := by decide, hc1 := Block28928.hc1337543, hpExp := Block28928.hpExp337543, ht := by decide },
  { original := ⟨28971, by norm_num⟩, p := 337583, hp := Block28928.hp337583, r := 181087, t := 182823, hrt := by decide, hc1 := Block28928.hc1337583, hpExp := Block28928.hpExp337583, ht := by decide },
  { original := ⟨28972, by norm_num⟩, p := 337607, hp := Block28928.hp337607, r := 30230, t := 260495, hrt := by decide, hc1 := Block28928.hc1337607, hpExp := Block28928.hpExp337607, ht := by decide },
  { original := ⟨28973, by norm_num⟩, p := 337607, hp := Block28928.hp337607, r := 172818, t := 98038, hrt := by decide, hc1 := Block28928.hc1337607, hpExp := Block28928.hpExp337607, ht := by decide },
  { original := ⟨28974, by norm_num⟩, p := 337607, hp := Block28928.hp337607, r := 311854, t := 316681, hrt := by decide, hc1 := Block28928.hc1337607, hpExp := Block28928.hpExp337607, ht := by decide },
  { original := ⟨28975, by norm_num⟩, p := 337609, hp := Block28928.hp337609, r := 281132, t := 37674, hrt := by decide, hc1 := Block28928.hc1337609, hpExp := Block28928.hpExp337609, ht := by decide },
  { original := ⟨28976, by norm_num⟩, p := 337651, hp := Block28928.hp337651, r := 65389, t := 12076, hrt := by decide, hc1 := Block28928.hc1337651, hpExp := Block28928.hpExp337651, ht := by decide },
  { original := ⟨28977, by norm_num⟩, p := 337651, hp := Block28928.hp337651, r := 81555, t := 108010, hrt := by decide, hc1 := Block28928.hc1337651, hpExp := Block28928.hpExp337651, ht := by decide },
  { original := ⟨28978, by norm_num⟩, p := 337651, hp := Block28928.hp337651, r := 91710, t := 217565, hrt := by decide, hc1 := Block28928.hc1337651, hpExp := Block28928.hpExp337651, ht := by decide },
  { original := ⟨28979, by norm_num⟩, p := 337669, hp := Block28928.hp337669, r := 69479, t := 104, hrt := by decide, hc1 := Block28928.hc1337669, hpExp := Block28928.hpExp337669, ht := by decide },
  { original := ⟨28980, by norm_num⟩, p := 337669, hp := Block28928.hp337669, r := 259194, t := 289435, hrt := by decide, hc1 := Block28928.hc1337669, hpExp := Block28928.hpExp337669, ht := by decide },
  { original := ⟨28981, by norm_num⟩, p := 337669, hp := Block28928.hp337669, r := 332760, t := 48130, hrt := by decide, hc1 := Block28928.hc1337669, hpExp := Block28928.hpExp337669, ht := by decide },
  { original := ⟨28982, by norm_num⟩, p := 337681, hp := Block28928.hp337681, r := 235255, t := 179632, hrt := by decide, hc1 := Block28928.hc1337681, hpExp := Block28928.hpExp337681, ht := by decide },
  { original := ⟨28983, by norm_num⟩, p := 337681, hp := Block28928.hp337681, r := 255512, t := 275160, hrt := by decide, hc1 := Block28928.hc1337681, hpExp := Block28928.hpExp337681, ht := by decide },
  { original := ⟨28984, by norm_num⟩, p := 337681, hp := Block28928.hp337681, r := 279900, t := 220570, hrt := by decide, hc1 := Block28928.hc1337681, hpExp := Block28928.hpExp337681, ht := by decide },
  { original := ⟨28985, by norm_num⟩, p := 337691, hp := Block28928.hp337691, r := 207919, t := 227998, hrt := by decide, hc1 := Block28928.hc1337691, hpExp := Block28928.hpExp337691, ht := by decide },
  { original := ⟨28986, by norm_num⟩, p := 337691, hp := Block28928.hp337691, r := 275267, t := 194470, hrt := by decide, hc1 := Block28928.hc1337691, hpExp := Block28928.hpExp337691, ht := by decide },
  { original := ⟨28987, by norm_num⟩, p := 337691, hp := Block28928.hp337691, r := 286307, t := 252914, hrt := by decide, hc1 := Block28928.hc1337691, hpExp := Block28928.hpExp337691, ht := by decide },
  { original := ⟨28988, by norm_num⟩, p := 337697, hp := Block28928.hp337697, r := 44760, t := 280644, hrt := by decide, hc1 := Block28928.hc1337697, hpExp := Block28928.hpExp337697, ht := by decide },
  { original := ⟨28989, by norm_num⟩, p := 337721, hp := Block28928.hp337721, r := 86059, t := 303296, hrt := by decide, hc1 := Block28928.hc1337721, hpExp := Block28928.hpExp337721, ht := by decide },
  { original := ⟨28990, by norm_num⟩, p := 337741, hp := Block28928.hp337741, r := 237039, t := 95110, hrt := by decide, hc1 := Block28928.hc1337741, hpExp := Block28928.hpExp337741, ht := by decide },
  { original := ⟨28991, by norm_num⟩, p := 337751, hp := Block28928.hp337751, r := 74847, t := 196024, hrt := by decide, hc1 := Block28928.hc1337751, hpExp := Block28928.hpExp337751, ht := by decide },
  { original := ⟨28992, by norm_num⟩, p := 337759, hp := Block28928.hp337759, r := 229752, t := 307790, hrt := by decide, hc1 := Block28928.hc1337759, hpExp := Block28928.hpExp337759, ht := by decide },
  { original := ⟨28993, by norm_num⟩, p := 337817, hp := Block28928.hp337817, r := 13691, t := 297532, hrt := by decide, hc1 := Block28928.hc1337817, hpExp := Block28928.hpExp337817, ht := by decide },
  { original := ⟨28994, by norm_num⟩, p := 337817, hp := Block28928.hp337817, r := 220254, t := 21717, hrt := by decide, hc1 := Block28928.hc1337817, hpExp := Block28928.hpExp337817, ht := by decide },
  { original := ⟨28995, by norm_num⟩, p := 337817, hp := Block28928.hp337817, r := 325200, t := 18568, hrt := by decide, hc1 := Block28928.hc1337817, hpExp := Block28928.hpExp337817, ht := by decide },
  { original := ⟨28996, by norm_num⟩, p := 337853, hp := Block28928.hp337853, r := 120311, t := 39435, hrt := by decide, hc1 := Block28928.hc1337853, hpExp := Block28928.hpExp337853, ht := by decide },
  { original := ⟨28997, by norm_num⟩, p := 337853, hp := Block28928.hp337853, r := 259099, t := 147371, hrt := by decide, hc1 := Block28928.hc1337853, hpExp := Block28928.hpExp337853, ht := by decide },
  { original := ⟨28998, by norm_num⟩, p := 337853, hp := Block28928.hp337853, r := 293925, t := 151047, hrt := by decide, hc1 := Block28928.hc1337853, hpExp := Block28928.hpExp337853, ht := by decide },
  { original := ⟨28999, by norm_num⟩, p := 337859, hp := Block28928.hp337859, r := 132511, t := 53238, hrt := by decide, hc1 := Block28928.hc1337859, hpExp := Block28928.hpExp337859, ht := by decide },
  { original := ⟨29000, by norm_num⟩, p := 337873, hp := Block28928.hp337873, r := 165086, t := 174101, hrt := by decide, hc1 := Block28928.hc1337873, hpExp := Block28928.hpExp337873, ht := by decide },
  { original := ⟨29001, by norm_num⟩, p := 337873, hp := Block28928.hp337873, r := 201645, t := 147688, hrt := by decide, hc1 := Block28928.hc1337873, hpExp := Block28928.hpExp337873, ht := by decide },
  { original := ⟨29002, by norm_num⟩, p := 337873, hp := Block28928.hp337873, r := 211725, t := 16084, hrt := by decide, hc1 := Block28928.hc1337873, hpExp := Block28928.hpExp337873, ht := by decide },
  { original := ⟨29003, by norm_num⟩, p := 337903, hp := Block28928.hp337903, r := 35970, t := 334821, hrt := by decide, hc1 := Block28928.hc1337903, hpExp := Block28928.hpExp337903, ht := by decide },
  { original := ⟨29004, by norm_num⟩, p := 337919, hp := Block28928.hp337919, r := 336253, t := 196590, hrt := by decide, hc1 := Block28928.hc1337919, hpExp := Block28928.hpExp337919, ht := by decide },
  { original := ⟨29005, by norm_num⟩, p := 337957, hp := Block28928.hp337957, r := 266093, t := 5936, hrt := by decide, hc1 := Block28928.hc1337957, hpExp := Block28928.hpExp337957, ht := by decide },
  { original := ⟨29006, by norm_num⟩, p := 337969, hp := Block28928.hp337969, r := 158926, t := 74845, hrt := by decide, hc1 := Block28928.hc1337969, hpExp := Block28928.hpExp337969, ht := by decide },
  { original := ⟨29007, by norm_num⟩, p := 337969, hp := Block28928.hp337969, r := 261324, t := 325802, hrt := by decide, hc1 := Block28928.hc1337969, hpExp := Block28928.hpExp337969, ht := by decide },
  { original := ⟨29008, by norm_num⟩, p := 337969, hp := Block28928.hp337969, r := 266769, t := 275291, hrt := by decide, hc1 := Block28928.hc1337969, hpExp := Block28928.hpExp337969, ht := by decide },
  { original := ⟨29009, by norm_num⟩, p := 337999, hp := Block28928.hp337999, r := 327302, t := 117977, hrt := by decide, hc1 := Block28928.hc1337999, hpExp := Block28928.hpExp337999, ht := by decide },
  { original := ⟨29010, by norm_num⟩, p := 338027, hp := Block28928.hp338027, r := 151693, t := 27342, hrt := by decide, hc1 := Block28928.hc1338027, hpExp := Block28928.hpExp338027, ht := by decide },
  { original := ⟨29011, by norm_num⟩, p := 338033, hp := Block28928.hp338033, r := 244134, t := 173945, hrt := by decide, hc1 := Block28928.hc1338033, hpExp := Block28928.hpExp338033, ht := by decide },
  { original := ⟨29012, by norm_num⟩, p := 338119, hp := Block28928.hp338119, r := 112547, t := 16355, hrt := by decide, hc1 := Block28928.hc1338119, hpExp := Block28928.hpExp338119, ht := by decide },
  { original := ⟨29013, by norm_num⟩, p := 338137, hp := Block28928.hp338137, r := 8659, t := 106748, hrt := by decide, hc1 := Block28928.hc1338137, hpExp := Block28928.hpExp338137, ht := by decide },
  { original := ⟨29014, by norm_num⟩, p := 338141, hp := Block28928.hp338141, r := 267779, t := 333620, hrt := by decide, hc1 := Block28928.hc1338141, hpExp := Block28928.hpExp338141, ht := by decide },
  { original := ⟨29015, by norm_num⟩, p := 338153, hp := Block28928.hp338153, r := 65239, t := 215269, hrt := by decide, hc1 := Block28928.hc1338153, hpExp := Block28928.hpExp338153, ht := by decide },
  { original := ⟨29016, by norm_num⟩, p := 338153, hp := Block28928.hp338153, r := 122809, t := 279044, hrt := by decide, hc1 := Block28928.hc1338153, hpExp := Block28928.hpExp338153, ht := by decide },
  { original := ⟨29017, by norm_num⟩, p := 338153, hp := Block28928.hp338153, r := 302250, t := 181993, hrt := by decide, hc1 := Block28928.hc1338153, hpExp := Block28928.hpExp338153, ht := by decide },
  { original := ⟨29018, by norm_num⟩, p := 338159, hp := Block28928.hp338159, r := 255876, t := 179077, hrt := by decide, hc1 := Block28928.hc1338159, hpExp := Block28928.hpExp338159, ht := by decide },
  { original := ⟨29019, by norm_num⟩, p := 338167, hp := Block28928.hp338167, r := 30803, t := 196554, hrt := by decide, hc1 := Block28928.hc1338167, hpExp := Block28928.hpExp338167, ht := by decide },
  { original := ⟨29020, by norm_num⟩, p := 338167, hp := Block28928.hp338167, r := 55572, t := 216689, hrt := by decide, hc1 := Block28928.hc1338167, hpExp := Block28928.hpExp338167, ht := by decide },
  { original := ⟨29021, by norm_num⟩, p := 338167, hp := Block28928.hp338167, r := 116197, t := 263091, hrt := by decide, hc1 := Block28928.hc1338167, hpExp := Block28928.hpExp338167, ht := by decide },
  { original := ⟨29022, by norm_num⟩, p := 338171, hp := Block28928.hp338171, r := 101916, t := 275998, hrt := by decide, hc1 := Block28928.hc1338171, hpExp := Block28928.hpExp338171, ht := by decide },
  { original := ⟨29023, by norm_num⟩, p := 338183, hp := Block28928.hp338183, r := 176461, t := 25058, hrt := by decide, hc1 := Block28928.hc1338183, hpExp := Block28928.hpExp338183, ht := by decide },
  { original := ⟨29024, by norm_num⟩, p := 338203, hp := Block28928.hp338203, r := 12821, t := 222465, hrt := by decide, hc1 := Block28928.hc1338203, hpExp := Block28928.hpExp338203, ht := by decide },
  { original := ⟨29025, by norm_num⟩, p := 338203, hp := Block28928.hp338203, r := 231526, t := 314519, hrt := by decide, hc1 := Block28928.hc1338203, hpExp := Block28928.hpExp338203, ht := by decide },
  { original := ⟨29026, by norm_num⟩, p := 338203, hp := Block28928.hp338203, r := 274421, t := 139422, hrt := by decide, hc1 := Block28928.hc1338203, hpExp := Block28928.hpExp338203, ht := by decide },
  { original := ⟨29027, by norm_num⟩, p := 338207, hp := Block28928.hp338207, r := 91406, t := 27068, hrt := by decide, hc1 := Block28928.hc1338207, hpExp := Block28928.hpExp338207, ht := by decide },
  { original := ⟨29028, by norm_num⟩, p := 338213, hp := Block28928.hp338213, r := 66082, t := 306295, hrt := by decide, hc1 := Block28928.hc1338213, hpExp := Block28928.hpExp338213, ht := by decide },
  { original := ⟨29029, by norm_num⟩, p := 338231, hp := Block28928.hp338231, r := 21853, t := 204919, hrt := by decide, hc1 := Block28928.hc1338231, hpExp := Block28928.hpExp338231, ht := by decide },
  { original := ⟨29030, by norm_num⟩, p := 338231, hp := Block28928.hp338231, r := 144397, t := 310027, hrt := by decide, hc1 := Block28928.hc1338231, hpExp := Block28928.hpExp338231, ht := by decide },
  { original := ⟨29031, by norm_num⟩, p := 338231, hp := Block28928.hp338231, r := 272449, t := 161516, hrt := by decide, hc1 := Block28928.hc1338231, hpExp := Block28928.hpExp338231, ht := by decide },
  { original := ⟨29032, by norm_num⟩, p := 338237, hp := Block28928.hp338237, r := 61703, t := 85614, hrt := by decide, hc1 := Block28928.hc1338237, hpExp := Block28928.hpExp338237, ht := by decide },
  { original := ⟨29033, by norm_num⟩, p := 338237, hp := Block28928.hp338237, r := 260816, t := 233529, hrt := by decide, hc1 := Block28928.hc1338237, hpExp := Block28928.hpExp338237, ht := by decide },
  { original := ⟨29034, by norm_num⟩, p := 338237, hp := Block28928.hp338237, r := 270744, t := 19094, hrt := by decide, hc1 := Block28928.hc1338237, hpExp := Block28928.hpExp338237, ht := by decide },
  { original := ⟨29035, by norm_num⟩, p := 338251, hp := Block28928.hp338251, r := 197789, t := 282846, hrt := by decide, hc1 := Block28928.hc1338251, hpExp := Block28928.hpExp338251, ht := by decide },
  { original := ⟨29036, by norm_num⟩, p := 338263, hp := Block28928.hp338263, r := 217801, t := 69178, hrt := by decide, hc1 := Block28928.hc1338263, hpExp := Block28928.hpExp338263, ht := by decide },
  { original := ⟨29037, by norm_num⟩, p := 338269, hp := Block28928.hp338269, r := 181634, t := 52684, hrt := by decide, hc1 := Block28928.hc1338269, hpExp := Block28928.hpExp338269, ht := by decide },
  { original := ⟨29038, by norm_num⟩, p := 338293, hp := Block28928.hp338293, r := 135732, t := 266411, hrt := by decide, hc1 := Block28928.hc1338293, hpExp := Block28928.hpExp338293, ht := by decide },
  { original := ⟨29039, by norm_num⟩, p := 338297, hp := Block28928.hp338297, r := 254049, t := 219412, hrt := by decide, hc1 := Block28928.hc1338297, hpExp := Block28928.hpExp338297, ht := by decide },
  { original := ⟨29040, by norm_num⟩, p := 338309, hp := Block28928.hp338309, r := 183949, t := 306723, hrt := by decide, hc1 := Block28928.hc1338309, hpExp := Block28928.hpExp338309, ht := by decide },
  { original := ⟨29041, by norm_num⟩, p := 338321, hp := Block28928.hp338321, r := 3005, t := 62106, hrt := by decide, hc1 := Block28928.hc1338321, hpExp := Block28928.hpExp338321, ht := by decide },
  { original := ⟨29042, by norm_num⟩, p := 338321, hp := Block28928.hp338321, r := 79487, t := 129860, hrt := by decide, hc1 := Block28928.hc1338321, hpExp := Block28928.hpExp338321, ht := by decide },
  { original := ⟨29043, by norm_num⟩, p := 338321, hp := Block28928.hp338321, r := 99515, t := 146355, hrt := by decide, hc1 := Block28928.hc1338321, hpExp := Block28928.hpExp338321, ht := by decide },
  { original := ⟨29044, by norm_num⟩, p := 338323, hp := Block28928.hp338323, r := 116407, t := 16280, hrt := by decide, hc1 := Block28928.hc1338323, hpExp := Block28928.hpExp338323, ht := by decide },
  { original := ⟨29045, by norm_num⟩, p := 338383, hp := Block28928.hp338383, r := 54859, t := 75130, hrt := by decide, hc1 := Block28928.hc1338383, hpExp := Block28928.hpExp338383, ht := by decide },
  { original := ⟨29046, by norm_num⟩, p := 338389, hp := Block28928.hp338389, r := 162764, t := 110821, hrt := by decide, hc1 := Block28928.hc1338389, hpExp := Block28928.hpExp338389, ht := by decide },
  { original := ⟨29047, by norm_num⟩, p := 338407, hp := Block28928.hp338407, r := 248073, t := 243315, hrt := by decide, hc1 := Block28928.hc1338407, hpExp := Block28928.hpExp338407, ht := by decide },
  { original := ⟨29048, by norm_num⟩, p := 338413, hp := Block28928.hp338413, r := 102541, t := 292558, hrt := by decide, hc1 := Block28928.hc1338413, hpExp := Block28928.hpExp338413, ht := by decide },
  { original := ⟨29049, by norm_num⟩, p := 338413, hp := Block28928.hp338413, r := 146362, t := 58100, hrt := by decide, hc1 := Block28928.hc1338413, hpExp := Block28928.hpExp338413, ht := by decide },
  { original := ⟨29050, by norm_num⟩, p := 338413, hp := Block28928.hp338413, r := 243392, t := 326168, hrt := by decide, hc1 := Block28928.hc1338413, hpExp := Block28928.hpExp338413, ht := by decide },
  { original := ⟨29051, by norm_num⟩, p := 338423, hp := Block28928.hp338423, r := 178131, t := 195148, hrt := by decide, hc1 := Block28928.hc1338423, hpExp := Block28928.hpExp338423, ht := by decide },
  { original := ⟨29052, by norm_num⟩, p := 338431, hp := Block28928.hp338431, r := 278387, t := 94414, hrt := by decide, hc1 := Block28928.hc1338431, hpExp := Block28928.hpExp338431, ht := by decide },
  { original := ⟨29053, by norm_num⟩, p := 338449, hp := Block28928.hp338449, r := 36701, t := 24915, hrt := by decide, hc1 := Block28928.hc1338449, hpExp := Block28928.hpExp338449, ht := by decide },
  { original := ⟨29054, by norm_num⟩, p := 338449, hp := Block28928.hp338449, r := 211059, t := 303477, hrt := by decide, hc1 := Block28928.hc1338449, hpExp := Block28928.hpExp338449, ht := by decide },
  { original := ⟨29055, by norm_num⟩, p := 338449, hp := Block28928.hp338449, r := 216103, t := 10057, hrt := by decide, hc1 := Block28928.hc1338449, hpExp := Block28928.hpExp338449, ht := by decide },
  { original := ⟨29056, by norm_num⟩, p := 338461, hp := Block28928.hp338461, r := 13647, t := 246029, hrt := by decide, hc1 := Block28928.hc1338461, hpExp := Block28928.hpExp338461, ht := by decide },
  { original := ⟨29057, by norm_num⟩, p := 338461, hp := Block28928.hp338461, r := 170987, t := 319044, hrt := by decide, hc1 := Block28928.hc1338461, hpExp := Block28928.hpExp338461, ht := by decide },
  { original := ⟨29058, by norm_num⟩, p := 338461, hp := Block28928.hp338461, r := 335670, t := 111849, hrt := by decide, hc1 := Block28928.hc1338461, hpExp := Block28928.hpExp338461, ht := by decide },
  { original := ⟨29059, by norm_num⟩, p := 338473, hp := Block28928.hp338473, r := 93379, t := 169265, hrt := by decide, hc1 := Block28928.hc1338473, hpExp := Block28928.hpExp338473, ht := by decide },
  { original := ⟨29060, by norm_num⟩, p := 338473, hp := Block28928.hp338473, r := 99904, t := 230348, hrt := by decide, hc1 := Block28928.hc1338473, hpExp := Block28928.hpExp338473, ht := by decide },
  { original := ⟨29061, by norm_num⟩, p := 338473, hp := Block28928.hp338473, r := 207208, t := 277333, hrt := by decide, hc1 := Block28928.hc1338473, hpExp := Block28928.hpExp338473, ht := by decide },
  { original := ⟨29062, by norm_num⟩, p := 338477, hp := Block28928.hp338477, r := 203240, t := 142459, hrt := by decide, hc1 := Block28928.hc1338477, hpExp := Block28928.hpExp338477, ht := by decide },
  { original := ⟨29063, by norm_num⟩, p := 338477, hp := Block28928.hp338477, r := 322566, t := 238993, hrt := by decide, hc1 := Block28928.hc1338477, hpExp := Block28928.hpExp338477, ht := by decide },
  { original := ⟨29064, by norm_num⟩, p := 338477, hp := Block28928.hp338477, r := 337880, t := 295502, hrt := by decide, hc1 := Block28928.hc1338477, hpExp := Block28928.hpExp338477, ht := by decide },
  { original := ⟨29065, by norm_num⟩, p := 338497, hp := Block28928.hp338497, r := 218481, t := 59340, hrt := by decide, hc1 := Block28928.hc1338497, hpExp := Block28928.hpExp338497, ht := by decide },
  { original := ⟨29066, by norm_num⟩, p := 338543, hp := Block28928.hp338543, r := 178450, t := 79605, hrt := by decide, hc1 := Block28928.hc1338543, hpExp := Block28928.hpExp338543, ht := by decide },
  { original := ⟨29067, by norm_num⟩, p := 338563, hp := Block28928.hp338563, r := 132333, t := 321008, hrt := by decide, hc1 := Block28928.hc1338563, hpExp := Block28928.hpExp338563, ht := by decide },
  { original := ⟨29068, by norm_num⟩, p := 338567, hp := Block28928.hp338567, r := 10456, t := 150291, hrt := by decide, hc1 := Block28928.hc1338567, hpExp := Block28928.hpExp338567, ht := by decide },
  { original := ⟨29069, by norm_num⟩, p := 338573, hp := Block28928.hp338573, r := 215742, t := 195497, hrt := by decide, hc1 := Block28928.hc1338573, hpExp := Block28928.hpExp338573, ht := by decide },
  { original := ⟨29070, by norm_num⟩, p := 338579, hp := Block28928.hp338579, r := 120660, t := 242858, hrt := by decide, hc1 := Block28928.hc1338579, hpExp := Block28928.hpExp338579, ht := by decide },
  { original := ⟨29071, by norm_num⟩, p := 338581, hp := Block28928.hp338581, r := 91243, t := 114203, hrt := by decide, hc1 := Block28928.hc1338581, hpExp := Block28928.hpExp338581, ht := by decide },
  { original := ⟨29072, by norm_num⟩, p := 338659, hp := Block28928.hp338659, r := 333291, t := 150986, hrt := by decide, hc1 := Block28928.hc1338659, hpExp := Block28928.hpExp338659, ht := by decide },
  { original := ⟨29073, by norm_num⟩, p := 338669, hp := Block28928.hp338669, r := 98773, t := 242765, hrt := by decide, hc1 := Block28928.hc1338669, hpExp := Block28928.hpExp338669, ht := by decide },
  { original := ⟨29074, by norm_num⟩, p := 338687, hp := Block28928.hp338687, r := 333887, t := 262769, hrt := by decide, hc1 := Block28928.hc1338687, hpExp := Block28928.hpExp338687, ht := by decide },
  { original := ⟨29075, by norm_num⟩, p := 338707, hp := Block28928.hp338707, r := 21791, t := 43541, hrt := by decide, hc1 := Block28928.hc1338707, hpExp := Block28928.hpExp338707, ht := by decide },
  { original := ⟨29076, by norm_num⟩, p := 338707, hp := Block28928.hp338707, r := 261249, t := 126994, hrt := by decide, hc1 := Block28928.hc1338707, hpExp := Block28928.hpExp338707, ht := by decide },
  { original := ⟨29077, by norm_num⟩, p := 338707, hp := Block28928.hp338707, r := 336009, t := 168172, hrt := by decide, hc1 := Block28928.hc1338707, hpExp := Block28928.hpExp338707, ht := by decide },
  { original := ⟨29078, by norm_num⟩, p := 338753, hp := Block28928.hp338753, r := 80252, t := 330717, hrt := by decide, hc1 := Block28928.hc1338753, hpExp := Block28928.hpExp338753, ht := by decide },
  { original := ⟨29079, by norm_num⟩, p := 338761, hp := Block28928.hp338761, r := 53942, t := 30501, hrt := by decide, hc1 := Block28928.hc1338761, hpExp := Block28928.hpExp338761, ht := by decide },
  { original := ⟨29080, by norm_num⟩, p := 338761, hp := Block28928.hp338761, r := 86988, t := 201071, hrt := by decide, hc1 := Block28928.hc1338761, hpExp := Block28928.hpExp338761, ht := by decide },
  { original := ⟨29081, by norm_num⟩, p := 338761, hp := Block28928.hp338761, r := 277756, t := 107189, hrt := by decide, hc1 := Block28928.hc1338761, hpExp := Block28928.hpExp338761, ht := by decide },
  { original := ⟨29082, by norm_num⟩, p := 338773, hp := Block28928.hp338773, r := 89192, t := 326471, hrt := by decide, hc1 := Block28928.hc1338773, hpExp := Block28928.hpExp338773, ht := by decide },
  { original := ⟨29083, by norm_num⟩, p := 338791, hp := Block28928.hp338791, r := 4241, t := 183268, hrt := by decide, hc1 := Block28928.hc1338791, hpExp := Block28928.hpExp338791, ht := by decide },
  { original := ⟨29084, by norm_num⟩, p := 338791, hp := Block28928.hp338791, r := 202809, t := 22590, hrt := by decide, hc1 := Block28928.hc1338791, hpExp := Block28928.hpExp338791, ht := by decide },
  { original := ⟨29085, by norm_num⟩, p := 338791, hp := Block28928.hp338791, r := 251636, t := 132933, hrt := by decide, hc1 := Block28928.hc1338791, hpExp := Block28928.hpExp338791, ht := by decide },
  { original := ⟨29086, by norm_num⟩, p := 338803, hp := Block28928.hp338803, r := 124756, t := 149652, hrt := by decide, hc1 := Block28928.hc1338803, hpExp := Block28928.hpExp338803, ht := by decide },
  { original := ⟨29087, by norm_num⟩, p := 338839, hp := Block28928.hp338839, r := 60601, t := 148112, hrt := by decide, hc1 := Block28928.hc1338839, hpExp := Block28928.hpExp338839, ht := by decide },
  { original := ⟨29088, by norm_num⟩, p := 338851, hp := Block28928.hp338851, r := 56281, t := 263263, hrt := by decide, hc1 := Block28928.hc1338851, hpExp := Block28928.hpExp338851, ht := by decide },
  { original := ⟨29089, by norm_num⟩, p := 338851, hp := Block28928.hp338851, r := 130527, t := 199963, hrt := by decide, hc1 := Block28928.hc1338851, hpExp := Block28928.hpExp338851, ht := by decide },
  { original := ⟨29090, by norm_num⟩, p := 338851, hp := Block28928.hp338851, r := 331900, t := 214476, hrt := by decide, hc1 := Block28928.hc1338851, hpExp := Block28928.hpExp338851, ht := by decide },
  { original := ⟨29091, by norm_num⟩, p := 338857, hp := Block28928.hp338857, r := 23265, t := 334182, hrt := by decide, hc1 := Block28928.hc1338857, hpExp := Block28928.hpExp338857, ht := by decide },
  { original := ⟨29092, by norm_num⟩, p := 338857, hp := Block28928.hp338857, r := 136082, t := 284642, hrt := by decide, hc1 := Block28928.hc1338857, hpExp := Block28928.hpExp338857, ht := by decide },
  { original := ⟨29093, by norm_num⟩, p := 338857, hp := Block28928.hp338857, r := 158302, t := 58890, hrt := by decide, hc1 := Block28928.hc1338857, hpExp := Block28928.hpExp338857, ht := by decide },
  { original := ⟨29094, by norm_num⟩, p := 338867, hp := Block28928.hp338867, r := 245090, t := 59304, hrt := by decide, hc1 := Block28928.hc1338867, hpExp := Block28928.hpExp338867, ht := by decide },
  { original := ⟨29095, by norm_num⟩, p := 338927, hp := Block28928.hp338927, r := 260007, t := 254057, hrt := by decide, hc1 := Block28928.hc1338927, hpExp := Block28928.hpExp338927, ht := by decide },
  { original := ⟨29096, by norm_num⟩, p := 338993, hp := Block28928.hp338993, r := 99855, t := 122927, hrt := by decide, hc1 := Block28928.hc1338993, hpExp := Block28928.hpExp338993, ht := by decide },
  { original := ⟨29097, by norm_num⟩, p := 339023, hp := Block28928.hp339023, r := 36570, t := 105053, hrt := by decide, hc1 := Block28928.hc1339023, hpExp := Block28928.hpExp339023, ht := by decide },
  { original := ⟨29098, by norm_num⟩, p := 339023, hp := Block28928.hp339023, r := 70401, t := 73825, hrt := by decide, hc1 := Block28928.hc1339023, hpExp := Block28928.hpExp339023, ht := by decide },
  { original := ⟨29099, by norm_num⟩, p := 339023, hp := Block28928.hp339023, r := 130699, t := 160145, hrt := by decide, hc1 := Block28928.hc1339023, hpExp := Block28928.hpExp339023, ht := by decide },
  { original := ⟨29100, by norm_num⟩, p := 339067, hp := Block28928.hp339067, r := 194056, t := 70205, hrt := by decide, hc1 := Block28928.hc1339067, hpExp := Block28928.hpExp339067, ht := by decide },
  { original := ⟨29101, by norm_num⟩, p := 339071, hp := Block28928.hp339071, r := 123086, t := 176663, hrt := by decide, hc1 := Block28928.hc1339071, hpExp := Block28928.hpExp339071, ht := by decide },
  { original := ⟨29102, by norm_num⟩, p := 339103, hp := Block28928.hp339103, r := 64171, t := 328050, hrt := by decide, hc1 := Block28928.hc1339103, hpExp := Block28928.hpExp339103, ht := by decide },
  { original := ⟨29103, by norm_num⟩, p := 339103, hp := Block28928.hp339103, r := 89565, t := 296841, hrt := by decide, hc1 := Block28928.hc1339103, hpExp := Block28928.hpExp339103, ht := by decide },
  { original := ⟨29104, by norm_num⟩, p := 339103, hp := Block28928.hp339103, r := 239158, t := 53315, hrt := by decide, hc1 := Block28928.hc1339103, hpExp := Block28928.hpExp339103, ht := by decide },
  { original := ⟨29105, by norm_num⟩, p := 339121, hp := Block28928.hp339121, r := 181848, t := 333560, hrt := by decide, hc1 := Block28928.hc1339121, hpExp := Block28928.hpExp339121, ht := by decide },
  { original := ⟨29106, by norm_num⟩, p := 339127, hp := Block28928.hp339127, r := 81069, t := 241726, hrt := by decide, hc1 := Block28928.hc1339127, hpExp := Block28928.hpExp339127, ht := by decide },
  { original := ⟨29107, by norm_num⟩, p := 339137, hp := Block28928.hp339137, r := 232023, t := 220702, hrt := by decide, hc1 := Block28928.hc1339137, hpExp := Block28928.hpExp339137, ht := by decide },
  { original := ⟨29108, by norm_num⟩, p := 339151, hp := Block28928.hp339151, r := 87739, t := 187789, hrt := by decide, hc1 := Block28928.hc1339151, hpExp := Block28928.hpExp339151, ht := by decide },
  { original := ⟨29109, by norm_num⟩, p := 339173, hp := Block28928.hp339173, r := 281982, t := 96634, hrt := by decide, hc1 := Block28928.hc1339173, hpExp := Block28928.hpExp339173, ht := by decide },
  { original := ⟨29110, by norm_num⟩, p := 339187, hp := Block28928.hp339187, r := 334617, t := 287216, hrt := by decide, hc1 := Block28928.hc1339187, hpExp := Block28928.hpExp339187, ht := by decide },
  { original := ⟨29111, by norm_num⟩, p := 339211, hp := Block28928.hp339211, r := 180233, t := 140674, hrt := by decide, hc1 := Block28928.hc1339211, hpExp := Block28928.hpExp339211, ht := by decide },
  { original := ⟨29112, by norm_num⟩, p := 339211, hp := Block28928.hp339211, r := 198410, t := 206324, hrt := by decide, hc1 := Block28928.hc1339211, hpExp := Block28928.hpExp339211, ht := by decide },
  { original := ⟨29113, by norm_num⟩, p := 339211, hp := Block28928.hp339211, r := 267666, t := 331424, hrt := by decide, hc1 := Block28928.hc1339211, hpExp := Block28928.hpExp339211, ht := by decide },
  { original := ⟨29114, by norm_num⟩, p := 339223, hp := Block28928.hp339223, r := 84219, t := 75898, hrt := by decide, hc1 := Block28928.hc1339223, hpExp := Block28928.hpExp339223, ht := by decide },
  { original := ⟨29115, by norm_num⟩, p := 339223, hp := Block28928.hp339223, r := 186169, t := 134034, hrt := by decide, hc1 := Block28928.hc1339223, hpExp := Block28928.hpExp339223, ht := by decide },
  { original := ⟨29116, by norm_num⟩, p := 339223, hp := Block28928.hp339223, r := 313585, t := 129291, hrt := by decide, hc1 := Block28928.hc1339223, hpExp := Block28928.hpExp339223, ht := by decide },
  { original := ⟨29117, by norm_num⟩, p := 339239, hp := Block28928.hp339239, r := 99299, t := 191248, hrt := by decide, hc1 := Block28928.hc1339239, hpExp := Block28928.hpExp339239, ht := by decide },
  { original := ⟨29118, by norm_num⟩, p := 339247, hp := Block28928.hp339247, r := 224573, t := 200366, hrt := by decide, hc1 := Block28928.hc1339247, hpExp := Block28928.hpExp339247, ht := by decide },
  { original := ⟨29119, by norm_num⟩, p := 339263, hp := Block28928.hp339263, r := 107419, t := 208546, hrt := by decide, hc1 := Block28928.hc1339263, hpExp := Block28928.hpExp339263, ht := by decide },
  { original := ⟨29120, by norm_num⟩, p := 339289, hp := Block28928.hp339289, r := 22588, t := 55285, hrt := by decide, hc1 := Block28928.hc1339289, hpExp := Block28928.hpExp339289, ht := by decide },
  { original := ⟨29121, by norm_num⟩, p := 339323, hp := Block28928.hp339323, r := 65884, t := 172113, hrt := by decide, hc1 := Block28928.hc1339323, hpExp := Block28928.hpExp339323, ht := by decide },
  { original := ⟨29122, by norm_num⟩, p := 339331, hp := Block28928.hp339331, r := 274017, t := 221001, hrt := by decide, hc1 := Block28928.hc1339331, hpExp := Block28928.hpExp339331, ht := by decide },
  { original := ⟨29123, by norm_num⟩, p := 339341, hp := Block28928.hp339341, r := 102401, t := 46730, hrt := by decide, hc1 := Block28928.hc1339341, hpExp := Block28928.hpExp339341, ht := by decide },
  { original := ⟨29124, by norm_num⟩, p := 339341, hp := Block28928.hp339341, r := 163380, t := 306799, hrt := by decide, hc1 := Block28928.hc1339341, hpExp := Block28928.hpExp339341, ht := by decide },
  { original := ⟨29125, by norm_num⟩, p := 339341, hp := Block28928.hp339341, r := 210313, t := 325153, hrt := by decide, hc1 := Block28928.hc1339341, hpExp := Block28928.hpExp339341, ht := by decide },
  { original := ⟨29126, by norm_num⟩, p := 339373, hp := Block28928.hp339373, r := 52447, t := 1929, hrt := by decide, hc1 := Block28928.hc1339373, hpExp := Block28928.hpExp339373, ht := by decide },
  { original := ⟨29127, by norm_num⟩, p := 339433, hp := Block28928.hp339433, r := 168918, t := 330411, hrt := by decide, hc1 := Block28928.hc1339433, hpExp := Block28928.hpExp339433, ht := by decide },
  { original := ⟨29128, by norm_num⟩, p := 339433, hp := Block28928.hp339433, r := 226975, t := 320496, hrt := by decide, hc1 := Block28928.hc1339433, hpExp := Block28928.hpExp339433, ht := by decide },
  { original := ⟨29129, by norm_num⟩, p := 339433, hp := Block28928.hp339433, r := 277226, t := 27959, hrt := by decide, hc1 := Block28928.hc1339433, hpExp := Block28928.hpExp339433, ht := by decide },
  { original := ⟨29130, by norm_num⟩, p := 339467, hp := Block28928.hp339467, r := 246130, t := 46252, hrt := by decide, hc1 := Block28928.hc1339467, hpExp := Block28928.hpExp339467, ht := by decide },
  { original := ⟨29131, by norm_num⟩, p := 339491, hp := Block28928.hp339491, r := 327794, t := 113835, hrt := by decide, hc1 := Block28928.hc1339491, hpExp := Block28928.hpExp339491, ht := by decide },
  { original := ⟨29132, by norm_num⟩, p := 339517, hp := Block28928.hp339517, r := 289322, t := 69044, hrt := by decide, hc1 := Block28928.hc1339517, hpExp := Block28928.hpExp339517, ht := by decide },
  { original := ⟨29133, by norm_num⟩, p := 339527, hp := Block28928.hp339527, r := 309047, t := 71123, hrt := by decide, hc1 := Block28928.hc1339527, hpExp := Block28928.hpExp339527, ht := by decide },
  { original := ⟨29134, by norm_num⟩, p := 339557, hp := Block28928.hp339557, r := 198403, t := 203788, hrt := by decide, hc1 := Block28928.hc1339557, hpExp := Block28928.hpExp339557, ht := by decide },
  { original := ⟨29135, by norm_num⟩, p := 339583, hp := Block28928.hp339583, r := 96642, t := 70538, hrt := by decide, hc1 := Block28928.hc1339583, hpExp := Block28928.hpExp339583, ht := by decide },
  { original := ⟨29136, by norm_num⟩, p := 339617, hp := Block28928.hp339617, r := 227322, t := 63484, hrt := by decide, hc1 := Block28928.hc1339617, hpExp := Block28928.hpExp339617, ht := by decide },
  { original := ⟨29137, by norm_num⟩, p := 339649, hp := Block28928.hp339649, r := 81797, t := 264623, hrt := by decide, hc1 := Block28928.hc1339649, hpExp := Block28928.hpExp339649, ht := by decide },
  { original := ⟨29138, by norm_num⟩, p := 339649, hp := Block28928.hp339649, r := 232795, t := 251810, hrt := by decide, hc1 := Block28928.hc1339649, hpExp := Block28928.hpExp339649, ht := by decide },
  { original := ⟨29139, by norm_num⟩, p := 339649, hp := Block28928.hp339649, r := 338174, t := 162865, hrt := by decide, hc1 := Block28928.hc1339649, hpExp := Block28928.hpExp339649, ht := by decide },
  { original := ⟨29140, by norm_num⟩, p := 339653, hp := Block28928.hp339653, r := 274665, t := 12065, hrt := by decide, hc1 := Block28928.hc1339653, hpExp := Block28928.hpExp339653, ht := by decide },
  { original := ⟨29141, by norm_num⟩, p := 339671, hp := Block28928.hp339671, r := 114060, t := 100856, hrt := by decide, hc1 := Block28928.hc1339671, hpExp := Block28928.hpExp339671, ht := by decide },
  { original := ⟨29142, by norm_num⟩, p := 339673, hp := Block28928.hp339673, r := 309071, t := 199409, hrt := by decide, hc1 := Block28928.hc1339673, hpExp := Block28928.hpExp339673, ht := by decide },
  { original := ⟨29143, by norm_num⟩, p := 339679, hp := Block28928.hp339679, r := 157232, t := 334486, hrt := by decide, hc1 := Block28928.hc1339679, hpExp := Block28928.hpExp339679, ht := by decide },
  { original := ⟨29144, by norm_num⟩, p := 339749, hp := Block28928.hp339749, r := 27693, t := 66301, hrt := by decide, hc1 := Block28928.hc1339749, hpExp := Block28928.hpExp339749, ht := by decide },
  { original := ⟨29145, by norm_num⟩, p := 339749, hp := Block28928.hp339749, r := 140340, t := 113396, hrt := by decide, hc1 := Block28928.hc1339749, hpExp := Block28928.hpExp339749, ht := by decide },
  { original := ⟨29146, by norm_num⟩, p := 339749, hp := Block28928.hp339749, r := 212418, t := 160052, hrt := by decide, hc1 := Block28928.hc1339749, hpExp := Block28928.hpExp339749, ht := by decide },
  { original := ⟨29147, by norm_num⟩, p := 339751, hp := Block28928.hp339751, r := 304981, t := 236818, hrt := by decide, hc1 := Block28928.hc1339751, hpExp := Block28928.hpExp339751, ht := by decide },
  { original := ⟨29148, by norm_num⟩, p := 339761, hp := Block28928.hp339761, r := 186901, t := 181228, hrt := by decide, hc1 := Block28928.hc1339761, hpExp := Block28928.hpExp339761, ht := by decide },
  { original := ⟨29149, by norm_num⟩, p := 339769, hp := Block28928.hp339769, r := 101063, t := 163425, hrt := by decide, hc1 := Block28928.hc1339769, hpExp := Block28928.hpExp339769, ht := by decide },
  { original := ⟨29150, by norm_num⟩, p := 339799, hp := Block28928.hp339799, r := 105292, t := 59044, hrt := by decide, hc1 := Block28928.hc1339799, hpExp := Block28928.hpExp339799, ht := by decide },
  { original := ⟨29151, by norm_num⟩, p := 339811, hp := Block28928.hp339811, r := 225694, t := 139853, hrt := by decide, hc1 := Block28928.hc1339811, hpExp := Block28928.hpExp339811, ht := by decide },
  { original := ⟨29152, by norm_num⟩, p := 339817, hp := Block28928.hp339817, r := 35790, t := 99365, hrt := by decide, hc1 := Block28928.hc1339817, hpExp := Block28928.hpExp339817, ht := by decide },
  { original := ⟨29153, by norm_num⟩, p := 339817, hp := Block28928.hp339817, r := 211492, t := 90742, hrt := by decide, hc1 := Block28928.hc1339817, hpExp := Block28928.hpExp339817, ht := by decide },
  { original := ⟨29154, by norm_num⟩, p := 339817, hp := Block28928.hp339817, r := 289901, t := 149710, hrt := by decide, hc1 := Block28928.hc1339817, hpExp := Block28928.hpExp339817, ht := by decide },
  { original := ⟨29155, by norm_num⟩, p := 339821, hp := Block28928.hp339821, r := 263552, t := 309628, hrt := by decide, hc1 := Block28928.hc1339821, hpExp := Block28928.hpExp339821, ht := by decide },
  { original := ⟨29156, by norm_num⟩, p := 339827, hp := Block28928.hp339827, r := 34162, t := 14012, hrt := by decide, hc1 := Block28928.hc1339827, hpExp := Block28928.hpExp339827, ht := by decide },
  { original := ⟨29157, by norm_num⟩, p := 339827, hp := Block28928.hp339827, r := 150716, t := 316874, hrt := by decide, hc1 := Block28928.hc1339827, hpExp := Block28928.hpExp339827, ht := by decide },
  { original := ⟨29158, by norm_num⟩, p := 339827, hp := Block28928.hp339827, r := 231469, t := 8941, hrt := by decide, hc1 := Block28928.hc1339827, hpExp := Block28928.hpExp339827, ht := by decide },
  { original := ⟨29159, by norm_num⟩, p := 339839, hp := Block28928.hp339839, r := 273953, t := 38698, hrt := by decide, hc1 := Block28928.hc1339839, hpExp := Block28928.hpExp339839, ht := by decide },
  { original := ⟨29160, by norm_num⟩, p := 339841, hp := Block28928.hp339841, r := 190105, t := 224442, hrt := by decide, hc1 := Block28928.hc1339841, hpExp := Block28928.hpExp339841, ht := by decide },
  { original := ⟨29161, by norm_num⟩, p := 339887, hp := Block28928.hp339887, r := 139056, t := 247036, hrt := by decide, hc1 := Block28928.hc1339887, hpExp := Block28928.hpExp339887, ht := by decide },
  { original := ⟨29162, by norm_num⟩, p := 339887, hp := Block28928.hp339887, r := 199689, t := 236952, hrt := by decide, hc1 := Block28928.hc1339887, hpExp := Block28928.hpExp339887, ht := by decide },
  { original := ⟨29163, by norm_num⟩, p := 339887, hp := Block28928.hp339887, r := 264460, t := 195786, hrt := by decide, hc1 := Block28928.hc1339887, hpExp := Block28928.hpExp339887, ht := by decide },
  { original := ⟨29164, by norm_num⟩, p := 339907, hp := Block28928.hp339907, r := 152016, t := 260596, hrt := by decide, hc1 := Block28928.hc1339907, hpExp := Block28928.hpExp339907, ht := by decide },
  { original := ⟨29165, by norm_num⟩, p := 339907, hp := Block28928.hp339907, r := 192362, t := 297356, hrt := by decide, hc1 := Block28928.hc1339907, hpExp := Block28928.hpExp339907, ht := by decide },
  { original := ⟨29166, by norm_num⟩, p := 339907, hp := Block28928.hp339907, r := 260245, t := 121862, hrt := by decide, hc1 := Block28928.hc1339907, hpExp := Block28928.hpExp339907, ht := by decide },
  { original := ⟨29167, by norm_num⟩, p := 339959, hp := Block28928.hp339959, r := 196962, t := 21291, hrt := by decide, hc1 := Block28928.hc1339959, hpExp := Block28928.hpExp339959, ht := by decide },
  { original := ⟨29168, by norm_num⟩, p := 339991, hp := Block28928.hp339991, r := 52573, t := 142193, hrt := by decide, hc1 := Block28928.hc1339991, hpExp := Block28928.hpExp339991, ht := by decide },
  { original := ⟨29169, by norm_num⟩, p := 339991, hp := Block28928.hp339991, r := 87271, t := 70225, hrt := by decide, hc1 := Block28928.hc1339991, hpExp := Block28928.hpExp339991, ht := by decide },
  { original := ⟨29170, by norm_num⟩, p := 339991, hp := Block28928.hp339991, r := 142881, t := 127573, hrt := by decide, hc1 := Block28928.hc1339991, hpExp := Block28928.hpExp339991, ht := by decide },
  { original := ⟨29171, by norm_num⟩, p := 340007, hp := Block28928.hp340007, r := 296642, t := 186853, hrt := by decide, hc1 := Block28928.hc1340007, hpExp := Block28928.hpExp340007, ht := by decide },
  { original := ⟨29172, by norm_num⟩, p := 340031, hp := Block28928.hp340031, r := 232063, t := 169377, hrt := by decide, hc1 := Block28928.hc1340031, hpExp := Block28928.hpExp340031, ht := by decide },
  { original := ⟨29173, by norm_num⟩, p := 340031, hp := Block28928.hp340031, r := 288464, t := 59008, hrt := by decide, hc1 := Block28928.hc1340031, hpExp := Block28928.hpExp340031, ht := by decide },
  { original := ⟨29174, by norm_num⟩, p := 340031, hp := Block28928.hp340031, r := 337511, t := 111646, hrt := by decide, hc1 := Block28928.hc1340031, hpExp := Block28928.hpExp340031, ht := by decide },
  { original := ⟨29175, by norm_num⟩, p := 340037, hp := Block28928.hp340037, r := 189070, t := 266910, hrt := by decide, hc1 := Block28928.hc1340037, hpExp := Block28928.hpExp340037, ht := by decide },
  { original := ⟨29176, by norm_num⟩, p := 340049, hp := Block28928.hp340049, r := 192073, t := 178238, hrt := by decide, hc1 := Block28928.hc1340049, hpExp := Block28928.hpExp340049, ht := by decide },
  { original := ⟨29177, by norm_num⟩, p := 340057, hp := Block28928.hp340057, r := 127724, t := 50748, hrt := by decide, hc1 := Block28928.hc1340057, hpExp := Block28928.hpExp340057, ht := by decide },
  { original := ⟨29178, by norm_num⟩, p := 340061, hp := Block28928.hp340061, r := 184764, t := 151787, hrt := by decide, hc1 := Block28928.hc1340061, hpExp := Block28928.hpExp340061, ht := by decide },
  { original := ⟨29179, by norm_num⟩, p := 340103, hp := Block28928.hp340103, r := 11478, t := 7532, hrt := by decide, hc1 := Block28928.hc1340103, hpExp := Block28928.hpExp340103, ht := by decide },
  { original := ⟨29180, by norm_num⟩, p := 340111, hp := Block28928.hp340111, r := 102832, t := 116759, hrt := by decide, hc1 := Block28928.hc1340111, hpExp := Block28928.hpExp340111, ht := by decide },
  { original := ⟨29181, by norm_num⟩, p := 340129, hp := Block28928.hp340129, r := 319126, t := 238445, hrt := by decide, hc1 := Block28928.hc1340129, hpExp := Block28928.hpExp340129, ht := by decide },
  { original := ⟨29182, by norm_num⟩, p := 340183, hp := Block28928.hp340183, r := 277019, t := 182872, hrt := by decide, hc1 := Block28928.hc1340183, hpExp := Block28928.hpExp340183, ht := by decide },
  { original := ⟨29183, by norm_num⟩, p := 340261, hp := Block28928.hp340261, r := 59196, t := 186862, hrt := by decide, hc1 := Block28928.hc1340261, hpExp := Block28928.hpExp340261, ht := by decide },
  { original := ⟨29184, by norm_num⟩, p := 340267, hp := Block28928.hp340267, r := 163403, t := 192040, hrt := by decide, hc1 := Block28928.hc1340267, hpExp := Block28928.hpExp340267, ht := by decide },
  { original := ⟨29185, by norm_num⟩, p := 340267, hp := Block28928.hp340267, r := 261848, t := 261651, hrt := by decide, hc1 := Block28928.hc1340267, hpExp := Block28928.hpExp340267, ht := by decide },
  { original := ⟨29186, by norm_num⟩, p := 340267, hp := Block28928.hp340267, r := 297993, t := 226843, hrt := by decide, hc1 := Block28928.hc1340267, hpExp := Block28928.hpExp340267, ht := by decide },
  { original := ⟨29187, by norm_num⟩, p := 340297, hp := Block28928.hp340297, r := 84493, t := 64375, hrt := by decide, hc1 := Block28928.hc1340297, hpExp := Block28928.hpExp340297, ht := by decide },
  { original := ⟨29188, by norm_num⟩, p := 340321, hp := Block28928.hp340321, r := 334360, t := 186343, hrt := by decide, hc1 := Block28928.hc1340321, hpExp := Block28928.hpExp340321, ht := by decide },
  { original := ⟨29189, by norm_num⟩, p := 340337, hp := Block28928.hp340337, r := 220707, t := 184466, hrt := by decide, hc1 := Block28928.hc1340337, hpExp := Block28928.hpExp340337, ht := by decide },
  { original := ⟨29190, by norm_num⟩, p := 340369, hp := Block28928.hp340369, r := 152343, t := 185962, hrt := by decide, hc1 := Block28928.hc1340369, hpExp := Block28928.hpExp340369, ht := by decide },
  { original := ⟨29191, by norm_num⟩, p := 340381, hp := Block28928.hp340381, r := 68751, t := 257697, hrt := by decide, hc1 := Block28928.hc1340381, hpExp := Block28928.hpExp340381, ht := by decide },
  { original := ⟨29192, by norm_num⟩, p := 340381, hp := Block28928.hp340381, r := 146225, t := 199915, hrt := by decide, hc1 := Block28928.hc1340381, hpExp := Block28928.hpExp340381, ht := by decide },
  { original := ⟨29193, by norm_num⟩, p := 340381, hp := Block28928.hp340381, r := 288555, t := 223150, hrt := by decide, hc1 := Block28928.hc1340381, hpExp := Block28928.hpExp340381, ht := by decide },
  { original := ⟨29194, by norm_num⟩, p := 340387, hp := Block28928.hp340387, r := 230523, t := 54549, hrt := by decide, hc1 := Block28928.hc1340387, hpExp := Block28928.hpExp340387, ht := by decide },
  { original := ⟨29195, by norm_num⟩, p := 340393, hp := Block28928.hp340393, r := 17845, t := 111789, hrt := by decide, hc1 := Block28928.hc1340393, hpExp := Block28928.hpExp340393, ht := by decide },
  { original := ⟨29196, by norm_num⟩, p := 340409, hp := Block28928.hp340409, r := 102607, t := 219695, hrt := by decide, hc1 := Block28928.hc1340409, hpExp := Block28928.hpExp340409, ht := by decide },
  { original := ⟨29197, by norm_num⟩, p := 340447, hp := Block28928.hp340447, r := 143281, t := 266873, hrt := by decide, hc1 := Block28928.hc1340447, hpExp := Block28928.hpExp340447, ht := by decide },
  { original := ⟨29198, by norm_num⟩, p := 340447, hp := Block28928.hp340447, r := 283424, t := 171183, hrt := by decide, hc1 := Block28928.hc1340447, hpExp := Block28928.hpExp340447, ht := by decide },
  { original := ⟨29199, by norm_num⟩, p := 340447, hp := Block28928.hp340447, r := 333442, t := 242838, hrt := by decide, hc1 := Block28928.hc1340447, hpExp := Block28928.hpExp340447, ht := by decide },
  { original := ⟨29200, by norm_num⟩, p := 340451, hp := Block28928.hp340451, r := 59343, t := 111776, hrt := by decide, hc1 := Block28928.hc1340451, hpExp := Block28928.hpExp340451, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime28928 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert28928 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert28928_original : CertSeq 28928 cert28928 := by intro i; fin_cases i <;> rfl

theorem cert28928_rawRoot (i : Fin 256) : rawEval (cert28928 i).p (cert28928 i).r = 0 := by
  exact cert_rawRoot (cert28928 i)

@[simp] theorem prime28928_absNorm (i : Fin 256) :
    (prime28928 i).asIdeal.absNorm = (cert28928 i).p := by
  simp [prime28928]

@[simp] theorem prime28928_inertiaDeg (i : Fin 256) :
    (prime28928 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime28928]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert28928_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert28928_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime28928_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime28928_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
