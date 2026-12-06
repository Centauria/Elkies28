import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block36608
theorem hp436283 : Nat.Prime 436283 := by norm_num
theorem hc1436283 : (K28Cubic.c1 : ZMod 436283) ≠ 0 := by decide
theorem hpExp436283 : ¬ 436283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 436283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp436291 : Nat.Prime 436291 := by norm_num
theorem hc1436291 : (K28Cubic.c1 : ZMod 436291) ≠ 0 := by decide
theorem hpExp436291 : ¬ 436291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 436291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp436343 : Nat.Prime 436343 := by norm_num
theorem hc1436343 : (K28Cubic.c1 : ZMod 436343) ≠ 0 := by decide
theorem hpExp436343 : ¬ 436343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 436343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp436357 : Nat.Prime 436357 := by norm_num
theorem hc1436357 : (K28Cubic.c1 : ZMod 436357) ≠ 0 := by decide
theorem hpExp436357 : ¬ 436357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 436357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp436399 : Nat.Prime 436399 := by norm_num
theorem hc1436399 : (K28Cubic.c1 : ZMod 436399) ≠ 0 := by decide
theorem hpExp436399 : ¬ 436399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 436399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp436417 : Nat.Prime 436417 := by norm_num
theorem hc1436417 : (K28Cubic.c1 : ZMod 436417) ≠ 0 := by decide
theorem hpExp436417 : ¬ 436417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 436417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp436427 : Nat.Prime 436427 := by norm_num
theorem hc1436427 : (K28Cubic.c1 : ZMod 436427) ≠ 0 := by decide
theorem hpExp436427 : ¬ 436427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 436427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp436439 : Nat.Prime 436439 := by norm_num
theorem hc1436439 : (K28Cubic.c1 : ZMod 436439) ≠ 0 := by decide
theorem hpExp436439 : ¬ 436439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 436439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp436459 : Nat.Prime 436459 := by norm_num
theorem hc1436459 : (K28Cubic.c1 : ZMod 436459) ≠ 0 := by decide
theorem hpExp436459 : ¬ 436459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 436459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp436477 : Nat.Prime 436477 := by norm_num
theorem hc1436477 : (K28Cubic.c1 : ZMod 436477) ≠ 0 := by decide
theorem hpExp436477 : ¬ 436477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 436477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp436481 : Nat.Prime 436481 := by norm_num
theorem hc1436481 : (K28Cubic.c1 : ZMod 436481) ≠ 0 := by decide
theorem hpExp436481 : ¬ 436481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 436481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp436483 : Nat.Prime 436483 := by norm_num
theorem hc1436483 : (K28Cubic.c1 : ZMod 436483) ≠ 0 := by decide
theorem hpExp436483 : ¬ 436483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 436483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp436507 : Nat.Prime 436507 := by norm_num
theorem hc1436507 : (K28Cubic.c1 : ZMod 436507) ≠ 0 := by decide
theorem hpExp436507 : ¬ 436507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 436507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp436547 : Nat.Prime 436547 := by norm_num
theorem hc1436547 : (K28Cubic.c1 : ZMod 436547) ≠ 0 := by decide
theorem hpExp436547 : ¬ 436547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 436547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp436549 : Nat.Prime 436549 := by norm_num
theorem hc1436549 : (K28Cubic.c1 : ZMod 436549) ≠ 0 := by decide
theorem hpExp436549 : ¬ 436549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 436549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp436591 : Nat.Prime 436591 := by norm_num
theorem hc1436591 : (K28Cubic.c1 : ZMod 436591) ≠ 0 := by decide
theorem hpExp436591 : ¬ 436591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 436591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp436607 : Nat.Prime 436607 := by norm_num
theorem hc1436607 : (K28Cubic.c1 : ZMod 436607) ≠ 0 := by decide
theorem hpExp436607 : ¬ 436607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 436607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp436621 : Nat.Prime 436621 := by norm_num
theorem hc1436621 : (K28Cubic.c1 : ZMod 436621) ≠ 0 := by decide
theorem hpExp436621 : ¬ 436621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 436621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp436649 : Nat.Prime 436649 := by norm_num
theorem hc1436649 : (K28Cubic.c1 : ZMod 436649) ≠ 0 := by decide
theorem hpExp436649 : ¬ 436649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 436649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp436651 : Nat.Prime 436651 := by norm_num
theorem hc1436651 : (K28Cubic.c1 : ZMod 436651) ≠ 0 := by decide
theorem hpExp436651 : ¬ 436651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 436651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp436673 : Nat.Prime 436673 := by norm_num
theorem hc1436673 : (K28Cubic.c1 : ZMod 436673) ≠ 0 := by decide
theorem hpExp436673 : ¬ 436673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 436673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp436693 : Nat.Prime 436693 := by norm_num
theorem hc1436693 : (K28Cubic.c1 : ZMod 436693) ≠ 0 := by decide
theorem hpExp436693 : ¬ 436693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 436693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp436729 : Nat.Prime 436729 := by norm_num
theorem hc1436729 : (K28Cubic.c1 : ZMod 436729) ≠ 0 := by decide
theorem hpExp436729 : ¬ 436729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 436729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp436801 : Nat.Prime 436801 := by norm_num
theorem hc1436801 : (K28Cubic.c1 : ZMod 436801) ≠ 0 := by decide
theorem hpExp436801 : ¬ 436801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 436801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp436811 : Nat.Prime 436811 := by norm_num
theorem hc1436811 : (K28Cubic.c1 : ZMod 436811) ≠ 0 := by decide
theorem hpExp436811 : ¬ 436811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 436811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp436819 : Nat.Prime 436819 := by norm_num
theorem hc1436819 : (K28Cubic.c1 : ZMod 436819) ≠ 0 := by decide
theorem hpExp436819 : ¬ 436819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 436819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp436831 : Nat.Prime 436831 := by norm_num
theorem hc1436831 : (K28Cubic.c1 : ZMod 436831) ≠ 0 := by decide
theorem hpExp436831 : ¬ 436831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 436831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp436853 : Nat.Prime 436853 := by norm_num
theorem hc1436853 : (K28Cubic.c1 : ZMod 436853) ≠ 0 := by decide
theorem hpExp436853 : ¬ 436853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 436853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp436871 : Nat.Prime 436871 := by norm_num
theorem hc1436871 : (K28Cubic.c1 : ZMod 436871) ≠ 0 := by decide
theorem hpExp436871 : ¬ 436871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 436871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp436889 : Nat.Prime 436889 := by norm_num
theorem hc1436889 : (K28Cubic.c1 : ZMod 436889) ≠ 0 := by decide
theorem hpExp436889 : ¬ 436889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 436889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp436913 : Nat.Prime 436913 := by norm_num
theorem hc1436913 : (K28Cubic.c1 : ZMod 436913) ≠ 0 := by decide
theorem hpExp436913 : ¬ 436913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 436913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp436967 : Nat.Prime 436967 := by norm_num
theorem hc1436967 : (K28Cubic.c1 : ZMod 436967) ≠ 0 := by decide
theorem hpExp436967 : ¬ 436967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 436967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp436979 : Nat.Prime 436979 := by norm_num
theorem hc1436979 : (K28Cubic.c1 : ZMod 436979) ≠ 0 := by decide
theorem hpExp436979 : ¬ 436979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 436979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp436993 : Nat.Prime 436993 := by norm_num
theorem hc1436993 : (K28Cubic.c1 : ZMod 436993) ≠ 0 := by decide
theorem hpExp436993 : ¬ 436993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 436993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp436999 : Nat.Prime 436999 := by norm_num
theorem hc1436999 : (K28Cubic.c1 : ZMod 436999) ≠ 0 := by decide
theorem hpExp436999 : ¬ 436999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 436999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp437033 : Nat.Prime 437033 := by norm_num
theorem hc1437033 : (K28Cubic.c1 : ZMod 437033) ≠ 0 := by decide
theorem hpExp437033 : ¬ 437033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 437033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp437071 : Nat.Prime 437071 := by norm_num
theorem hc1437071 : (K28Cubic.c1 : ZMod 437071) ≠ 0 := by decide
theorem hpExp437071 : ¬ 437071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 437071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp437077 : Nat.Prime 437077 := by norm_num
theorem hc1437077 : (K28Cubic.c1 : ZMod 437077) ≠ 0 := by decide
theorem hpExp437077 : ¬ 437077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 437077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp437083 : Nat.Prime 437083 := by norm_num
theorem hc1437083 : (K28Cubic.c1 : ZMod 437083) ≠ 0 := by decide
theorem hpExp437083 : ¬ 437083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 437083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp437111 : Nat.Prime 437111 := by norm_num
theorem hc1437111 : (K28Cubic.c1 : ZMod 437111) ≠ 0 := by decide
theorem hpExp437111 : ¬ 437111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 437111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp437113 : Nat.Prime 437113 := by norm_num
theorem hc1437113 : (K28Cubic.c1 : ZMod 437113) ≠ 0 := by decide
theorem hpExp437113 : ¬ 437113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 437113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp437137 : Nat.Prime 437137 := by norm_num
theorem hc1437137 : (K28Cubic.c1 : ZMod 437137) ≠ 0 := by decide
theorem hpExp437137 : ¬ 437137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 437137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp437141 : Nat.Prime 437141 := by norm_num
theorem hc1437141 : (K28Cubic.c1 : ZMod 437141) ≠ 0 := by decide
theorem hpExp437141 : ¬ 437141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 437141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp437159 : Nat.Prime 437159 := by norm_num
theorem hc1437159 : (K28Cubic.c1 : ZMod 437159) ≠ 0 := by decide
theorem hpExp437159 : ¬ 437159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 437159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp437191 : Nat.Prime 437191 := by norm_num
theorem hc1437191 : (K28Cubic.c1 : ZMod 437191) ≠ 0 := by decide
theorem hpExp437191 : ¬ 437191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 437191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp437201 : Nat.Prime 437201 := by norm_num
theorem hc1437201 : (K28Cubic.c1 : ZMod 437201) ≠ 0 := by decide
theorem hpExp437201 : ¬ 437201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 437201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp437219 : Nat.Prime 437219 := by norm_num
theorem hc1437219 : (K28Cubic.c1 : ZMod 437219) ≠ 0 := by decide
theorem hpExp437219 : ¬ 437219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 437219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp437237 : Nat.Prime 437237 := by norm_num
theorem hc1437237 : (K28Cubic.c1 : ZMod 437237) ≠ 0 := by decide
theorem hpExp437237 : ¬ 437237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 437237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp437243 : Nat.Prime 437243 := by norm_num
theorem hc1437243 : (K28Cubic.c1 : ZMod 437243) ≠ 0 := by decide
theorem hpExp437243 : ¬ 437243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 437243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp437263 : Nat.Prime 437263 := by norm_num
theorem hc1437263 : (K28Cubic.c1 : ZMod 437263) ≠ 0 := by decide
theorem hpExp437263 : ¬ 437263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 437263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp437279 : Nat.Prime 437279 := by norm_num
theorem hc1437279 : (K28Cubic.c1 : ZMod 437279) ≠ 0 := by decide
theorem hpExp437279 : ¬ 437279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 437279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp437293 : Nat.Prime 437293 := by norm_num
theorem hc1437293 : (K28Cubic.c1 : ZMod 437293) ≠ 0 := by decide
theorem hpExp437293 : ¬ 437293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 437293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp437321 : Nat.Prime 437321 := by norm_num
theorem hc1437321 : (K28Cubic.c1 : ZMod 437321) ≠ 0 := by decide
theorem hpExp437321 : ¬ 437321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 437321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp437351 : Nat.Prime 437351 := by norm_num
theorem hc1437351 : (K28Cubic.c1 : ZMod 437351) ≠ 0 := by decide
theorem hpExp437351 : ¬ 437351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 437351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp437357 : Nat.Prime 437357 := by norm_num
theorem hc1437357 : (K28Cubic.c1 : ZMod 437357) ≠ 0 := by decide
theorem hpExp437357 : ¬ 437357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 437357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp437363 : Nat.Prime 437363 := by norm_num
theorem hc1437363 : (K28Cubic.c1 : ZMod 437363) ≠ 0 := by decide
theorem hpExp437363 : ¬ 437363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 437363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp437389 : Nat.Prime 437389 := by norm_num
theorem hc1437389 : (K28Cubic.c1 : ZMod 437389) ≠ 0 := by decide
theorem hpExp437389 : ¬ 437389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 437389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp437413 : Nat.Prime 437413 := by norm_num
theorem hc1437413 : (K28Cubic.c1 : ZMod 437413) ≠ 0 := by decide
theorem hpExp437413 : ¬ 437413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 437413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp437471 : Nat.Prime 437471 := by norm_num
theorem hc1437471 : (K28Cubic.c1 : ZMod 437471) ≠ 0 := by decide
theorem hpExp437471 : ¬ 437471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 437471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp437473 : Nat.Prime 437473 := by norm_num
theorem hc1437473 : (K28Cubic.c1 : ZMod 437473) ≠ 0 := by decide
theorem hpExp437473 : ¬ 437473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 437473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp437497 : Nat.Prime 437497 := by norm_num
theorem hc1437497 : (K28Cubic.c1 : ZMod 437497) ≠ 0 := by decide
theorem hpExp437497 : ¬ 437497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 437497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp437501 : Nat.Prime 437501 := by norm_num
theorem hc1437501 : (K28Cubic.c1 : ZMod 437501) ≠ 0 := by decide
theorem hpExp437501 : ¬ 437501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 437501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp437509 : Nat.Prime 437509 := by norm_num
theorem hc1437509 : (K28Cubic.c1 : ZMod 437509) ≠ 0 := by decide
theorem hpExp437509 : ¬ 437509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 437509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp437533 : Nat.Prime 437533 := by norm_num
theorem hc1437533 : (K28Cubic.c1 : ZMod 437533) ≠ 0 := by decide
theorem hpExp437533 : ¬ 437533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 437533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp437543 : Nat.Prime 437543 := by norm_num
theorem hc1437543 : (K28Cubic.c1 : ZMod 437543) ≠ 0 := by decide
theorem hpExp437543 : ¬ 437543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 437543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp437557 : Nat.Prime 437557 := by norm_num
theorem hc1437557 : (K28Cubic.c1 : ZMod 437557) ≠ 0 := by decide
theorem hpExp437557 : ¬ 437557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 437557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp437587 : Nat.Prime 437587 := by norm_num
theorem hc1437587 : (K28Cubic.c1 : ZMod 437587) ≠ 0 := by decide
theorem hpExp437587 : ¬ 437587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 437587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp437629 : Nat.Prime 437629 := by norm_num
theorem hc1437629 : (K28Cubic.c1 : ZMod 437629) ≠ 0 := by decide
theorem hpExp437629 : ¬ 437629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 437629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp437641 : Nat.Prime 437641 := by norm_num
theorem hc1437641 : (K28Cubic.c1 : ZMod 437641) ≠ 0 := by decide
theorem hpExp437641 : ¬ 437641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 437641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp437677 : Nat.Prime 437677 := by norm_num
theorem hc1437677 : (K28Cubic.c1 : ZMod 437677) ≠ 0 := by decide
theorem hpExp437677 : ¬ 437677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 437677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp437681 : Nat.Prime 437681 := by norm_num
theorem hc1437681 : (K28Cubic.c1 : ZMod 437681) ≠ 0 := by decide
theorem hpExp437681 : ¬ 437681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 437681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp437693 : Nat.Prime 437693 := by norm_num
theorem hc1437693 : (K28Cubic.c1 : ZMod 437693) ≠ 0 := by decide
theorem hpExp437693 : ¬ 437693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 437693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp437719 : Nat.Prime 437719 := by norm_num
theorem hc1437719 : (K28Cubic.c1 : ZMod 437719) ≠ 0 := by decide
theorem hpExp437719 : ¬ 437719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 437719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp437729 : Nat.Prime 437729 := by norm_num
theorem hc1437729 : (K28Cubic.c1 : ZMod 437729) ≠ 0 := by decide
theorem hpExp437729 : ¬ 437729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 437729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp437753 : Nat.Prime 437753 := by norm_num
theorem hc1437753 : (K28Cubic.c1 : ZMod 437753) ≠ 0 := by decide
theorem hpExp437753 : ¬ 437753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 437753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp437771 : Nat.Prime 437771 := by norm_num
theorem hc1437771 : (K28Cubic.c1 : ZMod 437771) ≠ 0 := by decide
theorem hpExp437771 : ¬ 437771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 437771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp437809 : Nat.Prime 437809 := by norm_num
theorem hc1437809 : (K28Cubic.c1 : ZMod 437809) ≠ 0 := by decide
theorem hpExp437809 : ¬ 437809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 437809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp437819 : Nat.Prime 437819 := by norm_num
theorem hc1437819 : (K28Cubic.c1 : ZMod 437819) ≠ 0 := by decide
theorem hpExp437819 : ¬ 437819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 437819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp437837 : Nat.Prime 437837 := by norm_num
theorem hc1437837 : (K28Cubic.c1 : ZMod 437837) ≠ 0 := by decide
theorem hpExp437837 : ¬ 437837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 437837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp437849 : Nat.Prime 437849 := by norm_num
theorem hc1437849 : (K28Cubic.c1 : ZMod 437849) ≠ 0 := by decide
theorem hpExp437849 : ¬ 437849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 437849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp437861 : Nat.Prime 437861 := by norm_num
theorem hc1437861 : (K28Cubic.c1 : ZMod 437861) ≠ 0 := by decide
theorem hpExp437861 : ¬ 437861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 437861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp437867 : Nat.Prime 437867 := by norm_num
theorem hc1437867 : (K28Cubic.c1 : ZMod 437867) ≠ 0 := by decide
theorem hpExp437867 : ¬ 437867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 437867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp437881 : Nat.Prime 437881 := by norm_num
theorem hc1437881 : (K28Cubic.c1 : ZMod 437881) ≠ 0 := by decide
theorem hpExp437881 : ¬ 437881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 437881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp437947 : Nat.Prime 437947 := by norm_num
theorem hc1437947 : (K28Cubic.c1 : ZMod 437947) ≠ 0 := by decide
theorem hpExp437947 : ¬ 437947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 437947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp437953 : Nat.Prime 437953 := by norm_num
theorem hc1437953 : (K28Cubic.c1 : ZMod 437953) ≠ 0 := by decide
theorem hpExp437953 : ¬ 437953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 437953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp437959 : Nat.Prime 437959 := by norm_num
theorem hc1437959 : (K28Cubic.c1 : ZMod 437959) ≠ 0 := by decide
theorem hpExp437959 : ¬ 437959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 437959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp437977 : Nat.Prime 437977 := by norm_num
theorem hc1437977 : (K28Cubic.c1 : ZMod 437977) ≠ 0 := by decide
theorem hpExp437977 : ¬ 437977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 437977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp438001 : Nat.Prime 438001 := by norm_num
theorem hc1438001 : (K28Cubic.c1 : ZMod 438001) ≠ 0 := by decide
theorem hpExp438001 : ¬ 438001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 438001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp438017 : Nat.Prime 438017 := by norm_num
theorem hc1438017 : (K28Cubic.c1 : ZMod 438017) ≠ 0 := by decide
theorem hpExp438017 : ¬ 438017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 438017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp438047 : Nat.Prime 438047 := by norm_num
theorem hc1438047 : (K28Cubic.c1 : ZMod 438047) ≠ 0 := by decide
theorem hpExp438047 : ¬ 438047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 438047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp438133 : Nat.Prime 438133 := by norm_num
theorem hc1438133 : (K28Cubic.c1 : ZMod 438133) ≠ 0 := by decide
theorem hpExp438133 : ¬ 438133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 438133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp438143 : Nat.Prime 438143 := by norm_num
theorem hc1438143 : (K28Cubic.c1 : ZMod 438143) ≠ 0 := by decide
theorem hpExp438143 : ¬ 438143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 438143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp438169 : Nat.Prime 438169 := by norm_num
theorem hc1438169 : (K28Cubic.c1 : ZMod 438169) ≠ 0 := by decide
theorem hpExp438169 : ¬ 438169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 438169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp438211 : Nat.Prime 438211 := by norm_num
theorem hc1438211 : (K28Cubic.c1 : ZMod 438211) ≠ 0 := by decide
theorem hpExp438211 : ¬ 438211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 438211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp438253 : Nat.Prime 438253 := by norm_num
theorem hc1438253 : (K28Cubic.c1 : ZMod 438253) ≠ 0 := by decide
theorem hpExp438253 : ¬ 438253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 438253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp438259 : Nat.Prime 438259 := by norm_num
theorem hc1438259 : (K28Cubic.c1 : ZMod 438259) ≠ 0 := by decide
theorem hpExp438259 : ¬ 438259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 438259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp438281 : Nat.Prime 438281 := by norm_num
theorem hc1438281 : (K28Cubic.c1 : ZMod 438281) ≠ 0 := by decide
theorem hpExp438281 : ¬ 438281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 438281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp438301 : Nat.Prime 438301 := by norm_num
theorem hc1438301 : (K28Cubic.c1 : ZMod 438301) ≠ 0 := by decide
theorem hpExp438301 : ¬ 438301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 438301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp438313 : Nat.Prime 438313 := by norm_num
theorem hc1438313 : (K28Cubic.c1 : ZMod 438313) ≠ 0 := by decide
theorem hpExp438313 : ¬ 438313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 438313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp438329 : Nat.Prime 438329 := by norm_num
theorem hc1438329 : (K28Cubic.c1 : ZMod 438329) ≠ 0 := by decide
theorem hpExp438329 : ¬ 438329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 438329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp438377 : Nat.Prime 438377 := by norm_num
theorem hc1438377 : (K28Cubic.c1 : ZMod 438377) ≠ 0 := by decide
theorem hpExp438377 : ¬ 438377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 438377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp438391 : Nat.Prime 438391 := by norm_num
theorem hc1438391 : (K28Cubic.c1 : ZMod 438391) ≠ 0 := by decide
theorem hpExp438391 : ¬ 438391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 438391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp438401 : Nat.Prime 438401 := by norm_num
theorem hc1438401 : (K28Cubic.c1 : ZMod 438401) ≠ 0 := by decide
theorem hpExp438401 : ¬ 438401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 438401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp438439 : Nat.Prime 438439 := by norm_num
theorem hc1438439 : (K28Cubic.c1 : ZMod 438439) ≠ 0 := by decide
theorem hpExp438439 : ¬ 438439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 438439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp438479 : Nat.Prime 438479 := by norm_num
theorem hc1438479 : (K28Cubic.c1 : ZMod 438479) ≠ 0 := by decide
theorem hpExp438479 : ¬ 438479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 438479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp438517 : Nat.Prime 438517 := by norm_num
theorem hc1438517 : (K28Cubic.c1 : ZMod 438517) ≠ 0 := by decide
theorem hpExp438517 : ¬ 438517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 438517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp438521 : Nat.Prime 438521 := by norm_num
theorem hc1438521 : (K28Cubic.c1 : ZMod 438521) ≠ 0 := by decide
theorem hpExp438521 : ¬ 438521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 438521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp438533 : Nat.Prime 438533 := by norm_num
theorem hc1438533 : (K28Cubic.c1 : ZMod 438533) ≠ 0 := by decide
theorem hpExp438533 : ¬ 438533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 438533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp438551 : Nat.Prime 438551 := by norm_num
theorem hc1438551 : (K28Cubic.c1 : ZMod 438551) ≠ 0 := by decide
theorem hpExp438551 : ¬ 438551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 438551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp438589 : Nat.Prime 438589 := by norm_num
theorem hc1438589 : (K28Cubic.c1 : ZMod 438589) ≠ 0 := by decide
theorem hpExp438589 : ¬ 438589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 438589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp438611 : Nat.Prime 438611 := by norm_num
theorem hc1438611 : (K28Cubic.c1 : ZMod 438611) ≠ 0 := by decide
theorem hpExp438611 : ¬ 438611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 438611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp438623 : Nat.Prime 438623 := by norm_num
theorem hc1438623 : (K28Cubic.c1 : ZMod 438623) ≠ 0 := by decide
theorem hpExp438623 : ¬ 438623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 438623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp438631 : Nat.Prime 438631 := by norm_num
theorem hc1438631 : (K28Cubic.c1 : ZMod 438631) ≠ 0 := by decide
theorem hpExp438631 : ¬ 438631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 438631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp438637 : Nat.Prime 438637 := by norm_num
theorem hc1438637 : (K28Cubic.c1 : ZMod 438637) ≠ 0 := by decide
theorem hpExp438637 : ¬ 438637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 438637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp438667 : Nat.Prime 438667 := by norm_num
theorem hc1438667 : (K28Cubic.c1 : ZMod 438667) ≠ 0 := by decide
theorem hpExp438667 : ¬ 438667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 438667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp438707 : Nat.Prime 438707 := by norm_num
theorem hc1438707 : (K28Cubic.c1 : ZMod 438707) ≠ 0 := by decide
theorem hpExp438707 : ¬ 438707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 438707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp438721 : Nat.Prime 438721 := by norm_num
theorem hc1438721 : (K28Cubic.c1 : ZMod 438721) ≠ 0 := by decide
theorem hpExp438721 : ¬ 438721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 438721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp438733 : Nat.Prime 438733 := by norm_num
theorem hc1438733 : (K28Cubic.c1 : ZMod 438733) ≠ 0 := by decide
theorem hpExp438733 : ¬ 438733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 438733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp438761 : Nat.Prime 438761 := by norm_num
theorem hc1438761 : (K28Cubic.c1 : ZMod 438761) ≠ 0 := by decide
theorem hpExp438761 : ¬ 438761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 438761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp438769 : Nat.Prime 438769 := by norm_num
theorem hc1438769 : (K28Cubic.c1 : ZMod 438769) ≠ 0 := by decide
theorem hpExp438769 : ¬ 438769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 438769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp438793 : Nat.Prime 438793 := by norm_num
theorem hc1438793 : (K28Cubic.c1 : ZMod 438793) ≠ 0 := by decide
theorem hpExp438793 : ¬ 438793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 438793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp438827 : Nat.Prime 438827 := by norm_num
theorem hc1438827 : (K28Cubic.c1 : ZMod 438827) ≠ 0 := by decide
theorem hpExp438827 : ¬ 438827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 438827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp438869 : Nat.Prime 438869 := by norm_num
theorem hc1438869 : (K28Cubic.c1 : ZMod 438869) ≠ 0 := by decide
theorem hpExp438869 : ¬ 438869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 438869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp438877 : Nat.Prime 438877 := by norm_num
theorem hc1438877 : (K28Cubic.c1 : ZMod 438877) ≠ 0 := by decide
theorem hpExp438877 : ¬ 438877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 438877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp438899 : Nat.Prime 438899 := by norm_num
theorem hc1438899 : (K28Cubic.c1 : ZMod 438899) ≠ 0 := by decide
theorem hpExp438899 : ¬ 438899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 438899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp438913 : Nat.Prime 438913 := by norm_num
theorem hc1438913 : (K28Cubic.c1 : ZMod 438913) ≠ 0 := by decide
theorem hpExp438913 : ¬ 438913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 438913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp438937 : Nat.Prime 438937 := by norm_num
theorem hc1438937 : (K28Cubic.c1 : ZMod 438937) ≠ 0 := by decide
theorem hpExp438937 : ¬ 438937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 438937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp438953 : Nat.Prime 438953 := by norm_num
theorem hc1438953 : (K28Cubic.c1 : ZMod 438953) ≠ 0 := by decide
theorem hpExp438953 : ¬ 438953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 438953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp438961 : Nat.Prime 438961 := by norm_num
theorem hc1438961 : (K28Cubic.c1 : ZMod 438961) ≠ 0 := by decide
theorem hpExp438961 : ¬ 438961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 438961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp438983 : Nat.Prime 438983 := by norm_num
theorem hc1438983 : (K28Cubic.c1 : ZMod 438983) ≠ 0 := by decide
theorem hpExp438983 : ¬ 438983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 438983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp438989 : Nat.Prime 438989 := by norm_num
theorem hc1438989 : (K28Cubic.c1 : ZMod 438989) ≠ 0 := by decide
theorem hpExp438989 : ¬ 438989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 438989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp439007 : Nat.Prime 439007 := by norm_num
theorem hc1439007 : (K28Cubic.c1 : ZMod 439007) ≠ 0 := by decide
theorem hpExp439007 : ¬ 439007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 439007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp439009 : Nat.Prime 439009 := by norm_num
theorem hc1439009 : (K28Cubic.c1 : ZMod 439009) ≠ 0 := by decide
theorem hpExp439009 : ¬ 439009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 439009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp439063 : Nat.Prime 439063 := by norm_num
theorem hc1439063 : (K28Cubic.c1 : ZMod 439063) ≠ 0 := by decide
theorem hpExp439063 : ¬ 439063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 439063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp439081 : Nat.Prime 439081 := by norm_num
theorem hc1439081 : (K28Cubic.c1 : ZMod 439081) ≠ 0 := by decide
theorem hpExp439081 : ¬ 439081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 439081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp439133 : Nat.Prime 439133 := by norm_num
theorem hc1439133 : (K28Cubic.c1 : ZMod 439133) ≠ 0 := by decide
theorem hpExp439133 : ¬ 439133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 439133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp439163 : Nat.Prime 439163 := by norm_num
theorem hc1439163 : (K28Cubic.c1 : ZMod 439163) ≠ 0 := by decide
theorem hpExp439163 : ¬ 439163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 439163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp439183 : Nat.Prime 439183 := by norm_num
theorem hc1439183 : (K28Cubic.c1 : ZMod 439183) ≠ 0 := by decide
theorem hpExp439183 : ¬ 439183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 439183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp439199 : Nat.Prime 439199 := by norm_num
theorem hc1439199 : (K28Cubic.c1 : ZMod 439199) ≠ 0 := by decide
theorem hpExp439199 : ¬ 439199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 439199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp439217 : Nat.Prime 439217 := by norm_num
theorem hc1439217 : (K28Cubic.c1 : ZMod 439217) ≠ 0 := by decide
theorem hpExp439217 : ¬ 439217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 439217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp439253 : Nat.Prime 439253 := by norm_num
theorem hc1439253 : (K28Cubic.c1 : ZMod 439253) ≠ 0 := by decide
theorem hpExp439253 : ¬ 439253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 439253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp439289 : Nat.Prime 439289 := by norm_num
theorem hc1439289 : (K28Cubic.c1 : ZMod 439289) ≠ 0 := by decide
theorem hpExp439289 : ¬ 439289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 439289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp439339 : Nat.Prime 439339 := by norm_num
theorem hc1439339 : (K28Cubic.c1 : ZMod 439339) ≠ 0 := by decide
theorem hpExp439339 : ¬ 439339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 439339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp439349 : Nat.Prime 439349 := by norm_num
theorem hc1439349 : (K28Cubic.c1 : ZMod 439349) ≠ 0 := by decide
theorem hpExp439349 : ¬ 439349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 439349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp439357 : Nat.Prime 439357 := by norm_num
theorem hc1439357 : (K28Cubic.c1 : ZMod 439357) ≠ 0 := by decide
theorem hpExp439357 : ¬ 439357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 439357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp439367 : Nat.Prime 439367 := by norm_num
theorem hc1439367 : (K28Cubic.c1 : ZMod 439367) ≠ 0 := by decide
theorem hpExp439367 : ¬ 439367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 439367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp439421 : Nat.Prime 439421 := by norm_num
theorem hc1439421 : (K28Cubic.c1 : ZMod 439421) ≠ 0 := by decide
theorem hpExp439421 : ¬ 439421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 439421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp439427 : Nat.Prime 439427 := by norm_num
theorem hc1439427 : (K28Cubic.c1 : ZMod 439427) ≠ 0 := by decide
theorem hpExp439427 : ¬ 439427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 439427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp439429 : Nat.Prime 439429 := by norm_num
theorem hc1439429 : (K28Cubic.c1 : ZMod 439429) ≠ 0 := by decide
theorem hpExp439429 : ¬ 439429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 439429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp439441 : Nat.Prime 439441 := by norm_num
theorem hc1439441 : (K28Cubic.c1 : ZMod 439441) ≠ 0 := by decide
theorem hpExp439441 : ¬ 439441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 439441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp439459 : Nat.Prime 439459 := by norm_num
theorem hc1439459 : (K28Cubic.c1 : ZMod 439459) ≠ 0 := by decide
theorem hpExp439459 : ¬ 439459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 439459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp439463 : Nat.Prime 439463 := by norm_num
theorem hc1439463 : (K28Cubic.c1 : ZMod 439463) ≠ 0 := by decide
theorem hpExp439463 : ¬ 439463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 439463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp439471 : Nat.Prime 439471 := by norm_num
theorem hc1439471 : (K28Cubic.c1 : ZMod 439471) ≠ 0 := by decide
theorem hpExp439471 : ¬ 439471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 439471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp439511 : Nat.Prime 439511 := by norm_num
theorem hc1439511 : (K28Cubic.c1 : ZMod 439511) ≠ 0 := by decide
theorem hpExp439511 : ¬ 439511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 439511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp439541 : Nat.Prime 439541 := by norm_num
theorem hc1439541 : (K28Cubic.c1 : ZMod 439541) ≠ 0 := by decide
theorem hpExp439541 : ¬ 439541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 439541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp439559 : Nat.Prime 439559 := by norm_num
theorem hc1439559 : (K28Cubic.c1 : ZMod 439559) ≠ 0 := by decide
theorem hpExp439559 : ¬ 439559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 439559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp439573 : Nat.Prime 439573 := by norm_num
theorem hc1439573 : (K28Cubic.c1 : ZMod 439573) ≠ 0 := by decide
theorem hpExp439573 : ¬ 439573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 439573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp439577 : Nat.Prime 439577 := by norm_num
theorem hc1439577 : (K28Cubic.c1 : ZMod 439577) ≠ 0 := by decide
theorem hpExp439577 : ¬ 439577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 439577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp439601 : Nat.Prime 439601 := by norm_num
theorem hc1439601 : (K28Cubic.c1 : ZMod 439601) ≠ 0 := by decide
theorem hpExp439601 : ¬ 439601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 439601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp439613 : Nat.Prime 439613 := by norm_num
theorem hc1439613 : (K28Cubic.c1 : ZMod 439613) ≠ 0 := by decide
theorem hpExp439613 : ¬ 439613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 439613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp439631 : Nat.Prime 439631 := by norm_num
theorem hc1439631 : (K28Cubic.c1 : ZMod 439631) ≠ 0 := by decide
theorem hpExp439631 : ¬ 439631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 439631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp439639 : Nat.Prime 439639 := by norm_num
theorem hc1439639 : (K28Cubic.c1 : ZMod 439639) ≠ 0 := by decide
theorem hpExp439639 : ¬ 439639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 439639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp439661 : Nat.Prime 439661 := by norm_num
theorem hc1439661 : (K28Cubic.c1 : ZMod 439661) ≠ 0 := by decide
theorem hpExp439661 : ¬ 439661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 439661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp439687 : Nat.Prime 439687 := by norm_num
theorem hc1439687 : (K28Cubic.c1 : ZMod 439687) ≠ 0 := by decide
theorem hpExp439687 : ¬ 439687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 439687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp439697 : Nat.Prime 439697 := by norm_num
theorem hc1439697 : (K28Cubic.c1 : ZMod 439697) ≠ 0 := by decide
theorem hpExp439697 : ¬ 439697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 439697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp439709 : Nat.Prime 439709 := by norm_num
theorem hc1439709 : (K28Cubic.c1 : ZMod 439709) ≠ 0 := by decide
theorem hpExp439709 : ¬ 439709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 439709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp439723 : Nat.Prime 439723 := by norm_num
theorem hc1439723 : (K28Cubic.c1 : ZMod 439723) ≠ 0 := by decide
theorem hpExp439723 : ¬ 439723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 439723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp439729 : Nat.Prime 439729 := by norm_num
theorem hc1439729 : (K28Cubic.c1 : ZMod 439729) ≠ 0 := by decide
theorem hpExp439729 : ¬ 439729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 439729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp439759 : Nat.Prime 439759 := by norm_num
theorem hc1439759 : (K28Cubic.c1 : ZMod 439759) ≠ 0 := by decide
theorem hpExp439759 : ¬ 439759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 439759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp439763 : Nat.Prime 439763 := by norm_num
theorem hc1439763 : (K28Cubic.c1 : ZMod 439763) ≠ 0 := by decide
theorem hpExp439763 : ¬ 439763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 439763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp439771 : Nat.Prime 439771 := by norm_num
theorem hc1439771 : (K28Cubic.c1 : ZMod 439771) ≠ 0 := by decide
theorem hpExp439771 : ¬ 439771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 439771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp439787 : Nat.Prime 439787 := by norm_num
theorem hc1439787 : (K28Cubic.c1 : ZMod 439787) ≠ 0 := by decide
theorem hpExp439787 : ¬ 439787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 439787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp439799 : Nat.Prime 439799 := by norm_num
theorem hc1439799 : (K28Cubic.c1 : ZMod 439799) ≠ 0 := by decide
theorem hpExp439799 : ¬ 439799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 439799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp439853 : Nat.Prime 439853 := by norm_num
theorem hc1439853 : (K28Cubic.c1 : ZMod 439853) ≠ 0 := by decide
theorem hpExp439853 : ¬ 439853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 439853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp439861 : Nat.Prime 439861 := by norm_num
theorem hc1439861 : (K28Cubic.c1 : ZMod 439861) ≠ 0 := by decide
theorem hpExp439861 : ¬ 439861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 439861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp439883 : Nat.Prime 439883 := by norm_num
theorem hc1439883 : (K28Cubic.c1 : ZMod 439883) ≠ 0 := by decide
theorem hpExp439883 : ¬ 439883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 439883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp439949 : Nat.Prime 439949 := by norm_num
theorem hc1439949 : (K28Cubic.c1 : ZMod 439949) ≠ 0 := by decide
theorem hpExp439949 : ¬ 439949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 439949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block36608

/-- Raw-root certificates 36608 through 36863; original columns are stored explicitly. -/
def cert36608 : Fin 256 → RootCert := ![
  { original := ⟨36625, by norm_num⟩, p := 436283, hp := Block36608.hp436283, r := 141555, t := 226028, hrt := by decide, hc1 := Block36608.hc1436283, hpExp := Block36608.hpExp436283, ht := by decide },
  { original := ⟨36626, by norm_num⟩, p := 436283, hp := Block36608.hp436283, r := 163794, t := 42866, hrt := by decide, hc1 := Block36608.hc1436283, hpExp := Block36608.hpExp436283, ht := by decide },
  { original := ⟨36627, by norm_num⟩, p := 436291, hp := Block36608.hp436291, r := 136333, t := 2676, hrt := by decide, hc1 := Block36608.hc1436291, hpExp := Block36608.hpExp436291, ht := by decide },
  { original := ⟨36628, by norm_num⟩, p := 436343, hp := Block36608.hp436343, r := 48013, t := 233187, hrt := by decide, hc1 := Block36608.hc1436343, hpExp := Block36608.hpExp436343, ht := by decide },
  { original := ⟨36629, by norm_num⟩, p := 436357, hp := Block36608.hp436357, r := 431496, t := 283800, hrt := by decide, hc1 := Block36608.hc1436357, hpExp := Block36608.hpExp436357, ht := by decide },
  { original := ⟨36630, by norm_num⟩, p := 436399, hp := Block36608.hp436399, r := 98330, t := 89813, hrt := by decide, hc1 := Block36608.hc1436399, hpExp := Block36608.hpExp436399, ht := by decide },
  { original := ⟨36631, by norm_num⟩, p := 436417, hp := Block36608.hp436417, r := 76214, t := 376354, hrt := by decide, hc1 := Block36608.hc1436417, hpExp := Block36608.hpExp436417, ht := by decide },
  { original := ⟨36632, by norm_num⟩, p := 436417, hp := Block36608.hp436417, r := 256003, t := 428642, hrt := by decide, hc1 := Block36608.hc1436417, hpExp := Block36608.hpExp436417, ht := by decide },
  { original := ⟨36633, by norm_num⟩, p := 436417, hp := Block36608.hp436417, r := 315204, t := 67838, hrt := by decide, hc1 := Block36608.hc1436417, hpExp := Block36608.hpExp436417, ht := by decide },
  { original := ⟨36634, by norm_num⟩, p := 436427, hp := Block36608.hp436427, r := 208747, t := 27094, hrt := by decide, hc1 := Block36608.hc1436427, hpExp := Block36608.hpExp436427, ht := by decide },
  { original := ⟨36635, by norm_num⟩, p := 436439, hp := Block36608.hp436439, r := 276665, t := 151058, hrt := by decide, hc1 := Block36608.hc1436439, hpExp := Block36608.hpExp436439, ht := by decide },
  { original := ⟨36636, by norm_num⟩, p := 436459, hp := Block36608.hp436459, r := 362268, t := 122687, hrt := by decide, hc1 := Block36608.hc1436459, hpExp := Block36608.hpExp436459, ht := by decide },
  { original := ⟨36637, by norm_num⟩, p := 436477, hp := Block36608.hp436477, r := 371318, t := 150763, hrt := by decide, hc1 := Block36608.hc1436477, hpExp := Block36608.hpExp436477, ht := by decide },
  { original := ⟨36638, by norm_num⟩, p := 436481, hp := Block36608.hp436481, r := 111754, t := 194276, hrt := by decide, hc1 := Block36608.hc1436481, hpExp := Block36608.hpExp436481, ht := by decide },
  { original := ⟨36639, by norm_num⟩, p := 436483, hp := Block36608.hp436483, r := 353667, t := 308601, hrt := by decide, hc1 := Block36608.hc1436483, hpExp := Block36608.hpExp436483, ht := by decide },
  { original := ⟨36640, by norm_num⟩, p := 436507, hp := Block36608.hp436507, r := 38793, t := 98566, hrt := by decide, hc1 := Block36608.hc1436507, hpExp := Block36608.hpExp436507, ht := by decide },
  { original := ⟨36641, by norm_num⟩, p := 436547, hp := Block36608.hp436547, r := 48177, t := 12984, hrt := by decide, hc1 := Block36608.hc1436547, hpExp := Block36608.hpExp436547, ht := by decide },
  { original := ⟨36642, by norm_num⟩, p := 436547, hp := Block36608.hp436547, r := 92666, t := 109128, hrt := by decide, hc1 := Block36608.hc1436547, hpExp := Block36608.hpExp436547, ht := by decide },
  { original := ⟨36643, by norm_num⟩, p := 436547, hp := Block36608.hp436547, r := 383961, t := 314435, hrt := by decide, hc1 := Block36608.hc1436547, hpExp := Block36608.hpExp436547, ht := by decide },
  { original := ⟨36644, by norm_num⟩, p := 436549, hp := Block36608.hp436549, r := 198732, t := 287557, hrt := by decide, hc1 := Block36608.hc1436549, hpExp := Block36608.hpExp436549, ht := by decide },
  { original := ⟨36645, by norm_num⟩, p := 436549, hp := Block36608.hp436549, r := 399515, t := 233466, hrt := by decide, hc1 := Block36608.hc1436549, hpExp := Block36608.hpExp436549, ht := by decide },
  { original := ⟨36646, by norm_num⟩, p := 436549, hp := Block36608.hp436549, r := 423726, t := 352075, hrt := by decide, hc1 := Block36608.hc1436549, hpExp := Block36608.hpExp436549, ht := by decide },
  { original := ⟨36647, by norm_num⟩, p := 436591, hp := Block36608.hp436591, r := 96977, t := 398895, hrt := by decide, hc1 := Block36608.hc1436591, hpExp := Block36608.hpExp436591, ht := by decide },
  { original := ⟨36648, by norm_num⟩, p := 436607, hp := Block36608.hp436607, r := 166714, t := 328458, hrt := by decide, hc1 := Block36608.hc1436607, hpExp := Block36608.hpExp436607, ht := by decide },
  { original := ⟨36649, by norm_num⟩, p := 436621, hp := Block36608.hp436621, r := 388103, t := 323416, hrt := by decide, hc1 := Block36608.hc1436621, hpExp := Block36608.hpExp436621, ht := by decide },
  { original := ⟨36650, by norm_num⟩, p := 436649, hp := Block36608.hp436649, r := 172892, t := 294961, hrt := by decide, hc1 := Block36608.hc1436649, hpExp := Block36608.hpExp436649, ht := by decide },
  { original := ⟨36651, by norm_num⟩, p := 436651, hp := Block36608.hp436651, r := 141980, t := 39385, hrt := by decide, hc1 := Block36608.hc1436651, hpExp := Block36608.hpExp436651, ht := by decide },
  { original := ⟨36652, by norm_num⟩, p := 436651, hp := Block36608.hp436651, r := 371346, t := 241701, hrt := by decide, hc1 := Block36608.hc1436651, hpExp := Block36608.hpExp436651, ht := by decide },
  { original := ⟨36653, by norm_num⟩, p := 436651, hp := Block36608.hp436651, r := 426697, t := 155565, hrt := by decide, hc1 := Block36608.hc1436651, hpExp := Block36608.hpExp436651, ht := by decide },
  { original := ⟨36654, by norm_num⟩, p := 436673, hp := Block36608.hp436673, r := 21921, t := 32120, hrt := by decide, hc1 := Block36608.hc1436673, hpExp := Block36608.hpExp436673, ht := by decide },
  { original := ⟨36655, by norm_num⟩, p := 436673, hp := Block36608.hp436673, r := 289824, t := 415181, hrt := by decide, hc1 := Block36608.hc1436673, hpExp := Block36608.hpExp436673, ht := by decide },
  { original := ⟨36656, by norm_num⟩, p := 436673, hp := Block36608.hp436673, r := 343409, t := 426045, hrt := by decide, hc1 := Block36608.hc1436673, hpExp := Block36608.hpExp436673, ht := by decide },
  { original := ⟨36657, by norm_num⟩, p := 436693, hp := Block36608.hp436693, r := 220806, t := 160184, hrt := by decide, hc1 := Block36608.hc1436693, hpExp := Block36608.hpExp436693, ht := by decide },
  { original := ⟨36658, by norm_num⟩, p := 436729, hp := Block36608.hp436729, r := 171079, t := 123817, hrt := by decide, hc1 := Block36608.hc1436729, hpExp := Block36608.hpExp436729, ht := by decide },
  { original := ⟨36659, by norm_num⟩, p := 436801, hp := Block36608.hp436801, r := 16379, t := 276165, hrt := by decide, hc1 := Block36608.hc1436801, hpExp := Block36608.hpExp436801, ht := by decide },
  { original := ⟨36660, by norm_num⟩, p := 436811, hp := Block36608.hp436811, r := 37344, t := 388009, hrt := by decide, hc1 := Block36608.hc1436811, hpExp := Block36608.hpExp436811, ht := by decide },
  { original := ⟨36661, by norm_num⟩, p := 436819, hp := Block36608.hp436819, r := 205468, t := 342661, hrt := by decide, hc1 := Block36608.hc1436819, hpExp := Block36608.hpExp436819, ht := by decide },
  { original := ⟨36662, by norm_num⟩, p := 436831, hp := Block36608.hp436831, r := 242200, t := 319558, hrt := by decide, hc1 := Block36608.hc1436831, hpExp := Block36608.hpExp436831, ht := by decide },
  { original := ⟨36663, by norm_num⟩, p := 436853, hp := Block36608.hp436853, r := 401193, t := 414188, hrt := by decide, hc1 := Block36608.hc1436853, hpExp := Block36608.hpExp436853, ht := by decide },
  { original := ⟨36664, by norm_num⟩, p := 436871, hp := Block36608.hp436871, r := 324266, t := 15936, hrt := by decide, hc1 := Block36608.hc1436871, hpExp := Block36608.hpExp436871, ht := by decide },
  { original := ⟨36665, by norm_num⟩, p := 436889, hp := Block36608.hp436889, r := 53318, t := 304858, hrt := by decide, hc1 := Block36608.hc1436889, hpExp := Block36608.hpExp436889, ht := by decide },
  { original := ⟨36666, by norm_num⟩, p := 436889, hp := Block36608.hp436889, r := 82801, t := 133094, hrt := by decide, hc1 := Block36608.hc1436889, hpExp := Block36608.hpExp436889, ht := by decide },
  { original := ⟨36667, by norm_num⟩, p := 436889, hp := Block36608.hp436889, r := 393506, t := 435826, hrt := by decide, hc1 := Block36608.hc1436889, hpExp := Block36608.hpExp436889, ht := by decide },
  { original := ⟨36668, by norm_num⟩, p := 436913, hp := Block36608.hp436913, r := 233351, t := 70284, hrt := by decide, hc1 := Block36608.hc1436913, hpExp := Block36608.hpExp436913, ht := by decide },
  { original := ⟨36669, by norm_num⟩, p := 436967, hp := Block36608.hp436967, r := 13191, t := 369517, hrt := by decide, hc1 := Block36608.hc1436967, hpExp := Block36608.hpExp436967, ht := by decide },
  { original := ⟨36670, by norm_num⟩, p := 436967, hp := Block36608.hp436967, r := 30244, t := 231480, hrt := by decide, hc1 := Block36608.hc1436967, hpExp := Block36608.hpExp436967, ht := by decide },
  { original := ⟨36671, by norm_num⟩, p := 436967, hp := Block36608.hp436967, r := 204845, t := 272937, hrt := by decide, hc1 := Block36608.hc1436967, hpExp := Block36608.hpExp436967, ht := by decide },
  { original := ⟨36672, by norm_num⟩, p := 436979, hp := Block36608.hp436979, r := 179011, t := 300846, hrt := by decide, hc1 := Block36608.hc1436979, hpExp := Block36608.hpExp436979, ht := by decide },
  { original := ⟨36673, by norm_num⟩, p := 436993, hp := Block36608.hp436993, r := 179672, t := 253484, hrt := by decide, hc1 := Block36608.hc1436993, hpExp := Block36608.hpExp436993, ht := by decide },
  { original := ⟨36674, by norm_num⟩, p := 436999, hp := Block36608.hp436999, r := 318940, t := 311820, hrt := by decide, hc1 := Block36608.hc1436999, hpExp := Block36608.hpExp436999, ht := by decide },
  { original := ⟨36675, by norm_num⟩, p := 437033, hp := Block36608.hp437033, r := 104358, t := 226088, hrt := by decide, hc1 := Block36608.hc1437033, hpExp := Block36608.hpExp437033, ht := by decide },
  { original := ⟨36676, by norm_num⟩, p := 437071, hp := Block36608.hp437071, r := 86958, t := 415652, hrt := by decide, hc1 := Block36608.hc1437071, hpExp := Block36608.hpExp437071, ht := by decide },
  { original := ⟨36677, by norm_num⟩, p := 437071, hp := Block36608.hp437071, r := 221842, t := 106954, hrt := by decide, hc1 := Block36608.hc1437071, hpExp := Block36608.hpExp437071, ht := by decide },
  { original := ⟨36678, by norm_num⟩, p := 437071, hp := Block36608.hp437071, r := 390770, t := 351536, hrt := by decide, hc1 := Block36608.hc1437071, hpExp := Block36608.hpExp437071, ht := by decide },
  { original := ⟨36679, by norm_num⟩, p := 437077, hp := Block36608.hp437077, r := 188057, t := 191944, hrt := by decide, hc1 := Block36608.hc1437077, hpExp := Block36608.hpExp437077, ht := by decide },
  { original := ⟨36680, by norm_num⟩, p := 437083, hp := Block36608.hp437083, r := 420458, t := 423526, hrt := by decide, hc1 := Block36608.hc1437083, hpExp := Block36608.hpExp437083, ht := by decide },
  { original := ⟨36681, by norm_num⟩, p := 437111, hp := Block36608.hp437111, r := 76856, t := 188789, hrt := by decide, hc1 := Block36608.hc1437111, hpExp := Block36608.hpExp437111, ht := by decide },
  { original := ⟨36682, by norm_num⟩, p := 437111, hp := Block36608.hp437111, r := 130006, t := 133081, hrt := by decide, hc1 := Block36608.hc1437111, hpExp := Block36608.hpExp437111, ht := by decide },
  { original := ⟨36683, by norm_num⟩, p := 437111, hp := Block36608.hp437111, r := 324765, t := 115241, hrt := by decide, hc1 := Block36608.hc1437111, hpExp := Block36608.hpExp437111, ht := by decide },
  { original := ⟨36684, by norm_num⟩, p := 437113, hp := Block36608.hp437113, r := 25245, t := 412882, hrt := by decide, hc1 := Block36608.hc1437113, hpExp := Block36608.hpExp437113, ht := by decide },
  { original := ⟨36685, by norm_num⟩, p := 437137, hp := Block36608.hp437137, r := 332596, t := 350541, hrt := by decide, hc1 := Block36608.hc1437137, hpExp := Block36608.hpExp437137, ht := by decide },
  { original := ⟨36686, by norm_num⟩, p := 437141, hp := Block36608.hp437141, r := 391206, t := 154076, hrt := by decide, hc1 := Block36608.hc1437141, hpExp := Block36608.hpExp437141, ht := by decide },
  { original := ⟨36687, by norm_num⟩, p := 437159, hp := Block36608.hp437159, r := 7050, t := 396368, hrt := by decide, hc1 := Block36608.hc1437159, hpExp := Block36608.hpExp437159, ht := by decide },
  { original := ⟨36688, by norm_num⟩, p := 437191, hp := Block36608.hp437191, r := 389336, t := 49372, hrt := by decide, hc1 := Block36608.hc1437191, hpExp := Block36608.hpExp437191, ht := by decide },
  { original := ⟨36689, by norm_num⟩, p := 437201, hp := Block36608.hp437201, r := 299932, t := 152597, hrt := by decide, hc1 := Block36608.hc1437201, hpExp := Block36608.hpExp437201, ht := by decide },
  { original := ⟨36690, by norm_num⟩, p := 437219, hp := Block36608.hp437219, r := 387062, t := 298909, hrt := by decide, hc1 := Block36608.hc1437219, hpExp := Block36608.hpExp437219, ht := by decide },
  { original := ⟨36691, by norm_num⟩, p := 437237, hp := Block36608.hp437237, r := 350716, t := 159905, hrt := by decide, hc1 := Block36608.hc1437237, hpExp := Block36608.hpExp437237, ht := by decide },
  { original := ⟨36692, by norm_num⟩, p := 437243, hp := Block36608.hp437243, r := 184747, t := 332132, hrt := by decide, hc1 := Block36608.hc1437243, hpExp := Block36608.hpExp437243, ht := by decide },
  { original := ⟨36693, by norm_num⟩, p := 437263, hp := Block36608.hp437263, r := 153071, t := 242316, hrt := by decide, hc1 := Block36608.hc1437263, hpExp := Block36608.hpExp437263, ht := by decide },
  { original := ⟨36694, by norm_num⟩, p := 437263, hp := Block36608.hp437263, r := 196700, t := 69294, hrt := by decide, hc1 := Block36608.hc1437263, hpExp := Block36608.hpExp437263, ht := by decide },
  { original := ⟨36695, by norm_num⟩, p := 437263, hp := Block36608.hp437263, r := 329504, t := 125653, hrt := by decide, hc1 := Block36608.hc1437263, hpExp := Block36608.hpExp437263, ht := by decide },
  { original := ⟨36696, by norm_num⟩, p := 437279, hp := Block36608.hp437279, r := 360632, t := 381128, hrt := by decide, hc1 := Block36608.hc1437279, hpExp := Block36608.hpExp437279, ht := by decide },
  { original := ⟨36697, by norm_num⟩, p := 437293, hp := Block36608.hp437293, r := 221957, t := 370005, hrt := by decide, hc1 := Block36608.hc1437293, hpExp := Block36608.hpExp437293, ht := by decide },
  { original := ⟨36698, by norm_num⟩, p := 437321, hp := Block36608.hp437321, r := 65221, t := 85155, hrt := by decide, hc1 := Block36608.hc1437321, hpExp := Block36608.hpExp437321, ht := by decide },
  { original := ⟨36699, by norm_num⟩, p := 437351, hp := Block36608.hp437351, r := 68562, t := 191390, hrt := by decide, hc1 := Block36608.hc1437351, hpExp := Block36608.hpExp437351, ht := by decide },
  { original := ⟨36700, by norm_num⟩, p := 437357, hp := Block36608.hp437357, r := 44605, t := 323638, hrt := by decide, hc1 := Block36608.hc1437357, hpExp := Block36608.hpExp437357, ht := by decide },
  { original := ⟨36701, by norm_num⟩, p := 437357, hp := Block36608.hp437357, r := 66577, t := 267432, hrt := by decide, hc1 := Block36608.hc1437357, hpExp := Block36608.hpExp437357, ht := by decide },
  { original := ⟨36702, by norm_num⟩, p := 437357, hp := Block36608.hp437357, r := 75662, t := 283644, hrt := by decide, hc1 := Block36608.hc1437357, hpExp := Block36608.hpExp437357, ht := by decide },
  { original := ⟨36703, by norm_num⟩, p := 437363, hp := Block36608.hp437363, r := 361138, t := 155966, hrt := by decide, hc1 := Block36608.hc1437363, hpExp := Block36608.hpExp437363, ht := by decide },
  { original := ⟨36704, by norm_num⟩, p := 437389, hp := Block36608.hp437389, r := 383602, t := 371207, hrt := by decide, hc1 := Block36608.hc1437389, hpExp := Block36608.hpExp437389, ht := by decide },
  { original := ⟨36705, by norm_num⟩, p := 437413, hp := Block36608.hp437413, r := 53340, t := 167326, hrt := by decide, hc1 := Block36608.hc1437413, hpExp := Block36608.hpExp437413, ht := by decide },
  { original := ⟨36706, by norm_num⟩, p := 437413, hp := Block36608.hp437413, r := 55670, t := 341193, hrt := by decide, hc1 := Block36608.hc1437413, hpExp := Block36608.hpExp437413, ht := by decide },
  { original := ⟨36707, by norm_num⟩, p := 437413, hp := Block36608.hp437413, r := 83401, t := 366307, hrt := by decide, hc1 := Block36608.hc1437413, hpExp := Block36608.hpExp437413, ht := by decide },
  { original := ⟨36708, by norm_num⟩, p := 437471, hp := Block36608.hp437471, r := 198564, t := 242155, hrt := by decide, hc1 := Block36608.hc1437471, hpExp := Block36608.hpExp437471, ht := by decide },
  { original := ⟨36709, by norm_num⟩, p := 437473, hp := Block36608.hp437473, r := 423623, t := 112809, hrt := by decide, hc1 := Block36608.hc1437473, hpExp := Block36608.hpExp437473, ht := by decide },
  { original := ⟨36710, by norm_num⟩, p := 437497, hp := Block36608.hp437497, r := 391727, t := 367728, hrt := by decide, hc1 := Block36608.hc1437497, hpExp := Block36608.hpExp437497, ht := by decide },
  { original := ⟨36711, by norm_num⟩, p := 437501, hp := Block36608.hp437501, r := 386345, t := 54804, hrt := by decide, hc1 := Block36608.hc1437501, hpExp := Block36608.hpExp437501, ht := by decide },
  { original := ⟨36712, by norm_num⟩, p := 437509, hp := Block36608.hp437509, r := 215855, t := 271785, hrt := by decide, hc1 := Block36608.hc1437509, hpExp := Block36608.hpExp437509, ht := by decide },
  { original := ⟨36713, by norm_num⟩, p := 437533, hp := Block36608.hp437533, r := 406724, t := 165243, hrt := by decide, hc1 := Block36608.hc1437533, hpExp := Block36608.hpExp437533, ht := by decide },
  { original := ⟨36714, by norm_num⟩, p := 437543, hp := Block36608.hp437543, r := 240714, t := 222890, hrt := by decide, hc1 := Block36608.hc1437543, hpExp := Block36608.hpExp437543, ht := by decide },
  { original := ⟨36715, by norm_num⟩, p := 437557, hp := Block36608.hp437557, r := 288954, t := 294329, hrt := by decide, hc1 := Block36608.hc1437557, hpExp := Block36608.hpExp437557, ht := by decide },
  { original := ⟨36716, by norm_num⟩, p := 437587, hp := Block36608.hp437587, r := 113030, t := 86848, hrt := by decide, hc1 := Block36608.hc1437587, hpExp := Block36608.hpExp437587, ht := by decide },
  { original := ⟨36717, by norm_num⟩, p := 437629, hp := Block36608.hp437629, r := 1744, t := 240997, hrt := by decide, hc1 := Block36608.hc1437629, hpExp := Block36608.hpExp437629, ht := by decide },
  { original := ⟨36718, by norm_num⟩, p := 437629, hp := Block36608.hp437629, r := 20826, t := 135625, hrt := by decide, hc1 := Block36608.hc1437629, hpExp := Block36608.hpExp437629, ht := by decide },
  { original := ⟨36719, by norm_num⟩, p := 437629, hp := Block36608.hp437629, r := 48825, t := 61007, hrt := by decide, hc1 := Block36608.hc1437629, hpExp := Block36608.hpExp437629, ht := by decide },
  { original := ⟨36720, by norm_num⟩, p := 437641, hp := Block36608.hp437641, r := 184414, t := 222974, hrt := by decide, hc1 := Block36608.hc1437641, hpExp := Block36608.hpExp437641, ht := by decide },
  { original := ⟨36721, by norm_num⟩, p := 437677, hp := Block36608.hp437677, r := 427951, t := 179948, hrt := by decide, hc1 := Block36608.hc1437677, hpExp := Block36608.hpExp437677, ht := by decide },
  { original := ⟨36722, by norm_num⟩, p := 437681, hp := Block36608.hp437681, r := 67030, t := 291120, hrt := by decide, hc1 := Block36608.hc1437681, hpExp := Block36608.hpExp437681, ht := by decide },
  { original := ⟨36723, by norm_num⟩, p := 437693, hp := Block36608.hp437693, r := 137043, t := 88514, hrt := by decide, hc1 := Block36608.hc1437693, hpExp := Block36608.hpExp437693, ht := by decide },
  { original := ⟨36724, by norm_num⟩, p := 437719, hp := Block36608.hp437719, r := 24922, t := 306021, hrt := by decide, hc1 := Block36608.hc1437719, hpExp := Block36608.hpExp437719, ht := by decide },
  { original := ⟨36725, by norm_num⟩, p := 437729, hp := Block36608.hp437729, r := 314282, t := 19102, hrt := by decide, hc1 := Block36608.hc1437729, hpExp := Block36608.hpExp437729, ht := by decide },
  { original := ⟨36726, by norm_num⟩, p := 437753, hp := Block36608.hp437753, r := 115883, t := 86786, hrt := by decide, hc1 := Block36608.hc1437753, hpExp := Block36608.hpExp437753, ht := by decide },
  { original := ⟨36727, by norm_num⟩, p := 437771, hp := Block36608.hp437771, r := 234728, t := 27429, hrt := by decide, hc1 := Block36608.hc1437771, hpExp := Block36608.hpExp437771, ht := by decide },
  { original := ⟨36728, by norm_num⟩, p := 437809, hp := Block36608.hp437809, r := 128986, t := 20589, hrt := by decide, hc1 := Block36608.hc1437809, hpExp := Block36608.hpExp437809, ht := by decide },
  { original := ⟨36729, by norm_num⟩, p := 437819, hp := Block36608.hp437819, r := 103726, t := 218497, hrt := by decide, hc1 := Block36608.hc1437819, hpExp := Block36608.hpExp437819, ht := by decide },
  { original := ⟨36730, by norm_num⟩, p := 437837, hp := Block36608.hp437837, r := 186473, t := 221466, hrt := by decide, hc1 := Block36608.hc1437837, hpExp := Block36608.hpExp437837, ht := by decide },
  { original := ⟨36731, by norm_num⟩, p := 437849, hp := Block36608.hp437849, r := 136056, t := 210708, hrt := by decide, hc1 := Block36608.hc1437849, hpExp := Block36608.hpExp437849, ht := by decide },
  { original := ⟨36732, by norm_num⟩, p := 437861, hp := Block36608.hp437861, r := 156383, t := 156885, hrt := by decide, hc1 := Block36608.hc1437861, hpExp := Block36608.hpExp437861, ht := by decide },
  { original := ⟨36733, by norm_num⟩, p := 437861, hp := Block36608.hp437861, r := 229503, t := 133002, hrt := by decide, hc1 := Block36608.hc1437861, hpExp := Block36608.hpExp437861, ht := by decide },
  { original := ⟨36734, by norm_num⟩, p := 437861, hp := Block36608.hp437861, r := 243579, t := 147974, hrt := by decide, hc1 := Block36608.hc1437861, hpExp := Block36608.hpExp437861, ht := by decide },
  { original := ⟨36735, by norm_num⟩, p := 437867, hp := Block36608.hp437867, r := 238842, t := 22151, hrt := by decide, hc1 := Block36608.hc1437867, hpExp := Block36608.hpExp437867, ht := by decide },
  { original := ⟨36736, by norm_num⟩, p := 437881, hp := Block36608.hp437881, r := 194100, t := 324056, hrt := by decide, hc1 := Block36608.hc1437881, hpExp := Block36608.hpExp437881, ht := by decide },
  { original := ⟨36737, by norm_num⟩, p := 437947, hp := Block36608.hp437947, r := 170915, t := 257409, hrt := by decide, hc1 := Block36608.hc1437947, hpExp := Block36608.hpExp437947, ht := by decide },
  { original := ⟨36738, by norm_num⟩, p := 437947, hp := Block36608.hp437947, r := 175630, t := 244530, hrt := by decide, hc1 := Block36608.hc1437947, hpExp := Block36608.hpExp437947, ht := by decide },
  { original := ⟨36739, by norm_num⟩, p := 437947, hp := Block36608.hp437947, r := 189082, t := 373955, hrt := by decide, hc1 := Block36608.hc1437947, hpExp := Block36608.hpExp437947, ht := by decide },
  { original := ⟨36740, by norm_num⟩, p := 437953, hp := Block36608.hp437953, r := 232937, t := 292242, hrt := by decide, hc1 := Block36608.hc1437953, hpExp := Block36608.hpExp437953, ht := by decide },
  { original := ⟨36741, by norm_num⟩, p := 437953, hp := Block36608.hp437953, r := 341520, t := 12064, hrt := by decide, hc1 := Block36608.hc1437953, hpExp := Block36608.hpExp437953, ht := by decide },
  { original := ⟨36742, by norm_num⟩, p := 437953, hp := Block36608.hp437953, r := 423216, t := 133647, hrt := by decide, hc1 := Block36608.hc1437953, hpExp := Block36608.hpExp437953, ht := by decide },
  { original := ⟨36743, by norm_num⟩, p := 437959, hp := Block36608.hp437959, r := 167122, t := 139694, hrt := by decide, hc1 := Block36608.hc1437959, hpExp := Block36608.hpExp437959, ht := by decide },
  { original := ⟨36744, by norm_num⟩, p := 437977, hp := Block36608.hp437977, r := 100589, t := 121222, hrt := by decide, hc1 := Block36608.hc1437977, hpExp := Block36608.hpExp437977, ht := by decide },
  { original := ⟨36745, by norm_num⟩, p := 437977, hp := Block36608.hp437977, r := 385394, t := 125657, hrt := by decide, hc1 := Block36608.hc1437977, hpExp := Block36608.hpExp437977, ht := by decide },
  { original := ⟨36746, by norm_num⟩, p := 437977, hp := Block36608.hp437977, r := 411028, t := 191098, hrt := by decide, hc1 := Block36608.hc1437977, hpExp := Block36608.hpExp437977, ht := by decide },
  { original := ⟨36747, by norm_num⟩, p := 438001, hp := Block36608.hp438001, r := 186805, t := 354454, hrt := by decide, hc1 := Block36608.hc1438001, hpExp := Block36608.hpExp438001, ht := by decide },
  { original := ⟨36748, by norm_num⟩, p := 438017, hp := Block36608.hp438017, r := 400856, t := 236789, hrt := by decide, hc1 := Block36608.hc1438017, hpExp := Block36608.hpExp438017, ht := by decide },
  { original := ⟨36749, by norm_num⟩, p := 438047, hp := Block36608.hp438047, r := 119781, t := 338820, hrt := by decide, hc1 := Block36608.hc1438047, hpExp := Block36608.hpExp438047, ht := by decide },
  { original := ⟨36750, by norm_num⟩, p := 438133, hp := Block36608.hp438133, r := 361031, t := 123521, hrt := by decide, hc1 := Block36608.hc1438133, hpExp := Block36608.hpExp438133, ht := by decide },
  { original := ⟨36751, by norm_num⟩, p := 438143, hp := Block36608.hp438143, r := 3979, t := 346023, hrt := by decide, hc1 := Block36608.hc1438143, hpExp := Block36608.hpExp438143, ht := by decide },
  { original := ⟨36752, by norm_num⟩, p := 438169, hp := Block36608.hp438169, r := 197184, t := 146538, hrt := by decide, hc1 := Block36608.hc1438169, hpExp := Block36608.hpExp438169, ht := by decide },
  { original := ⟨36753, by norm_num⟩, p := 438169, hp := Block36608.hp438169, r := 270442, t := 314431, hrt := by decide, hc1 := Block36608.hc1438169, hpExp := Block36608.hpExp438169, ht := by decide },
  { original := ⟨36754, by norm_num⟩, p := 438169, hp := Block36608.hp438169, r := 316659, t := 415369, hrt := by decide, hc1 := Block36608.hc1438169, hpExp := Block36608.hpExp438169, ht := by decide },
  { original := ⟨36755, by norm_num⟩, p := 438211, hp := Block36608.hp438211, r := 212854, t := 243960, hrt := by decide, hc1 := Block36608.hc1438211, hpExp := Block36608.hpExp438211, ht := by decide },
  { original := ⟨36756, by norm_num⟩, p := 438253, hp := Block36608.hp438253, r := 243505, t := 123867, hrt := by decide, hc1 := Block36608.hc1438253, hpExp := Block36608.hpExp438253, ht := by decide },
  { original := ⟨36757, by norm_num⟩, p := 438259, hp := Block36608.hp438259, r := 152065, t := 205762, hrt := by decide, hc1 := Block36608.hc1438259, hpExp := Block36608.hpExp438259, ht := by decide },
  { original := ⟨36758, by norm_num⟩, p := 438259, hp := Block36608.hp438259, r := 377185, t := 351290, hrt := by decide, hc1 := Block36608.hc1438259, hpExp := Block36608.hpExp438259, ht := by decide },
  { original := ⟨36759, by norm_num⟩, p := 438259, hp := Block36608.hp438259, r := 411459, t := 319466, hrt := by decide, hc1 := Block36608.hc1438259, hpExp := Block36608.hpExp438259, ht := by decide },
  { original := ⟨36760, by norm_num⟩, p := 438281, hp := Block36608.hp438281, r := 152244, t := 309745, hrt := by decide, hc1 := Block36608.hc1438281, hpExp := Block36608.hpExp438281, ht := by decide },
  { original := ⟨36761, by norm_num⟩, p := 438301, hp := Block36608.hp438301, r := 89572, t := 288827, hrt := by decide, hc1 := Block36608.hc1438301, hpExp := Block36608.hpExp438301, ht := by decide },
  { original := ⟨36762, by norm_num⟩, p := 438313, hp := Block36608.hp438313, r := 139228, t := 190900, hrt := by decide, hc1 := Block36608.hc1438313, hpExp := Block36608.hpExp438313, ht := by decide },
  { original := ⟨36763, by norm_num⟩, p := 438329, hp := Block36608.hp438329, r := 291248, t := 183054, hrt := by decide, hc1 := Block36608.hc1438329, hpExp := Block36608.hpExp438329, ht := by decide },
  { original := ⟨36764, by norm_num⟩, p := 438377, hp := Block36608.hp438377, r := 162079, t := 193930, hrt := by decide, hc1 := Block36608.hc1438377, hpExp := Block36608.hpExp438377, ht := by decide },
  { original := ⟨36765, by norm_num⟩, p := 438391, hp := Block36608.hp438391, r := 343862, t := 12391, hrt := by decide, hc1 := Block36608.hc1438391, hpExp := Block36608.hpExp438391, ht := by decide },
  { original := ⟨36766, by norm_num⟩, p := 438401, hp := Block36608.hp438401, r := 74164, t := 125518, hrt := by decide, hc1 := Block36608.hc1438401, hpExp := Block36608.hpExp438401, ht := by decide },
  { original := ⟨36767, by norm_num⟩, p := 438401, hp := Block36608.hp438401, r := 256591, t := 69905, hrt := by decide, hc1 := Block36608.hc1438401, hpExp := Block36608.hpExp438401, ht := by decide },
  { original := ⟨36768, by norm_num⟩, p := 438401, hp := Block36608.hp438401, r := 323416, t := 242978, hrt := by decide, hc1 := Block36608.hc1438401, hpExp := Block36608.hpExp438401, ht := by decide },
  { original := ⟨36769, by norm_num⟩, p := 438439, hp := Block36608.hp438439, r := 191080, t := 82089, hrt := by decide, hc1 := Block36608.hc1438439, hpExp := Block36608.hpExp438439, ht := by decide },
  { original := ⟨36770, by norm_num⟩, p := 438479, hp := Block36608.hp438479, r := 283157, t := 392464, hrt := by decide, hc1 := Block36608.hc1438479, hpExp := Block36608.hpExp438479, ht := by decide },
  { original := ⟨36771, by norm_num⟩, p := 438517, hp := Block36608.hp438517, r := 16730, t := 32882, hrt := by decide, hc1 := Block36608.hc1438517, hpExp := Block36608.hpExp438517, ht := by decide },
  { original := ⟨36772, by norm_num⟩, p := 438521, hp := Block36608.hp438521, r := 289602, t := 181625, hrt := by decide, hc1 := Block36608.hc1438521, hpExp := Block36608.hpExp438521, ht := by decide },
  { original := ⟨36773, by norm_num⟩, p := 438533, hp := Block36608.hp438533, r := 382375, t := 28255, hrt := by decide, hc1 := Block36608.hc1438533, hpExp := Block36608.hpExp438533, ht := by decide },
  { original := ⟨36774, by norm_num⟩, p := 438551, hp := Block36608.hp438551, r := 14269, t := 437407, hrt := by decide, hc1 := Block36608.hc1438551, hpExp := Block36608.hpExp438551, ht := by decide },
  { original := ⟨36775, by norm_num⟩, p := 438551, hp := Block36608.hp438551, r := 26264, t := 341809, hrt := by decide, hc1 := Block36608.hc1438551, hpExp := Block36608.hpExp438551, ht := by decide },
  { original := ⟨36776, by norm_num⟩, p := 438551, hp := Block36608.hp438551, r := 35974, t := 97886, hrt := by decide, hc1 := Block36608.hc1438551, hpExp := Block36608.hpExp438551, ht := by decide },
  { original := ⟨36777, by norm_num⟩, p := 438589, hp := Block36608.hp438589, r := 61837, t := 308945, hrt := by decide, hc1 := Block36608.hc1438589, hpExp := Block36608.hpExp438589, ht := by decide },
  { original := ⟨36778, by norm_num⟩, p := 438611, hp := Block36608.hp438611, r := 246912, t := 427312, hrt := by decide, hc1 := Block36608.hc1438611, hpExp := Block36608.hpExp438611, ht := by decide },
  { original := ⟨36779, by norm_num⟩, p := 438623, hp := Block36608.hp438623, r := 368326, t := 5173, hrt := by decide, hc1 := Block36608.hc1438623, hpExp := Block36608.hpExp438623, ht := by decide },
  { original := ⟨36780, by norm_num⟩, p := 438631, hp := Block36608.hp438631, r := 170296, t := 24669, hrt := by decide, hc1 := Block36608.hc1438631, hpExp := Block36608.hpExp438631, ht := by decide },
  { original := ⟨36781, by norm_num⟩, p := 438637, hp := Block36608.hp438637, r := 411900, t := 400820, hrt := by decide, hc1 := Block36608.hc1438637, hpExp := Block36608.hpExp438637, ht := by decide },
  { original := ⟨36782, by norm_num⟩, p := 438667, hp := Block36608.hp438667, r := 338141, t := 217071, hrt := by decide, hc1 := Block36608.hc1438667, hpExp := Block36608.hpExp438667, ht := by decide },
  { original := ⟨36783, by norm_num⟩, p := 438667, hp := Block36608.hp438667, r := 414475, t := 68330, hrt := by decide, hc1 := Block36608.hc1438667, hpExp := Block36608.hpExp438667, ht := by decide },
  { original := ⟨36784, by norm_num⟩, p := 438667, hp := Block36608.hp438667, r := 430728, t := 153266, hrt := by decide, hc1 := Block36608.hc1438667, hpExp := Block36608.hpExp438667, ht := by decide },
  { original := ⟨36785, by norm_num⟩, p := 438707, hp := Block36608.hp438707, r := 347329, t := 52272, hrt := by decide, hc1 := Block36608.hc1438707, hpExp := Block36608.hpExp438707, ht := by decide },
  { original := ⟨36786, by norm_num⟩, p := 438721, hp := Block36608.hp438721, r := 284054, t := 291880, hrt := by decide, hc1 := Block36608.hc1438721, hpExp := Block36608.hpExp438721, ht := by decide },
  { original := ⟨36787, by norm_num⟩, p := 438733, hp := Block36608.hp438733, r := 289239, t := 233241, hrt := by decide, hc1 := Block36608.hc1438733, hpExp := Block36608.hpExp438733, ht := by decide },
  { original := ⟨36788, by norm_num⟩, p := 438761, hp := Block36608.hp438761, r := 341477, t := 337627, hrt := by decide, hc1 := Block36608.hc1438761, hpExp := Block36608.hpExp438761, ht := by decide },
  { original := ⟨36789, by norm_num⟩, p := 438769, hp := Block36608.hp438769, r := 117424, t := 188737, hrt := by decide, hc1 := Block36608.hc1438769, hpExp := Block36608.hpExp438769, ht := by decide },
  { original := ⟨36790, by norm_num⟩, p := 438769, hp := Block36608.hp438769, r := 174003, t := 420835, hrt := by decide, hc1 := Block36608.hc1438769, hpExp := Block36608.hpExp438769, ht := by decide },
  { original := ⟨36791, by norm_num⟩, p := 438769, hp := Block36608.hp438769, r := 323255, t := 267966, hrt := by decide, hc1 := Block36608.hc1438769, hpExp := Block36608.hpExp438769, ht := by decide },
  { original := ⟨36792, by norm_num⟩, p := 438793, hp := Block36608.hp438793, r := 46125, t := 79326, hrt := by decide, hc1 := Block36608.hc1438793, hpExp := Block36608.hpExp438793, ht := by decide },
  { original := ⟨36793, by norm_num⟩, p := 438793, hp := Block36608.hp438793, r := 235226, t := 78756, hrt := by decide, hc1 := Block36608.hc1438793, hpExp := Block36608.hpExp438793, ht := by decide },
  { original := ⟨36794, by norm_num⟩, p := 438793, hp := Block36608.hp438793, r := 328404, t := 280711, hrt := by decide, hc1 := Block36608.hc1438793, hpExp := Block36608.hpExp438793, ht := by decide },
  { original := ⟨36795, by norm_num⟩, p := 438827, hp := Block36608.hp438827, r := 38727, t := 436147, hrt := by decide, hc1 := Block36608.hc1438827, hpExp := Block36608.hpExp438827, ht := by decide },
  { original := ⟨36796, by norm_num⟩, p := 438869, hp := Block36608.hp438869, r := 80268, t := 95508, hrt := by decide, hc1 := Block36608.hc1438869, hpExp := Block36608.hpExp438869, ht := by decide },
  { original := ⟨36797, by norm_num⟩, p := 438877, hp := Block36608.hp438877, r := 336943, t := 435423, hrt := by decide, hc1 := Block36608.hc1438877, hpExp := Block36608.hpExp438877, ht := by decide },
  { original := ⟨36798, by norm_num⟩, p := 438899, hp := Block36608.hp438899, r := 366915, t := 191831, hrt := by decide, hc1 := Block36608.hc1438899, hpExp := Block36608.hpExp438899, ht := by decide },
  { original := ⟨36799, by norm_num⟩, p := 438913, hp := Block36608.hp438913, r := 323046, t := 434172, hrt := by decide, hc1 := Block36608.hc1438913, hpExp := Block36608.hpExp438913, ht := by decide },
  { original := ⟨36800, by norm_num⟩, p := 438913, hp := Block36608.hp438913, r := 332697, t := 351791, hrt := by decide, hc1 := Block36608.hc1438913, hpExp := Block36608.hpExp438913, ht := by decide },
  { original := ⟨36801, by norm_num⟩, p := 438913, hp := Block36608.hp438913, r := 420177, t := 91863, hrt := by decide, hc1 := Block36608.hc1438913, hpExp := Block36608.hpExp438913, ht := by decide },
  { original := ⟨36802, by norm_num⟩, p := 438937, hp := Block36608.hp438937, r := 162258, t := 190947, hrt := by decide, hc1 := Block36608.hc1438937, hpExp := Block36608.hpExp438937, ht := by decide },
  { original := ⟨36803, by norm_num⟩, p := 438953, hp := Block36608.hp438953, r := 345575, t := 143161, hrt := by decide, hc1 := Block36608.hc1438953, hpExp := Block36608.hpExp438953, ht := by decide },
  { original := ⟨36804, by norm_num⟩, p := 438961, hp := Block36608.hp438961, r := 324317, t := 138150, hrt := by decide, hc1 := Block36608.hc1438961, hpExp := Block36608.hpExp438961, ht := by decide },
  { original := ⟨36805, by norm_num⟩, p := 438983, hp := Block36608.hp438983, r := 167092, t := 58983, hrt := by decide, hc1 := Block36608.hc1438983, hpExp := Block36608.hpExp438983, ht := by decide },
  { original := ⟨36806, by norm_num⟩, p := 438989, hp := Block36608.hp438989, r := 374514, t := 137477, hrt := by decide, hc1 := Block36608.hc1438989, hpExp := Block36608.hpExp438989, ht := by decide },
  { original := ⟨36807, by norm_num⟩, p := 439007, hp := Block36608.hp439007, r := 434934, t := 262582, hrt := by decide, hc1 := Block36608.hc1439007, hpExp := Block36608.hpExp439007, ht := by decide },
  { original := ⟨36808, by norm_num⟩, p := 439009, hp := Block36608.hp439009, r := 295702, t := 28317, hrt := by decide, hc1 := Block36608.hc1439009, hpExp := Block36608.hpExp439009, ht := by decide },
  { original := ⟨36809, by norm_num⟩, p := 439063, hp := Block36608.hp439063, r := 399816, t := 34386, hrt := by decide, hc1 := Block36608.hc1439063, hpExp := Block36608.hpExp439063, ht := by decide },
  { original := ⟨36810, by norm_num⟩, p := 439081, hp := Block36608.hp439081, r := 322205, t := 372093, hrt := by decide, hc1 := Block36608.hc1439081, hpExp := Block36608.hpExp439081, ht := by decide },
  { original := ⟨36811, by norm_num⟩, p := 439133, hp := Block36608.hp439133, r := 123678, t := 36637, hrt := by decide, hc1 := Block36608.hc1439133, hpExp := Block36608.hpExp439133, ht := by decide },
  { original := ⟨36812, by norm_num⟩, p := 439163, hp := Block36608.hp439163, r := 27862, t := 108877, hrt := by decide, hc1 := Block36608.hc1439163, hpExp := Block36608.hpExp439163, ht := by decide },
  { original := ⟨36813, by norm_num⟩, p := 439183, hp := Block36608.hp439183, r := 132656, t := 404377, hrt := by decide, hc1 := Block36608.hc1439183, hpExp := Block36608.hpExp439183, ht := by decide },
  { original := ⟨36814, by norm_num⟩, p := 439199, hp := Block36608.hp439199, r := 218412, t := 437003, hrt := by decide, hc1 := Block36608.hc1439199, hpExp := Block36608.hpExp439199, ht := by decide },
  { original := ⟨36815, by norm_num⟩, p := 439217, hp := Block36608.hp439217, r := 200988, t := 427685, hrt := by decide, hc1 := Block36608.hc1439217, hpExp := Block36608.hpExp439217, ht := by decide },
  { original := ⟨36816, by norm_num⟩, p := 439253, hp := Block36608.hp439253, r := 39635, t := 368236, hrt := by decide, hc1 := Block36608.hc1439253, hpExp := Block36608.hpExp439253, ht := by decide },
  { original := ⟨36817, by norm_num⟩, p := 439253, hp := Block36608.hp439253, r := 296407, t := 135877, hrt := by decide, hc1 := Block36608.hc1439253, hpExp := Block36608.hpExp439253, ht := by decide },
  { original := ⟨36818, by norm_num⟩, p := 439253, hp := Block36608.hp439253, r := 339646, t := 374393, hrt := by decide, hc1 := Block36608.hc1439253, hpExp := Block36608.hpExp439253, ht := by decide },
  { original := ⟨36819, by norm_num⟩, p := 439289, hp := Block36608.hp439289, r := 87605, t := 421052, hrt := by decide, hc1 := Block36608.hc1439289, hpExp := Block36608.hpExp439289, ht := by decide },
  { original := ⟨36820, by norm_num⟩, p := 439289, hp := Block36608.hp439289, r := 259291, t := 210137, hrt := by decide, hc1 := Block36608.hc1439289, hpExp := Block36608.hpExp439289, ht := by decide },
  { original := ⟨36821, by norm_num⟩, p := 439289, hp := Block36608.hp439289, r := 353524, t := 247389, hrt := by decide, hc1 := Block36608.hc1439289, hpExp := Block36608.hpExp439289, ht := by decide },
  { original := ⟨36822, by norm_num⟩, p := 439339, hp := Block36608.hp439339, r := 226940, t := 234350, hrt := by decide, hc1 := Block36608.hc1439339, hpExp := Block36608.hpExp439339, ht := by decide },
  { original := ⟨36823, by norm_num⟩, p := 439349, hp := Block36608.hp439349, r := 58940, t := 316940, hrt := by decide, hc1 := Block36608.hc1439349, hpExp := Block36608.hpExp439349, ht := by decide },
  { original := ⟨36824, by norm_num⟩, p := 439349, hp := Block36608.hp439349, r := 210015, t := 233215, hrt := by decide, hc1 := Block36608.hc1439349, hpExp := Block36608.hpExp439349, ht := by decide },
  { original := ⟨36825, by norm_num⟩, p := 439349, hp := Block36608.hp439349, r := 341835, t := 328543, hrt := by decide, hc1 := Block36608.hc1439349, hpExp := Block36608.hpExp439349, ht := by decide },
  { original := ⟨36826, by norm_num⟩, p := 439357, hp := Block36608.hp439357, r := 434858, t := 155330, hrt := by decide, hc1 := Block36608.hc1439357, hpExp := Block36608.hpExp439357, ht := by decide },
  { original := ⟨36827, by norm_num⟩, p := 439367, hp := Block36608.hp439367, r := 155729, t := 409819, hrt := by decide, hc1 := Block36608.hc1439367, hpExp := Block36608.hpExp439367, ht := by decide },
  { original := ⟨36828, by norm_num⟩, p := 439421, hp := Block36608.hp439421, r := 107740, t := 267089, hrt := by decide, hc1 := Block36608.hc1439421, hpExp := Block36608.hpExp439421, ht := by decide },
  { original := ⟨36829, by norm_num⟩, p := 439427, hp := Block36608.hp439427, r := 29608, t := 204190, hrt := by decide, hc1 := Block36608.hc1439427, hpExp := Block36608.hpExp439427, ht := by decide },
  { original := ⟨36830, by norm_num⟩, p := 439429, hp := Block36608.hp439429, r := 17924, t := 306328, hrt := by decide, hc1 := Block36608.hc1439429, hpExp := Block36608.hpExp439429, ht := by decide },
  { original := ⟨36831, by norm_num⟩, p := 439429, hp := Block36608.hp439429, r := 184806, t := 89024, hrt := by decide, hc1 := Block36608.hc1439429, hpExp := Block36608.hpExp439429, ht := by decide },
  { original := ⟨36832, by norm_num⟩, p := 439429, hp := Block36608.hp439429, r := 282695, t := 44077, hrt := by decide, hc1 := Block36608.hc1439429, hpExp := Block36608.hpExp439429, ht := by decide },
  { original := ⟨36833, by norm_num⟩, p := 439441, hp := Block36608.hp439441, r := 400578, t := 135917, hrt := by decide, hc1 := Block36608.hc1439441, hpExp := Block36608.hpExp439441, ht := by decide },
  { original := ⟨36834, by norm_num⟩, p := 439459, hp := Block36608.hp439459, r := 23932, t := 239517, hrt := by decide, hc1 := Block36608.hc1439459, hpExp := Block36608.hpExp439459, ht := by decide },
  { original := ⟨36835, by norm_num⟩, p := 439459, hp := Block36608.hp439459, r := 58934, t := 81744, hrt := by decide, hc1 := Block36608.hc1439459, hpExp := Block36608.hpExp439459, ht := by decide },
  { original := ⟨36836, by norm_num⟩, p := 439459, hp := Block36608.hp439459, r := 339346, t := 118198, hrt := by decide, hc1 := Block36608.hc1439459, hpExp := Block36608.hpExp439459, ht := by decide },
  { original := ⟨36837, by norm_num⟩, p := 439463, hp := Block36608.hp439463, r := 283408, t := 410688, hrt := by decide, hc1 := Block36608.hc1439463, hpExp := Block36608.hpExp439463, ht := by decide },
  { original := ⟨36838, by norm_num⟩, p := 439471, hp := Block36608.hp439471, r := 18643, t := 98112, hrt := by decide, hc1 := Block36608.hc1439471, hpExp := Block36608.hpExp439471, ht := by decide },
  { original := ⟨36839, by norm_num⟩, p := 439471, hp := Block36608.hp439471, r := 25876, t := 35135, hrt := by decide, hc1 := Block36608.hc1439471, hpExp := Block36608.hpExp439471, ht := by decide },
  { original := ⟨36840, by norm_num⟩, p := 439471, hp := Block36608.hp439471, r := 195855, t := 306224, hrt := by decide, hc1 := Block36608.hc1439471, hpExp := Block36608.hpExp439471, ht := by decide },
  { original := ⟨36841, by norm_num⟩, p := 439511, hp := Block36608.hp439511, r := 309686, t := 238843, hrt := by decide, hc1 := Block36608.hc1439511, hpExp := Block36608.hpExp439511, ht := by decide },
  { original := ⟨36842, by norm_num⟩, p := 439541, hp := Block36608.hp439541, r := 298091, t := 386696, hrt := by decide, hc1 := Block36608.hc1439541, hpExp := Block36608.hpExp439541, ht := by decide },
  { original := ⟨36843, by norm_num⟩, p := 439559, hp := Block36608.hp439559, r := 2940, t := 112948, hrt := by decide, hc1 := Block36608.hc1439559, hpExp := Block36608.hpExp439559, ht := by decide },
  { original := ⟨36844, by norm_num⟩, p := 439559, hp := Block36608.hp439559, r := 175578, t := 294740, hrt := by decide, hc1 := Block36608.hc1439559, hpExp := Block36608.hpExp439559, ht := by decide },
  { original := ⟨36845, by norm_num⟩, p := 439559, hp := Block36608.hp439559, r := 414777, t := 31871, hrt := by decide, hc1 := Block36608.hc1439559, hpExp := Block36608.hpExp439559, ht := by decide },
  { original := ⟨36846, by norm_num⟩, p := 439573, hp := Block36608.hp439573, r := 377518, t := 153563, hrt := by decide, hc1 := Block36608.hc1439573, hpExp := Block36608.hpExp439573, ht := by decide },
  { original := ⟨36847, by norm_num⟩, p := 439577, hp := Block36608.hp439577, r := 230635, t := 318466, hrt := by decide, hc1 := Block36608.hc1439577, hpExp := Block36608.hpExp439577, ht := by decide },
  { original := ⟨36848, by norm_num⟩, p := 439601, hp := Block36608.hp439601, r := 126209, t := 220744, hrt := by decide, hc1 := Block36608.hc1439601, hpExp := Block36608.hpExp439601, ht := by decide },
  { original := ⟨36849, by norm_num⟩, p := 439613, hp := Block36608.hp439613, r := 248781, t := 332588, hrt := by decide, hc1 := Block36608.hc1439613, hpExp := Block36608.hpExp439613, ht := by decide },
  { original := ⟨36850, by norm_num⟩, p := 439631, hp := Block36608.hp439631, r := 54295, t := 58006, hrt := by decide, hc1 := Block36608.hc1439631, hpExp := Block36608.hpExp439631, ht := by decide },
  { original := ⟨36851, by norm_num⟩, p := 439631, hp := Block36608.hp439631, r := 198222, t := 371005, hrt := by decide, hc1 := Block36608.hc1439631, hpExp := Block36608.hpExp439631, ht := by decide },
  { original := ⟨36852, by norm_num⟩, p := 439631, hp := Block36608.hp439631, r := 286759, t := 10620, hrt := by decide, hc1 := Block36608.hc1439631, hpExp := Block36608.hpExp439631, ht := by decide },
  { original := ⟨36853, by norm_num⟩, p := 439639, hp := Block36608.hp439639, r := 74637, t := 155199, hrt := by decide, hc1 := Block36608.hc1439639, hpExp := Block36608.hpExp439639, ht := by decide },
  { original := ⟨36854, by norm_num⟩, p := 439639, hp := Block36608.hp439639, r := 250765, t := 142927, hrt := by decide, hc1 := Block36608.hc1439639, hpExp := Block36608.hpExp439639, ht := by decide },
  { original := ⟨36855, by norm_num⟩, p := 439639, hp := Block36608.hp439639, r := 349013, t := 141513, hrt := by decide, hc1 := Block36608.hc1439639, hpExp := Block36608.hpExp439639, ht := by decide },
  { original := ⟨36856, by norm_num⟩, p := 439661, hp := Block36608.hp439661, r := 59405, t := 320986, hrt := by decide, hc1 := Block36608.hc1439661, hpExp := Block36608.hpExp439661, ht := by decide },
  { original := ⟨36857, by norm_num⟩, p := 439687, hp := Block36608.hp439687, r := 189815, t := 233941, hrt := by decide, hc1 := Block36608.hc1439687, hpExp := Block36608.hpExp439687, ht := by decide },
  { original := ⟨36858, by norm_num⟩, p := 439687, hp := Block36608.hp439687, r := 359291, t := 402158, hrt := by decide, hc1 := Block36608.hc1439687, hpExp := Block36608.hpExp439687, ht := by decide },
  { original := ⟨36859, by norm_num⟩, p := 439687, hp := Block36608.hp439687, r := 369911, t := 243275, hrt := by decide, hc1 := Block36608.hc1439687, hpExp := Block36608.hpExp439687, ht := by decide },
  { original := ⟨36860, by norm_num⟩, p := 439697, hp := Block36608.hp439697, r := 345416, t := 205266, hrt := by decide, hc1 := Block36608.hc1439697, hpExp := Block36608.hpExp439697, ht := by decide },
  { original := ⟨36861, by norm_num⟩, p := 439709, hp := Block36608.hp439709, r := 50299, t := 244069, hrt := by decide, hc1 := Block36608.hc1439709, hpExp := Block36608.hpExp439709, ht := by decide },
  { original := ⟨36862, by norm_num⟩, p := 439723, hp := Block36608.hp439723, r := 181526, t := 57171, hrt := by decide, hc1 := Block36608.hc1439723, hpExp := Block36608.hpExp439723, ht := by decide },
  { original := ⟨36863, by norm_num⟩, p := 439729, hp := Block36608.hp439729, r := 267317, t := 158236, hrt := by decide, hc1 := Block36608.hc1439729, hpExp := Block36608.hpExp439729, ht := by decide },
  { original := ⟨36864, by norm_num⟩, p := 439759, hp := Block36608.hp439759, r := 177938, t := 159110, hrt := by decide, hc1 := Block36608.hc1439759, hpExp := Block36608.hpExp439759, ht := by decide },
  { original := ⟨36865, by norm_num⟩, p := 439763, hp := Block36608.hp439763, r := 68462, t := 316338, hrt := by decide, hc1 := Block36608.hc1439763, hpExp := Block36608.hpExp439763, ht := by decide },
  { original := ⟨36866, by norm_num⟩, p := 439763, hp := Block36608.hp439763, r := 88729, t := 247371, hrt := by decide, hc1 := Block36608.hc1439763, hpExp := Block36608.hpExp439763, ht := by decide },
  { original := ⟨36867, by norm_num⟩, p := 439763, hp := Block36608.hp439763, r := 363748, t := 315817, hrt := by decide, hc1 := Block36608.hc1439763, hpExp := Block36608.hpExp439763, ht := by decide },
  { original := ⟨36868, by norm_num⟩, p := 439771, hp := Block36608.hp439771, r := 51854, t := 116940, hrt := by decide, hc1 := Block36608.hc1439771, hpExp := Block36608.hpExp439771, ht := by decide },
  { original := ⟨36869, by norm_num⟩, p := 439771, hp := Block36608.hp439771, r := 135636, t := 246943, hrt := by decide, hc1 := Block36608.hc1439771, hpExp := Block36608.hpExp439771, ht := by decide },
  { original := ⟨36870, by norm_num⟩, p := 439771, hp := Block36608.hp439771, r := 253285, t := 75888, hrt := by decide, hc1 := Block36608.hc1439771, hpExp := Block36608.hpExp439771, ht := by decide },
  { original := ⟨36871, by norm_num⟩, p := 439787, hp := Block36608.hp439787, r := 271471, t := 38191, hrt := by decide, hc1 := Block36608.hc1439787, hpExp := Block36608.hpExp439787, ht := by decide },
  { original := ⟨36872, by norm_num⟩, p := 439799, hp := Block36608.hp439799, r := 282525, t := 245815, hrt := by decide, hc1 := Block36608.hc1439799, hpExp := Block36608.hpExp439799, ht := by decide },
  { original := ⟨36873, by norm_num⟩, p := 439853, hp := Block36608.hp439853, r := 190377, t := 368021, hrt := by decide, hc1 := Block36608.hc1439853, hpExp := Block36608.hpExp439853, ht := by decide },
  { original := ⟨36874, by norm_num⟩, p := 439853, hp := Block36608.hp439853, r := 202920, t := 227977, hrt := by decide, hc1 := Block36608.hc1439853, hpExp := Block36608.hpExp439853, ht := by decide },
  { original := ⟨36875, by norm_num⟩, p := 439853, hp := Block36608.hp439853, r := 352171, t := 283708, hrt := by decide, hc1 := Block36608.hc1439853, hpExp := Block36608.hpExp439853, ht := by decide },
  { original := ⟨36876, by norm_num⟩, p := 439861, hp := Block36608.hp439861, r := 223203, t := 32047, hrt := by decide, hc1 := Block36608.hc1439861, hpExp := Block36608.hpExp439861, ht := by decide },
  { original := ⟨36877, by norm_num⟩, p := 439883, hp := Block36608.hp439883, r := 223861, t := 254743, hrt := by decide, hc1 := Block36608.hc1439883, hpExp := Block36608.hpExp439883, ht := by decide },
  { original := ⟨36878, by norm_num⟩, p := 439949, hp := Block36608.hp439949, r := 17658, t := 385795, hrt := by decide, hc1 := Block36608.hc1439949, hpExp := Block36608.hpExp439949, ht := by decide },
  { original := ⟨36879, by norm_num⟩, p := 439949, hp := Block36608.hp439949, r := 17922, t := 197761, hrt := by decide, hc1 := Block36608.hc1439949, hpExp := Block36608.hpExp439949, ht := by decide },
  { original := ⟨36880, by norm_num⟩, p := 439949, hp := Block36608.hp439949, r := 56698, t := 296342, hrt := by decide, hc1 := Block36608.hc1439949, hpExp := Block36608.hpExp439949, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime36608 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert36608 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert36608_original : CertSeq 36608 cert36608 := by intro i; fin_cases i <;> rfl

theorem cert36608_rawRoot (i : Fin 256) : rawEval (cert36608 i).p (cert36608 i).r = 0 := by
  exact cert_rawRoot (cert36608 i)

@[simp] theorem prime36608_absNorm (i : Fin 256) :
    (prime36608 i).asIdeal.absNorm = (cert36608 i).p := by
  simp [prime36608]

@[simp] theorem prime36608_inertiaDeg (i : Fin 256) :
    (prime36608 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime36608]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert36608_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert36608_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime36608_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime36608_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
