import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block29952
theorem hp350429 : Nat.Prime 350429 := by norm_num
theorem hc1350429 : (K28Cubic.c1 : ZMod 350429) ≠ 0 := by decide
theorem hpExp350429 : ¬ 350429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 350429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp350437 : Nat.Prime 350437 := by norm_num
theorem hc1350437 : (K28Cubic.c1 : ZMod 350437) ≠ 0 := by decide
theorem hpExp350437 : ¬ 350437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 350437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp350443 : Nat.Prime 350443 := by norm_num
theorem hc1350443 : (K28Cubic.c1 : ZMod 350443) ≠ 0 := by decide
theorem hpExp350443 : ¬ 350443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 350443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp350447 : Nat.Prime 350447 := by norm_num
theorem hc1350447 : (K28Cubic.c1 : ZMod 350447) ≠ 0 := by decide
theorem hpExp350447 : ¬ 350447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 350447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp350453 : Nat.Prime 350453 := by norm_num
theorem hc1350453 : (K28Cubic.c1 : ZMod 350453) ≠ 0 := by decide
theorem hpExp350453 : ¬ 350453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 350453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp350459 : Nat.Prime 350459 := by norm_num
theorem hc1350459 : (K28Cubic.c1 : ZMod 350459) ≠ 0 := by decide
theorem hpExp350459 : ¬ 350459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 350459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp350503 : Nat.Prime 350503 := by norm_num
theorem hc1350503 : (K28Cubic.c1 : ZMod 350503) ≠ 0 := by decide
theorem hpExp350503 : ¬ 350503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 350503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp350549 : Nat.Prime 350549 := by norm_num
theorem hc1350549 : (K28Cubic.c1 : ZMod 350549) ≠ 0 := by decide
theorem hpExp350549 : ¬ 350549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 350549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp350561 : Nat.Prime 350561 := by norm_num
theorem hc1350561 : (K28Cubic.c1 : ZMod 350561) ≠ 0 := by decide
theorem hpExp350561 : ¬ 350561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 350561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp350617 : Nat.Prime 350617 := by norm_num
theorem hc1350617 : (K28Cubic.c1 : ZMod 350617) ≠ 0 := by decide
theorem hpExp350617 : ¬ 350617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 350617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp350621 : Nat.Prime 350621 := by norm_num
theorem hc1350621 : (K28Cubic.c1 : ZMod 350621) ≠ 0 := by decide
theorem hpExp350621 : ¬ 350621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 350621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp350629 : Nat.Prime 350629 := by norm_num
theorem hc1350629 : (K28Cubic.c1 : ZMod 350629) ≠ 0 := by decide
theorem hpExp350629 : ¬ 350629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 350629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp350657 : Nat.Prime 350657 := by norm_num
theorem hc1350657 : (K28Cubic.c1 : ZMod 350657) ≠ 0 := by decide
theorem hpExp350657 : ¬ 350657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 350657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp350663 : Nat.Prime 350663 := by norm_num
theorem hc1350663 : (K28Cubic.c1 : ZMod 350663) ≠ 0 := by decide
theorem hpExp350663 : ¬ 350663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 350663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp350677 : Nat.Prime 350677 := by norm_num
theorem hc1350677 : (K28Cubic.c1 : ZMod 350677) ≠ 0 := by decide
theorem hpExp350677 : ¬ 350677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 350677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp350699 : Nat.Prime 350699 := by norm_num
theorem hc1350699 : (K28Cubic.c1 : ZMod 350699) ≠ 0 := by decide
theorem hpExp350699 : ¬ 350699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 350699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp350719 : Nat.Prime 350719 := by norm_num
theorem hc1350719 : (K28Cubic.c1 : ZMod 350719) ≠ 0 := by decide
theorem hpExp350719 : ¬ 350719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 350719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp350729 : Nat.Prime 350729 := by norm_num
theorem hc1350729 : (K28Cubic.c1 : ZMod 350729) ≠ 0 := by decide
theorem hpExp350729 : ¬ 350729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 350729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp350731 : Nat.Prime 350731 := by norm_num
theorem hc1350731 : (K28Cubic.c1 : ZMod 350731) ≠ 0 := by decide
theorem hpExp350731 : ¬ 350731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 350731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp350737 : Nat.Prime 350737 := by norm_num
theorem hc1350737 : (K28Cubic.c1 : ZMod 350737) ≠ 0 := by decide
theorem hpExp350737 : ¬ 350737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 350737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp350767 : Nat.Prime 350767 := by norm_num
theorem hc1350767 : (K28Cubic.c1 : ZMod 350767) ≠ 0 := by decide
theorem hpExp350767 : ¬ 350767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 350767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp350783 : Nat.Prime 350783 := by norm_num
theorem hc1350783 : (K28Cubic.c1 : ZMod 350783) ≠ 0 := by decide
theorem hpExp350783 : ¬ 350783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 350783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp350803 : Nat.Prime 350803 := by norm_num
theorem hc1350803 : (K28Cubic.c1 : ZMod 350803) ≠ 0 := by decide
theorem hpExp350803 : ¬ 350803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 350803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp350809 : Nat.Prime 350809 := by norm_num
theorem hc1350809 : (K28Cubic.c1 : ZMod 350809) ≠ 0 := by decide
theorem hpExp350809 : ¬ 350809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 350809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp350869 : Nat.Prime 350869 := by norm_num
theorem hc1350869 : (K28Cubic.c1 : ZMod 350869) ≠ 0 := by decide
theorem hpExp350869 : ¬ 350869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 350869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp350881 : Nat.Prime 350881 := by norm_num
theorem hc1350881 : (K28Cubic.c1 : ZMod 350881) ≠ 0 := by decide
theorem hpExp350881 : ¬ 350881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 350881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp350887 : Nat.Prime 350887 := by norm_num
theorem hc1350887 : (K28Cubic.c1 : ZMod 350887) ≠ 0 := by decide
theorem hpExp350887 : ¬ 350887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 350887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp350947 : Nat.Prime 350947 := by norm_num
theorem hc1350947 : (K28Cubic.c1 : ZMod 350947) ≠ 0 := by decide
theorem hpExp350947 : ¬ 350947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 350947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp350971 : Nat.Prime 350971 := by norm_num
theorem hc1350971 : (K28Cubic.c1 : ZMod 350971) ≠ 0 := by decide
theorem hpExp350971 : ¬ 350971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 350971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp350981 : Nat.Prime 350981 := by norm_num
theorem hc1350981 : (K28Cubic.c1 : ZMod 350981) ≠ 0 := by decide
theorem hpExp350981 : ¬ 350981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 350981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp350983 : Nat.Prime 350983 := by norm_num
theorem hc1350983 : (K28Cubic.c1 : ZMod 350983) ≠ 0 := by decide
theorem hpExp350983 : ¬ 350983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 350983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp351011 : Nat.Prime 351011 := by norm_num
theorem hc1351011 : (K28Cubic.c1 : ZMod 351011) ≠ 0 := by decide
theorem hpExp351011 : ¬ 351011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 351011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp351023 : Nat.Prime 351023 := by norm_num
theorem hc1351023 : (K28Cubic.c1 : ZMod 351023) ≠ 0 := by decide
theorem hpExp351023 : ¬ 351023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 351023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp351031 : Nat.Prime 351031 := by norm_num
theorem hc1351031 : (K28Cubic.c1 : ZMod 351031) ≠ 0 := by decide
theorem hpExp351031 : ¬ 351031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 351031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp351037 : Nat.Prime 351037 := by norm_num
theorem hc1351037 : (K28Cubic.c1 : ZMod 351037) ≠ 0 := by decide
theorem hpExp351037 : ¬ 351037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 351037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp351041 : Nat.Prime 351041 := by norm_num
theorem hc1351041 : (K28Cubic.c1 : ZMod 351041) ≠ 0 := by decide
theorem hpExp351041 : ¬ 351041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 351041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp351047 : Nat.Prime 351047 := by norm_num
theorem hc1351047 : (K28Cubic.c1 : ZMod 351047) ≠ 0 := by decide
theorem hpExp351047 : ¬ 351047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 351047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp351053 : Nat.Prime 351053 := by norm_num
theorem hc1351053 : (K28Cubic.c1 : ZMod 351053) ≠ 0 := by decide
theorem hpExp351053 : ¬ 351053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 351053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp351059 : Nat.Prime 351059 := by norm_num
theorem hc1351059 : (K28Cubic.c1 : ZMod 351059) ≠ 0 := by decide
theorem hpExp351059 : ¬ 351059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 351059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp351061 : Nat.Prime 351061 := by norm_num
theorem hc1351061 : (K28Cubic.c1 : ZMod 351061) ≠ 0 := by decide
theorem hpExp351061 : ¬ 351061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 351061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp351121 : Nat.Prime 351121 := by norm_num
theorem hc1351121 : (K28Cubic.c1 : ZMod 351121) ≠ 0 := by decide
theorem hpExp351121 : ¬ 351121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 351121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp351157 : Nat.Prime 351157 := by norm_num
theorem hc1351157 : (K28Cubic.c1 : ZMod 351157) ≠ 0 := by decide
theorem hpExp351157 : ¬ 351157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 351157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp351223 : Nat.Prime 351223 := by norm_num
theorem hc1351223 : (K28Cubic.c1 : ZMod 351223) ≠ 0 := by decide
theorem hpExp351223 : ¬ 351223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 351223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp351229 : Nat.Prime 351229 := by norm_num
theorem hc1351229 : (K28Cubic.c1 : ZMod 351229) ≠ 0 := by decide
theorem hpExp351229 : ¬ 351229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 351229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp351257 : Nat.Prime 351257 := by norm_num
theorem hc1351257 : (K28Cubic.c1 : ZMod 351257) ≠ 0 := by decide
theorem hpExp351257 : ¬ 351257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 351257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp351259 : Nat.Prime 351259 := by norm_num
theorem hc1351259 : (K28Cubic.c1 : ZMod 351259) ≠ 0 := by decide
theorem hpExp351259 : ¬ 351259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 351259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp351287 : Nat.Prime 351287 := by norm_num
theorem hc1351287 : (K28Cubic.c1 : ZMod 351287) ≠ 0 := by decide
theorem hpExp351287 : ¬ 351287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 351287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp351289 : Nat.Prime 351289 := by norm_num
theorem hc1351289 : (K28Cubic.c1 : ZMod 351289) ≠ 0 := by decide
theorem hpExp351289 : ¬ 351289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 351289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp351293 : Nat.Prime 351293 := by norm_num
theorem hc1351293 : (K28Cubic.c1 : ZMod 351293) ≠ 0 := by decide
theorem hpExp351293 : ¬ 351293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 351293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp351311 : Nat.Prime 351311 := by norm_num
theorem hc1351311 : (K28Cubic.c1 : ZMod 351311) ≠ 0 := by decide
theorem hpExp351311 : ¬ 351311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 351311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp351341 : Nat.Prime 351341 := by norm_num
theorem hc1351341 : (K28Cubic.c1 : ZMod 351341) ≠ 0 := by decide
theorem hpExp351341 : ¬ 351341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 351341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp351347 : Nat.Prime 351347 := by norm_num
theorem hc1351347 : (K28Cubic.c1 : ZMod 351347) ≠ 0 := by decide
theorem hpExp351347 : ¬ 351347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 351347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp351359 : Nat.Prime 351359 := by norm_num
theorem hc1351359 : (K28Cubic.c1 : ZMod 351359) ≠ 0 := by decide
theorem hpExp351359 : ¬ 351359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 351359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp351361 : Nat.Prime 351361 := by norm_num
theorem hc1351361 : (K28Cubic.c1 : ZMod 351361) ≠ 0 := by decide
theorem hpExp351361 : ¬ 351361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 351361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp351401 : Nat.Prime 351401 := by norm_num
theorem hc1351401 : (K28Cubic.c1 : ZMod 351401) ≠ 0 := by decide
theorem hpExp351401 : ¬ 351401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 351401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp351413 : Nat.Prime 351413 := by norm_num
theorem hc1351413 : (K28Cubic.c1 : ZMod 351413) ≠ 0 := by decide
theorem hpExp351413 : ¬ 351413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 351413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp351427 : Nat.Prime 351427 := by norm_num
theorem hc1351427 : (K28Cubic.c1 : ZMod 351427) ≠ 0 := by decide
theorem hpExp351427 : ¬ 351427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 351427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp351437 : Nat.Prime 351437 := by norm_num
theorem hc1351437 : (K28Cubic.c1 : ZMod 351437) ≠ 0 := by decide
theorem hpExp351437 : ¬ 351437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 351437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp351457 : Nat.Prime 351457 := by norm_num
theorem hc1351457 : (K28Cubic.c1 : ZMod 351457) ≠ 0 := by decide
theorem hpExp351457 : ¬ 351457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 351457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp351469 : Nat.Prime 351469 := by norm_num
theorem hc1351469 : (K28Cubic.c1 : ZMod 351469) ≠ 0 := by decide
theorem hpExp351469 : ¬ 351469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 351469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp351497 : Nat.Prime 351497 := by norm_num
theorem hc1351497 : (K28Cubic.c1 : ZMod 351497) ≠ 0 := by decide
theorem hpExp351497 : ¬ 351497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 351497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp351503 : Nat.Prime 351503 := by norm_num
theorem hc1351503 : (K28Cubic.c1 : ZMod 351503) ≠ 0 := by decide
theorem hpExp351503 : ¬ 351503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 351503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp351517 : Nat.Prime 351517 := by norm_num
theorem hc1351517 : (K28Cubic.c1 : ZMod 351517) ≠ 0 := by decide
theorem hpExp351517 : ¬ 351517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 351517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp351529 : Nat.Prime 351529 := by norm_num
theorem hc1351529 : (K28Cubic.c1 : ZMod 351529) ≠ 0 := by decide
theorem hpExp351529 : ¬ 351529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 351529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp351551 : Nat.Prime 351551 := by norm_num
theorem hc1351551 : (K28Cubic.c1 : ZMod 351551) ≠ 0 := by decide
theorem hpExp351551 : ¬ 351551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 351551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp351563 : Nat.Prime 351563 := by norm_num
theorem hc1351563 : (K28Cubic.c1 : ZMod 351563) ≠ 0 := by decide
theorem hpExp351563 : ¬ 351563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 351563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp351587 : Nat.Prime 351587 := by norm_num
theorem hc1351587 : (K28Cubic.c1 : ZMod 351587) ≠ 0 := by decide
theorem hpExp351587 : ¬ 351587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 351587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp351653 : Nat.Prime 351653 := by norm_num
theorem hc1351653 : (K28Cubic.c1 : ZMod 351653) ≠ 0 := by decide
theorem hpExp351653 : ¬ 351653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 351653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp351661 : Nat.Prime 351661 := by norm_num
theorem hc1351661 : (K28Cubic.c1 : ZMod 351661) ≠ 0 := by decide
theorem hpExp351661 : ¬ 351661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 351661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp351707 : Nat.Prime 351707 := by norm_num
theorem hc1351707 : (K28Cubic.c1 : ZMod 351707) ≠ 0 := by decide
theorem hpExp351707 : ¬ 351707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 351707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp351731 : Nat.Prime 351731 := by norm_num
theorem hc1351731 : (K28Cubic.c1 : ZMod 351731) ≠ 0 := by decide
theorem hpExp351731 : ¬ 351731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 351731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp351733 : Nat.Prime 351733 := by norm_num
theorem hc1351733 : (K28Cubic.c1 : ZMod 351733) ≠ 0 := by decide
theorem hpExp351733 : ¬ 351733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 351733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp351749 : Nat.Prime 351749 := by norm_num
theorem hc1351749 : (K28Cubic.c1 : ZMod 351749) ≠ 0 := by decide
theorem hpExp351749 : ¬ 351749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 351749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp351751 : Nat.Prime 351751 := by norm_num
theorem hc1351751 : (K28Cubic.c1 : ZMod 351751) ≠ 0 := by decide
theorem hpExp351751 : ¬ 351751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 351751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp351763 : Nat.Prime 351763 := by norm_num
theorem hc1351763 : (K28Cubic.c1 : ZMod 351763) ≠ 0 := by decide
theorem hpExp351763 : ¬ 351763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 351763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp351779 : Nat.Prime 351779 := by norm_num
theorem hc1351779 : (K28Cubic.c1 : ZMod 351779) ≠ 0 := by decide
theorem hpExp351779 : ¬ 351779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 351779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp351797 : Nat.Prime 351797 := by norm_num
theorem hc1351797 : (K28Cubic.c1 : ZMod 351797) ≠ 0 := by decide
theorem hpExp351797 : ¬ 351797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 351797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp351829 : Nat.Prime 351829 := by norm_num
theorem hc1351829 : (K28Cubic.c1 : ZMod 351829) ≠ 0 := by decide
theorem hpExp351829 : ¬ 351829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 351829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp351847 : Nat.Prime 351847 := by norm_num
theorem hc1351847 : (K28Cubic.c1 : ZMod 351847) ≠ 0 := by decide
theorem hpExp351847 : ¬ 351847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 351847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp351851 : Nat.Prime 351851 := by norm_num
theorem hc1351851 : (K28Cubic.c1 : ZMod 351851) ≠ 0 := by decide
theorem hpExp351851 : ¬ 351851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 351851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp351859 : Nat.Prime 351859 := by norm_num
theorem hc1351859 : (K28Cubic.c1 : ZMod 351859) ≠ 0 := by decide
theorem hpExp351859 : ¬ 351859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 351859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp351863 : Nat.Prime 351863 := by norm_num
theorem hc1351863 : (K28Cubic.c1 : ZMod 351863) ≠ 0 := by decide
theorem hpExp351863 : ¬ 351863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 351863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp351887 : Nat.Prime 351887 := by norm_num
theorem hc1351887 : (K28Cubic.c1 : ZMod 351887) ≠ 0 := by decide
theorem hpExp351887 : ¬ 351887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 351887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp351919 : Nat.Prime 351919 := by norm_num
theorem hc1351919 : (K28Cubic.c1 : ZMod 351919) ≠ 0 := by decide
theorem hpExp351919 : ¬ 351919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 351919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp351931 : Nat.Prime 351931 := by norm_num
theorem hc1351931 : (K28Cubic.c1 : ZMod 351931) ≠ 0 := by decide
theorem hpExp351931 : ¬ 351931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 351931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp351959 : Nat.Prime 351959 := by norm_num
theorem hc1351959 : (K28Cubic.c1 : ZMod 351959) ≠ 0 := by decide
theorem hpExp351959 : ¬ 351959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 351959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp351971 : Nat.Prime 351971 := by norm_num
theorem hc1351971 : (K28Cubic.c1 : ZMod 351971) ≠ 0 := by decide
theorem hpExp351971 : ¬ 351971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 351971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp351991 : Nat.Prime 351991 := by norm_num
theorem hc1351991 : (K28Cubic.c1 : ZMod 351991) ≠ 0 := by decide
theorem hpExp351991 : ¬ 351991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 351991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp352007 : Nat.Prime 352007 := by norm_num
theorem hc1352007 : (K28Cubic.c1 : ZMod 352007) ≠ 0 := by decide
theorem hpExp352007 : ¬ 352007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 352007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp352021 : Nat.Prime 352021 := by norm_num
theorem hc1352021 : (K28Cubic.c1 : ZMod 352021) ≠ 0 := by decide
theorem hpExp352021 : ¬ 352021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 352021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp352043 : Nat.Prime 352043 := by norm_num
theorem hc1352043 : (K28Cubic.c1 : ZMod 352043) ≠ 0 := by decide
theorem hpExp352043 : ¬ 352043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 352043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp352049 : Nat.Prime 352049 := by norm_num
theorem hc1352049 : (K28Cubic.c1 : ZMod 352049) ≠ 0 := by decide
theorem hpExp352049 : ¬ 352049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 352049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp352057 : Nat.Prime 352057 := by norm_num
theorem hc1352057 : (K28Cubic.c1 : ZMod 352057) ≠ 0 := by decide
theorem hpExp352057 : ¬ 352057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 352057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp352069 : Nat.Prime 352069 := by norm_num
theorem hc1352069 : (K28Cubic.c1 : ZMod 352069) ≠ 0 := by decide
theorem hpExp352069 : ¬ 352069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 352069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp352073 : Nat.Prime 352073 := by norm_num
theorem hc1352073 : (K28Cubic.c1 : ZMod 352073) ≠ 0 := by decide
theorem hpExp352073 : ¬ 352073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 352073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp352081 : Nat.Prime 352081 := by norm_num
theorem hc1352081 : (K28Cubic.c1 : ZMod 352081) ≠ 0 := by decide
theorem hpExp352081 : ¬ 352081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 352081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp352109 : Nat.Prime 352109 := by norm_num
theorem hc1352109 : (K28Cubic.c1 : ZMod 352109) ≠ 0 := by decide
theorem hpExp352109 : ¬ 352109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 352109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp352111 : Nat.Prime 352111 := by norm_num
theorem hc1352111 : (K28Cubic.c1 : ZMod 352111) ≠ 0 := by decide
theorem hpExp352111 : ¬ 352111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 352111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp352133 : Nat.Prime 352133 := by norm_num
theorem hc1352133 : (K28Cubic.c1 : ZMod 352133) ≠ 0 := by decide
theorem hpExp352133 : ¬ 352133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 352133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp352181 : Nat.Prime 352181 := by norm_num
theorem hc1352181 : (K28Cubic.c1 : ZMod 352181) ≠ 0 := by decide
theorem hpExp352181 : ¬ 352181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 352181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp352193 : Nat.Prime 352193 := by norm_num
theorem hc1352193 : (K28Cubic.c1 : ZMod 352193) ≠ 0 := by decide
theorem hpExp352193 : ¬ 352193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 352193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp352217 : Nat.Prime 352217 := by norm_num
theorem hc1352217 : (K28Cubic.c1 : ZMod 352217) ≠ 0 := by decide
theorem hpExp352217 : ¬ 352217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 352217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp352229 : Nat.Prime 352229 := by norm_num
theorem hc1352229 : (K28Cubic.c1 : ZMod 352229) ≠ 0 := by decide
theorem hpExp352229 : ¬ 352229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 352229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp352249 : Nat.Prime 352249 := by norm_num
theorem hc1352249 : (K28Cubic.c1 : ZMod 352249) ≠ 0 := by decide
theorem hpExp352249 : ¬ 352249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 352249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp352273 : Nat.Prime 352273 := by norm_num
theorem hc1352273 : (K28Cubic.c1 : ZMod 352273) ≠ 0 := by decide
theorem hpExp352273 : ¬ 352273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 352273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp352309 : Nat.Prime 352309 := by norm_num
theorem hc1352309 : (K28Cubic.c1 : ZMod 352309) ≠ 0 := by decide
theorem hpExp352309 : ¬ 352309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 352309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp352327 : Nat.Prime 352327 := by norm_num
theorem hc1352327 : (K28Cubic.c1 : ZMod 352327) ≠ 0 := by decide
theorem hpExp352327 : ¬ 352327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 352327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp352349 : Nat.Prime 352349 := by norm_num
theorem hc1352349 : (K28Cubic.c1 : ZMod 352349) ≠ 0 := by decide
theorem hpExp352349 : ¬ 352349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 352349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp352357 : Nat.Prime 352357 := by norm_num
theorem hc1352357 : (K28Cubic.c1 : ZMod 352357) ≠ 0 := by decide
theorem hpExp352357 : ¬ 352357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 352357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp352369 : Nat.Prime 352369 := by norm_num
theorem hc1352369 : (K28Cubic.c1 : ZMod 352369) ≠ 0 := by decide
theorem hpExp352369 : ¬ 352369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 352369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp352381 : Nat.Prime 352381 := by norm_num
theorem hc1352381 : (K28Cubic.c1 : ZMod 352381) ≠ 0 := by decide
theorem hpExp352381 : ¬ 352381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 352381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp352403 : Nat.Prime 352403 := by norm_num
theorem hc1352403 : (K28Cubic.c1 : ZMod 352403) ≠ 0 := by decide
theorem hpExp352403 : ¬ 352403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 352403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp352411 : Nat.Prime 352411 := by norm_num
theorem hc1352411 : (K28Cubic.c1 : ZMod 352411) ≠ 0 := by decide
theorem hpExp352411 : ¬ 352411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 352411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp352421 : Nat.Prime 352421 := by norm_num
theorem hc1352421 : (K28Cubic.c1 : ZMod 352421) ≠ 0 := by decide
theorem hpExp352421 : ¬ 352421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 352421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp352441 : Nat.Prime 352441 := by norm_num
theorem hc1352441 : (K28Cubic.c1 : ZMod 352441) ≠ 0 := by decide
theorem hpExp352441 : ¬ 352441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 352441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp352463 : Nat.Prime 352463 := by norm_num
theorem hc1352463 : (K28Cubic.c1 : ZMod 352463) ≠ 0 := by decide
theorem hpExp352463 : ¬ 352463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 352463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp352481 : Nat.Prime 352481 := by norm_num
theorem hc1352481 : (K28Cubic.c1 : ZMod 352481) ≠ 0 := by decide
theorem hpExp352481 : ¬ 352481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 352481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp352489 : Nat.Prime 352489 := by norm_num
theorem hc1352489 : (K28Cubic.c1 : ZMod 352489) ≠ 0 := by decide
theorem hpExp352489 : ¬ 352489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 352489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp352493 : Nat.Prime 352493 := by norm_num
theorem hc1352493 : (K28Cubic.c1 : ZMod 352493) ≠ 0 := by decide
theorem hpExp352493 : ¬ 352493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 352493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp352523 : Nat.Prime 352523 := by norm_num
theorem hc1352523 : (K28Cubic.c1 : ZMod 352523) ≠ 0 := by decide
theorem hpExp352523 : ¬ 352523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 352523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp352543 : Nat.Prime 352543 := by norm_num
theorem hc1352543 : (K28Cubic.c1 : ZMod 352543) ≠ 0 := by decide
theorem hpExp352543 : ¬ 352543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 352543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp352549 : Nat.Prime 352549 := by norm_num
theorem hc1352549 : (K28Cubic.c1 : ZMod 352549) ≠ 0 := by decide
theorem hpExp352549 : ¬ 352549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 352549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp352607 : Nat.Prime 352607 := by norm_num
theorem hc1352607 : (K28Cubic.c1 : ZMod 352607) ≠ 0 := by decide
theorem hpExp352607 : ¬ 352607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 352607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp352619 : Nat.Prime 352619 := by norm_num
theorem hc1352619 : (K28Cubic.c1 : ZMod 352619) ≠ 0 := by decide
theorem hpExp352619 : ¬ 352619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 352619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp352633 : Nat.Prime 352633 := by norm_num
theorem hc1352633 : (K28Cubic.c1 : ZMod 352633) ≠ 0 := by decide
theorem hpExp352633 : ¬ 352633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 352633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp352661 : Nat.Prime 352661 := by norm_num
theorem hc1352661 : (K28Cubic.c1 : ZMod 352661) ≠ 0 := by decide
theorem hpExp352661 : ¬ 352661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 352661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp352691 : Nat.Prime 352691 := by norm_num
theorem hc1352691 : (K28Cubic.c1 : ZMod 352691) ≠ 0 := by decide
theorem hpExp352691 : ¬ 352691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 352691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp352711 : Nat.Prime 352711 := by norm_num
theorem hc1352711 : (K28Cubic.c1 : ZMod 352711) ≠ 0 := by decide
theorem hpExp352711 : ¬ 352711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 352711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp352739 : Nat.Prime 352739 := by norm_num
theorem hc1352739 : (K28Cubic.c1 : ZMod 352739) ≠ 0 := by decide
theorem hpExp352739 : ¬ 352739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 352739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp352741 : Nat.Prime 352741 := by norm_num
theorem hc1352741 : (K28Cubic.c1 : ZMod 352741) ≠ 0 := by decide
theorem hpExp352741 : ¬ 352741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 352741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp352753 : Nat.Prime 352753 := by norm_num
theorem hc1352753 : (K28Cubic.c1 : ZMod 352753) ≠ 0 := by decide
theorem hpExp352753 : ¬ 352753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 352753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp352757 : Nat.Prime 352757 := by norm_num
theorem hc1352757 : (K28Cubic.c1 : ZMod 352757) ≠ 0 := by decide
theorem hpExp352757 : ¬ 352757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 352757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp352771 : Nat.Prime 352771 := by norm_num
theorem hc1352771 : (K28Cubic.c1 : ZMod 352771) ≠ 0 := by decide
theorem hpExp352771 : ¬ 352771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 352771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp352817 : Nat.Prime 352817 := by norm_num
theorem hc1352817 : (K28Cubic.c1 : ZMod 352817) ≠ 0 := by decide
theorem hpExp352817 : ¬ 352817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 352817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp352837 : Nat.Prime 352837 := by norm_num
theorem hc1352837 : (K28Cubic.c1 : ZMod 352837) ≠ 0 := by decide
theorem hpExp352837 : ¬ 352837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 352837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp352841 : Nat.Prime 352841 := by norm_num
theorem hc1352841 : (K28Cubic.c1 : ZMod 352841) ≠ 0 := by decide
theorem hpExp352841 : ¬ 352841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 352841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp352853 : Nat.Prime 352853 := by norm_num
theorem hc1352853 : (K28Cubic.c1 : ZMod 352853) ≠ 0 := by decide
theorem hpExp352853 : ¬ 352853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 352853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp352883 : Nat.Prime 352883 := by norm_num
theorem hc1352883 : (K28Cubic.c1 : ZMod 352883) ≠ 0 := by decide
theorem hpExp352883 : ¬ 352883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 352883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp352909 : Nat.Prime 352909 := by norm_num
theorem hc1352909 : (K28Cubic.c1 : ZMod 352909) ≠ 0 := by decide
theorem hpExp352909 : ¬ 352909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 352909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp352931 : Nat.Prime 352931 := by norm_num
theorem hc1352931 : (K28Cubic.c1 : ZMod 352931) ≠ 0 := by decide
theorem hpExp352931 : ¬ 352931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 352931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp352939 : Nat.Prime 352939 := by norm_num
theorem hc1352939 : (K28Cubic.c1 : ZMod 352939) ≠ 0 := by decide
theorem hpExp352939 : ¬ 352939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 352939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp352973 : Nat.Prime 352973 := by norm_num
theorem hc1352973 : (K28Cubic.c1 : ZMod 352973) ≠ 0 := by decide
theorem hpExp352973 : ¬ 352973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 352973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp353011 : Nat.Prime 353011 := by norm_num
theorem hc1353011 : (K28Cubic.c1 : ZMod 353011) ≠ 0 := by decide
theorem hpExp353011 : ¬ 353011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 353011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp353021 : Nat.Prime 353021 := by norm_num
theorem hc1353021 : (K28Cubic.c1 : ZMod 353021) ≠ 0 := by decide
theorem hpExp353021 : ¬ 353021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 353021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp353047 : Nat.Prime 353047 := by norm_num
theorem hc1353047 : (K28Cubic.c1 : ZMod 353047) ≠ 0 := by decide
theorem hpExp353047 : ¬ 353047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 353047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp353081 : Nat.Prime 353081 := by norm_num
theorem hc1353081 : (K28Cubic.c1 : ZMod 353081) ≠ 0 := by decide
theorem hpExp353081 : ¬ 353081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 353081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp353099 : Nat.Prime 353099 := by norm_num
theorem hc1353099 : (K28Cubic.c1 : ZMod 353099) ≠ 0 := by decide
theorem hpExp353099 : ¬ 353099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 353099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp353117 : Nat.Prime 353117 := by norm_num
theorem hc1353117 : (K28Cubic.c1 : ZMod 353117) ≠ 0 := by decide
theorem hpExp353117 : ¬ 353117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 353117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp353137 : Nat.Prime 353137 := by norm_num
theorem hc1353137 : (K28Cubic.c1 : ZMod 353137) ≠ 0 := by decide
theorem hpExp353137 : ¬ 353137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 353137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp353147 : Nat.Prime 353147 := by norm_num
theorem hc1353147 : (K28Cubic.c1 : ZMod 353147) ≠ 0 := by decide
theorem hpExp353147 : ¬ 353147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 353147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp353149 : Nat.Prime 353149 := by norm_num
theorem hc1353149 : (K28Cubic.c1 : ZMod 353149) ≠ 0 := by decide
theorem hpExp353149 : ¬ 353149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 353149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp353161 : Nat.Prime 353161 := by norm_num
theorem hc1353161 : (K28Cubic.c1 : ZMod 353161) ≠ 0 := by decide
theorem hpExp353161 : ¬ 353161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 353161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp353173 : Nat.Prime 353173 := by norm_num
theorem hc1353173 : (K28Cubic.c1 : ZMod 353173) ≠ 0 := by decide
theorem hpExp353173 : ¬ 353173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 353173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp353201 : Nat.Prime 353201 := by norm_num
theorem hc1353201 : (K28Cubic.c1 : ZMod 353201) ≠ 0 := by decide
theorem hpExp353201 : ¬ 353201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 353201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp353203 : Nat.Prime 353203 := by norm_num
theorem hc1353203 : (K28Cubic.c1 : ZMod 353203) ≠ 0 := by decide
theorem hpExp353203 : ¬ 353203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 353203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp353263 : Nat.Prime 353263 := by norm_num
theorem hc1353263 : (K28Cubic.c1 : ZMod 353263) ≠ 0 := by decide
theorem hpExp353263 : ¬ 353263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 353263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp353317 : Nat.Prime 353317 := by norm_num
theorem hc1353317 : (K28Cubic.c1 : ZMod 353317) ≠ 0 := by decide
theorem hpExp353317 : ¬ 353317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 353317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp353321 : Nat.Prime 353321 := by norm_num
theorem hc1353321 : (K28Cubic.c1 : ZMod 353321) ≠ 0 := by decide
theorem hpExp353321 : ¬ 353321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 353321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp353333 : Nat.Prime 353333 := by norm_num
theorem hc1353333 : (K28Cubic.c1 : ZMod 353333) ≠ 0 := by decide
theorem hpExp353333 : ¬ 353333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 353333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp353341 : Nat.Prime 353341 := by norm_num
theorem hc1353341 : (K28Cubic.c1 : ZMod 353341) ≠ 0 := by decide
theorem hpExp353341 : ¬ 353341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 353341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp353359 : Nat.Prime 353359 := by norm_num
theorem hc1353359 : (K28Cubic.c1 : ZMod 353359) ≠ 0 := by decide
theorem hpExp353359 : ¬ 353359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 353359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp353389 : Nat.Prime 353389 := by norm_num
theorem hc1353389 : (K28Cubic.c1 : ZMod 353389) ≠ 0 := by decide
theorem hpExp353389 : ¬ 353389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 353389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp353411 : Nat.Prime 353411 := by norm_num
theorem hc1353411 : (K28Cubic.c1 : ZMod 353411) ≠ 0 := by decide
theorem hpExp353411 : ¬ 353411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 353411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp353429 : Nat.Prime 353429 := by norm_num
theorem hc1353429 : (K28Cubic.c1 : ZMod 353429) ≠ 0 := by decide
theorem hpExp353429 : ¬ 353429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 353429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp353453 : Nat.Prime 353453 := by norm_num
theorem hc1353453 : (K28Cubic.c1 : ZMod 353453) ≠ 0 := by decide
theorem hpExp353453 : ¬ 353453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 353453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp353459 : Nat.Prime 353459 := by norm_num
theorem hc1353459 : (K28Cubic.c1 : ZMod 353459) ≠ 0 := by decide
theorem hpExp353459 : ¬ 353459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 353459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp353471 : Nat.Prime 353471 := by norm_num
theorem hc1353471 : (K28Cubic.c1 : ZMod 353471) ≠ 0 := by decide
theorem hpExp353471 : ¬ 353471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 353471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp353501 : Nat.Prime 353501 := by norm_num
theorem hc1353501 : (K28Cubic.c1 : ZMod 353501) ≠ 0 := by decide
theorem hpExp353501 : ¬ 353501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 353501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp353527 : Nat.Prime 353527 := by norm_num
theorem hc1353527 : (K28Cubic.c1 : ZMod 353527) ≠ 0 := by decide
theorem hpExp353527 : ¬ 353527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 353527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp353531 : Nat.Prime 353531 := by norm_num
theorem hc1353531 : (K28Cubic.c1 : ZMod 353531) ≠ 0 := by decide
theorem hpExp353531 : ¬ 353531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 353531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp353567 : Nat.Prime 353567 := by norm_num
theorem hc1353567 : (K28Cubic.c1 : ZMod 353567) ≠ 0 := by decide
theorem hpExp353567 : ¬ 353567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 353567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp353611 : Nat.Prime 353611 := by norm_num
theorem hc1353611 : (K28Cubic.c1 : ZMod 353611) ≠ 0 := by decide
theorem hpExp353611 : ¬ 353611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 353611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp353629 : Nat.Prime 353629 := by norm_num
theorem hc1353629 : (K28Cubic.c1 : ZMod 353629) ≠ 0 := by decide
theorem hpExp353629 : ¬ 353629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 353629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp353641 : Nat.Prime 353641 := by norm_num
theorem hc1353641 : (K28Cubic.c1 : ZMod 353641) ≠ 0 := by decide
theorem hpExp353641 : ¬ 353641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 353641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp353657 : Nat.Prime 353657 := by norm_num
theorem hc1353657 : (K28Cubic.c1 : ZMod 353657) ≠ 0 := by decide
theorem hpExp353657 : ¬ 353657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 353657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp353677 : Nat.Prime 353677 := by norm_num
theorem hc1353677 : (K28Cubic.c1 : ZMod 353677) ≠ 0 := by decide
theorem hpExp353677 : ¬ 353677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 353677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp353681 : Nat.Prime 353681 := by norm_num
theorem hc1353681 : (K28Cubic.c1 : ZMod 353681) ≠ 0 := by decide
theorem hpExp353681 : ¬ 353681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 353681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp353699 : Nat.Prime 353699 := by norm_num
theorem hc1353699 : (K28Cubic.c1 : ZMod 353699) ≠ 0 := by decide
theorem hpExp353699 : ¬ 353699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 353699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block29952

/-- Raw-root certificates 29952 through 30207; original columns are stored explicitly. -/
def cert29952 : Fin 256 → RootCert := ![
  { original := ⟨29969, by norm_num⟩, p := 350429, hp := Block29952.hp350429, r := 222623, t := 253071, hrt := by decide, hc1 := Block29952.hc1350429, hpExp := Block29952.hpExp350429, ht := by decide },
  { original := ⟨29970, by norm_num⟩, p := 350437, hp := Block29952.hp350437, r := 244892, t := 338108, hrt := by decide, hc1 := Block29952.hc1350437, hpExp := Block29952.hpExp350437, ht := by decide },
  { original := ⟨29971, by norm_num⟩, p := 350443, hp := Block29952.hp350443, r := 144416, t := 259250, hrt := by decide, hc1 := Block29952.hc1350443, hpExp := Block29952.hpExp350443, ht := by decide },
  { original := ⟨29972, by norm_num⟩, p := 350447, hp := Block29952.hp350447, r := 36083, t := 304971, hrt := by decide, hc1 := Block29952.hc1350447, hpExp := Block29952.hpExp350447, ht := by decide },
  { original := ⟨29973, by norm_num⟩, p := 350447, hp := Block29952.hp350447, r := 265037, t := 99922, hrt := by decide, hc1 := Block29952.hc1350447, hpExp := Block29952.hpExp350447, ht := by decide },
  { original := ⟨29974, by norm_num⟩, p := 350447, hp := Block29952.hp350447, r := 341067, t := 296001, hrt := by decide, hc1 := Block29952.hc1350447, hpExp := Block29952.hpExp350447, ht := by decide },
  { original := ⟨29975, by norm_num⟩, p := 350453, hp := Block29952.hp350453, r := 145997, t := 216363, hrt := by decide, hc1 := Block29952.hc1350453, hpExp := Block29952.hpExp350453, ht := by decide },
  { original := ⟨29976, by norm_num⟩, p := 350453, hp := Block29952.hp350453, r := 311990, t := 166170, hrt := by decide, hc1 := Block29952.hc1350453, hpExp := Block29952.hpExp350453, ht := by decide },
  { original := ⟨29977, by norm_num⟩, p := 350453, hp := Block29952.hp350453, r := 338331, t := 318373, hrt := by decide, hc1 := Block29952.hc1350453, hpExp := Block29952.hpExp350453, ht := by decide },
  { original := ⟨29978, by norm_num⟩, p := 350459, hp := Block29952.hp350459, r := 78807, t := 230772, hrt := by decide, hc1 := Block29952.hc1350459, hpExp := Block29952.hpExp350459, ht := by decide },
  { original := ⟨29979, by norm_num⟩, p := 350503, hp := Block29952.hp350503, r := 307520, t := 292019, hrt := by decide, hc1 := Block29952.hc1350503, hpExp := Block29952.hpExp350503, ht := by decide },
  { original := ⟨29980, by norm_num⟩, p := 350549, hp := Block29952.hp350549, r := 222978, t := 74027, hrt := by decide, hc1 := Block29952.hc1350549, hpExp := Block29952.hpExp350549, ht := by decide },
  { original := ⟨29981, by norm_num⟩, p := 350549, hp := Block29952.hp350549, r := 237487, t := 46627, hrt := by decide, hc1 := Block29952.hc1350549, hpExp := Block29952.hpExp350549, ht := by decide },
  { original := ⟨29982, by norm_num⟩, p := 350549, hp := Block29952.hp350549, r := 298931, t := 229895, hrt := by decide, hc1 := Block29952.hc1350549, hpExp := Block29952.hpExp350549, ht := by decide },
  { original := ⟨29983, by norm_num⟩, p := 350561, hp := Block29952.hp350561, r := 283333, t := 161192, hrt := by decide, hc1 := Block29952.hc1350561, hpExp := Block29952.hpExp350561, ht := by decide },
  { original := ⟨29984, by norm_num⟩, p := 350617, hp := Block29952.hp350617, r := 117601, t := 195600, hrt := by decide, hc1 := Block29952.hc1350617, hpExp := Block29952.hpExp350617, ht := by decide },
  { original := ⟨29985, by norm_num⟩, p := 350621, hp := Block29952.hp350621, r := 55766, t := 54782, hrt := by decide, hc1 := Block29952.hc1350621, hpExp := Block29952.hpExp350621, ht := by decide },
  { original := ⟨29986, by norm_num⟩, p := 350629, hp := Block29952.hp350629, r := 3156, t := 47436, hrt := by decide, hc1 := Block29952.hc1350629, hpExp := Block29952.hpExp350629, ht := by decide },
  { original := ⟨29987, by norm_num⟩, p := 350629, hp := Block29952.hp350629, r := 182911, t := 125468, hrt := by decide, hc1 := Block29952.hc1350629, hpExp := Block29952.hpExp350629, ht := by decide },
  { original := ⟨29988, by norm_num⟩, p := 350629, hp := Block29952.hp350629, r := 301282, t := 177725, hrt := by decide, hc1 := Block29952.hc1350629, hpExp := Block29952.hpExp350629, ht := by decide },
  { original := ⟨29989, by norm_num⟩, p := 350657, hp := Block29952.hp350657, r := 311610, t := 159611, hrt := by decide, hc1 := Block29952.hc1350657, hpExp := Block29952.hpExp350657, ht := by decide },
  { original := ⟨29990, by norm_num⟩, p := 350663, hp := Block29952.hp350663, r := 123010, t := 150129, hrt := by decide, hc1 := Block29952.hc1350663, hpExp := Block29952.hpExp350663, ht := by decide },
  { original := ⟨29991, by norm_num⟩, p := 350663, hp := Block29952.hp350663, r := 235560, t := 237831, hrt := by decide, hc1 := Block29952.hc1350663, hpExp := Block29952.hpExp350663, ht := by decide },
  { original := ⟨29992, by norm_num⟩, p := 350663, hp := Block29952.hp350663, r := 286083, t := 313366, hrt := by decide, hc1 := Block29952.hc1350663, hpExp := Block29952.hpExp350663, ht := by decide },
  { original := ⟨29993, by norm_num⟩, p := 350677, hp := Block29952.hp350677, r := 31320, t := 208544, hrt := by decide, hc1 := Block29952.hc1350677, hpExp := Block29952.hpExp350677, ht := by decide },
  { original := ⟨29994, by norm_num⟩, p := 350699, hp := Block29952.hp350699, r := 309516, t := 258515, hrt := by decide, hc1 := Block29952.hc1350699, hpExp := Block29952.hpExp350699, ht := by decide },
  { original := ⟨29995, by norm_num⟩, p := 350719, hp := Block29952.hp350719, r := 94395, t := 196725, hrt := by decide, hc1 := Block29952.hc1350719, hpExp := Block29952.hpExp350719, ht := by decide },
  { original := ⟨29996, by norm_num⟩, p := 350729, hp := Block29952.hp350729, r := 134581, t := 197733, hrt := by decide, hc1 := Block29952.hc1350729, hpExp := Block29952.hpExp350729, ht := by decide },
  { original := ⟨29997, by norm_num⟩, p := 350729, hp := Block29952.hp350729, r := 308653, t := 18002, hrt := by decide, hc1 := Block29952.hc1350729, hpExp := Block29952.hpExp350729, ht := by decide },
  { original := ⟨29998, by norm_num⟩, p := 350729, hp := Block29952.hp350729, r := 346255, t := 134994, hrt := by decide, hc1 := Block29952.hc1350729, hpExp := Block29952.hpExp350729, ht := by decide },
  { original := ⟨29999, by norm_num⟩, p := 350731, hp := Block29952.hp350731, r := 266993, t := 172507, hrt := by decide, hc1 := Block29952.hc1350731, hpExp := Block29952.hpExp350731, ht := by decide },
  { original := ⟨30000, by norm_num⟩, p := 350731, hp := Block29952.hp350731, r := 334758, t := 323110, hrt := by decide, hc1 := Block29952.hc1350731, hpExp := Block29952.hpExp350731, ht := by decide },
  { original := ⟨30001, by norm_num⟩, p := 350731, hp := Block29952.hp350731, r := 338042, t := 205845, hrt := by decide, hc1 := Block29952.hc1350731, hpExp := Block29952.hpExp350731, ht := by decide },
  { original := ⟨30002, by norm_num⟩, p := 350737, hp := Block29952.hp350737, r := 102333, t := 335960, hrt := by decide, hc1 := Block29952.hc1350737, hpExp := Block29952.hpExp350737, ht := by decide },
  { original := ⟨30003, by norm_num⟩, p := 350767, hp := Block29952.hp350767, r := 296391, t := 13398, hrt := by decide, hc1 := Block29952.hc1350767, hpExp := Block29952.hpExp350767, ht := by decide },
  { original := ⟨30004, by norm_num⟩, p := 350783, hp := Block29952.hp350783, r := 127463, t := 199089, hrt := by decide, hc1 := Block29952.hc1350783, hpExp := Block29952.hpExp350783, ht := by decide },
  { original := ⟨30005, by norm_num⟩, p := 350803, hp := Block29952.hp350803, r := 273803, t := 326276, hrt := by decide, hc1 := Block29952.hc1350803, hpExp := Block29952.hpExp350803, ht := by decide },
  { original := ⟨30006, by norm_num⟩, p := 350809, hp := Block29952.hp350809, r := 142723, t := 106328, hrt := by decide, hc1 := Block29952.hc1350809, hpExp := Block29952.hpExp350809, ht := by decide },
  { original := ⟨30007, by norm_num⟩, p := 350869, hp := Block29952.hp350869, r := 329486, t := 332713, hrt := by decide, hc1 := Block29952.hc1350869, hpExp := Block29952.hpExp350869, ht := by decide },
  { original := ⟨30008, by norm_num⟩, p := 350881, hp := Block29952.hp350881, r := 36493, t := 118919, hrt := by decide, hc1 := Block29952.hc1350881, hpExp := Block29952.hpExp350881, ht := by decide },
  { original := ⟨30009, by norm_num⟩, p := 350887, hp := Block29952.hp350887, r := 81921, t := 82876, hrt := by decide, hc1 := Block29952.hc1350887, hpExp := Block29952.hpExp350887, ht := by decide },
  { original := ⟨30010, by norm_num⟩, p := 350947, hp := Block29952.hp350947, r := 213237, t := 174034, hrt := by decide, hc1 := Block29952.hc1350947, hpExp := Block29952.hpExp350947, ht := by decide },
  { original := ⟨30011, by norm_num⟩, p := 350971, hp := Block29952.hp350971, r := 75683, t := 241631, hrt := by decide, hc1 := Block29952.hc1350971, hpExp := Block29952.hpExp350971, ht := by decide },
  { original := ⟨30012, by norm_num⟩, p := 350971, hp := Block29952.hp350971, r := 170367, t := 23656, hrt := by decide, hc1 := Block29952.hc1350971, hpExp := Block29952.hpExp350971, ht := by decide },
  { original := ⟨30013, by norm_num⟩, p := 350971, hp := Block29952.hp350971, r := 277165, t := 85684, hrt := by decide, hc1 := Block29952.hc1350971, hpExp := Block29952.hpExp350971, ht := by decide },
  { original := ⟨30014, by norm_num⟩, p := 350981, hp := Block29952.hp350981, r := 247457, t := 101003, hrt := by decide, hc1 := Block29952.hc1350981, hpExp := Block29952.hpExp350981, ht := by decide },
  { original := ⟨30015, by norm_num⟩, p := 350983, hp := Block29952.hp350983, r := 262820, t := 318883, hrt := by decide, hc1 := Block29952.hc1350983, hpExp := Block29952.hpExp350983, ht := by decide },
  { original := ⟨30016, by norm_num⟩, p := 351011, hp := Block29952.hp351011, r := 286102, t := 113795, hrt := by decide, hc1 := Block29952.hc1351011, hpExp := Block29952.hpExp351011, ht := by decide },
  { original := ⟨30017, by norm_num⟩, p := 351023, hp := Block29952.hp351023, r := 205193, t := 298906, hrt := by decide, hc1 := Block29952.hc1351023, hpExp := Block29952.hpExp351023, ht := by decide },
  { original := ⟨30018, by norm_num⟩, p := 351031, hp := Block29952.hp351031, r := 46000, t := 286248, hrt := by decide, hc1 := Block29952.hc1351031, hpExp := Block29952.hpExp351031, ht := by decide },
  { original := ⟨30019, by norm_num⟩, p := 351031, hp := Block29952.hp351031, r := 172860, t := 35055, hrt := by decide, hc1 := Block29952.hc1351031, hpExp := Block29952.hpExp351031, ht := by decide },
  { original := ⟨30020, by norm_num⟩, p := 351031, hp := Block29952.hp351031, r := 221623, t := 29728, hrt := by decide, hc1 := Block29952.hc1351031, hpExp := Block29952.hpExp351031, ht := by decide },
  { original := ⟨30021, by norm_num⟩, p := 351037, hp := Block29952.hp351037, r := 270399, t := 147155, hrt := by decide, hc1 := Block29952.hc1351037, hpExp := Block29952.hpExp351037, ht := by decide },
  { original := ⟨30022, by norm_num⟩, p := 351041, hp := Block29952.hp351041, r := 45296, t := 196942, hrt := by decide, hc1 := Block29952.hc1351041, hpExp := Block29952.hpExp351041, ht := by decide },
  { original := ⟨30023, by norm_num⟩, p := 351047, hp := Block29952.hp351047, r := 214329, t := 277822, hrt := by decide, hc1 := Block29952.hc1351047, hpExp := Block29952.hpExp351047, ht := by decide },
  { original := ⟨30024, by norm_num⟩, p := 351053, hp := Block29952.hp351053, r := 337304, t := 160441, hrt := by decide, hc1 := Block29952.hc1351053, hpExp := Block29952.hpExp351053, ht := by decide },
  { original := ⟨30025, by norm_num⟩, p := 351059, hp := Block29952.hp351059, r := 82493, t := 184102, hrt := by decide, hc1 := Block29952.hc1351059, hpExp := Block29952.hpExp351059, ht := by decide },
  { original := ⟨30026, by norm_num⟩, p := 351061, hp := Block29952.hp351061, r := 31930, t := 251883, hrt := by decide, hc1 := Block29952.hc1351061, hpExp := Block29952.hpExp351061, ht := by decide },
  { original := ⟨30027, by norm_num⟩, p := 351061, hp := Block29952.hp351061, r := 116778, t := 289679, hrt := by decide, hc1 := Block29952.hc1351061, hpExp := Block29952.hpExp351061, ht := by decide },
  { original := ⟨30028, by norm_num⟩, p := 351061, hp := Block29952.hp351061, r := 132988, t := 160560, hrt := by decide, hc1 := Block29952.hc1351061, hpExp := Block29952.hpExp351061, ht := by decide },
  { original := ⟨30029, by norm_num⟩, p := 351121, hp := Block29952.hp351121, r := 28342, t := 12861, hrt := by decide, hc1 := Block29952.hc1351121, hpExp := Block29952.hpExp351121, ht := by decide },
  { original := ⟨30030, by norm_num⟩, p := 351121, hp := Block29952.hp351121, r := 132219, t := 28873, hrt := by decide, hc1 := Block29952.hc1351121, hpExp := Block29952.hpExp351121, ht := by decide },
  { original := ⟨30031, by norm_num⟩, p := 351121, hp := Block29952.hp351121, r := 211389, t := 309387, hrt := by decide, hc1 := Block29952.hc1351121, hpExp := Block29952.hpExp351121, ht := by decide },
  { original := ⟨30032, by norm_num⟩, p := 351157, hp := Block29952.hp351157, r := 28045, t := 141053, hrt := by decide, hc1 := Block29952.hc1351157, hpExp := Block29952.hpExp351157, ht := by decide },
  { original := ⟨30033, by norm_num⟩, p := 351157, hp := Block29952.hp351157, r := 102331, t := 41373, hrt := by decide, hc1 := Block29952.hc1351157, hpExp := Block29952.hpExp351157, ht := by decide },
  { original := ⟨30034, by norm_num⟩, p := 351157, hp := Block29952.hp351157, r := 216830, t := 168731, hrt := by decide, hc1 := Block29952.hc1351157, hpExp := Block29952.hpExp351157, ht := by decide },
  { original := ⟨30035, by norm_num⟩, p := 351223, hp := Block29952.hp351223, r := 50452, t := 237538, hrt := by decide, hc1 := Block29952.hc1351223, hpExp := Block29952.hpExp351223, ht := by decide },
  { original := ⟨30036, by norm_num⟩, p := 351223, hp := Block29952.hp351223, r := 70091, t := 211779, hrt := by decide, hc1 := Block29952.hc1351223, hpExp := Block29952.hpExp351223, ht := by decide },
  { original := ⟨30037, by norm_num⟩, p := 351223, hp := Block29952.hp351223, r := 91987, t := 253129, hrt := by decide, hc1 := Block29952.hc1351223, hpExp := Block29952.hpExp351223, ht := by decide },
  { original := ⟨30038, by norm_num⟩, p := 351229, hp := Block29952.hp351229, r := 168435, t := 244642, hrt := by decide, hc1 := Block29952.hc1351229, hpExp := Block29952.hpExp351229, ht := by decide },
  { original := ⟨30039, by norm_num⟩, p := 351257, hp := Block29952.hp351257, r := 202164, t := 69852, hrt := by decide, hc1 := Block29952.hc1351257, hpExp := Block29952.hpExp351257, ht := by decide },
  { original := ⟨30040, by norm_num⟩, p := 351259, hp := Block29952.hp351259, r := 106041, t := 293064, hrt := by decide, hc1 := Block29952.hc1351259, hpExp := Block29952.hpExp351259, ht := by decide },
  { original := ⟨30041, by norm_num⟩, p := 351287, hp := Block29952.hp351287, r := 215582, t := 171318, hrt := by decide, hc1 := Block29952.hc1351287, hpExp := Block29952.hpExp351287, ht := by decide },
  { original := ⟨30042, by norm_num⟩, p := 351289, hp := Block29952.hp351289, r := 70299, t := 230435, hrt := by decide, hc1 := Block29952.hc1351289, hpExp := Block29952.hpExp351289, ht := by decide },
  { original := ⟨30043, by norm_num⟩, p := 351289, hp := Block29952.hp351289, r := 111034, t := 32575, hrt := by decide, hc1 := Block29952.hc1351289, hpExp := Block29952.hpExp351289, ht := by decide },
  { original := ⟨30044, by norm_num⟩, p := 351289, hp := Block29952.hp351289, r := 156664, t := 88279, hrt := by decide, hc1 := Block29952.hc1351289, hpExp := Block29952.hpExp351289, ht := by decide },
  { original := ⟨30045, by norm_num⟩, p := 351293, hp := Block29952.hp351293, r := 846, t := 119270, hrt := by decide, hc1 := Block29952.hc1351293, hpExp := Block29952.hpExp351293, ht := by decide },
  { original := ⟨30046, by norm_num⟩, p := 351293, hp := Block29952.hp351293, r := 60130, t := 234585, hrt := by decide, hc1 := Block29952.hc1351293, hpExp := Block29952.hpExp351293, ht := by decide },
  { original := ⟨30047, by norm_num⟩, p := 351293, hp := Block29952.hp351293, r := 277840, t := 348731, hrt := by decide, hc1 := Block29952.hc1351293, hpExp := Block29952.hpExp351293, ht := by decide },
  { original := ⟨30048, by norm_num⟩, p := 351311, hp := Block29952.hp351311, r := 39387, t := 248184, hrt := by decide, hc1 := Block29952.hc1351311, hpExp := Block29952.hpExp351311, ht := by decide },
  { original := ⟨30049, by norm_num⟩, p := 351341, hp := Block29952.hp351341, r := 74250, t := 135699, hrt := by decide, hc1 := Block29952.hc1351341, hpExp := Block29952.hpExp351341, ht := by decide },
  { original := ⟨30050, by norm_num⟩, p := 351341, hp := Block29952.hp351341, r := 127915, t := 204888, hrt := by decide, hc1 := Block29952.hc1351341, hpExp := Block29952.hpExp351341, ht := by decide },
  { original := ⟨30051, by norm_num⟩, p := 351341, hp := Block29952.hp351341, r := 183480, t := 10754, hrt := by decide, hc1 := Block29952.hc1351341, hpExp := Block29952.hpExp351341, ht := by decide },
  { original := ⟨30052, by norm_num⟩, p := 351347, hp := Block29952.hp351347, r := 123002, t := 222263, hrt := by decide, hc1 := Block29952.hc1351347, hpExp := Block29952.hpExp351347, ht := by decide },
  { original := ⟨30053, by norm_num⟩, p := 351359, hp := Block29952.hp351359, r := 51156, t := 109443, hrt := by decide, hc1 := Block29952.hc1351359, hpExp := Block29952.hpExp351359, ht := by decide },
  { original := ⟨30054, by norm_num⟩, p := 351361, hp := Block29952.hp351361, r := 276922, t := 114771, hrt := by decide, hc1 := Block29952.hc1351361, hpExp := Block29952.hpExp351361, ht := by decide },
  { original := ⟨30055, by norm_num⟩, p := 351401, hp := Block29952.hp351401, r := 67848, t := 168816, hrt := by decide, hc1 := Block29952.hc1351401, hpExp := Block29952.hpExp351401, ht := by decide },
  { original := ⟨30056, by norm_num⟩, p := 351413, hp := Block29952.hp351413, r := 329988, t := 292321, hrt := by decide, hc1 := Block29952.hc1351413, hpExp := Block29952.hpExp351413, ht := by decide },
  { original := ⟨30057, by norm_num⟩, p := 351427, hp := Block29952.hp351427, r := 330171, t := 226304, hrt := by decide, hc1 := Block29952.hc1351427, hpExp := Block29952.hpExp351427, ht := by decide },
  { original := ⟨30058, by norm_num⟩, p := 351437, hp := Block29952.hp351437, r := 253026, t := 67755, hrt := by decide, hc1 := Block29952.hc1351437, hpExp := Block29952.hpExp351437, ht := by decide },
  { original := ⟨30059, by norm_num⟩, p := 351457, hp := Block29952.hp351457, r := 86195, t := 2676, hrt := by decide, hc1 := Block29952.hc1351457, hpExp := Block29952.hpExp351457, ht := by decide },
  { original := ⟨30060, by norm_num⟩, p := 351457, hp := Block29952.hp351457, r := 231640, t := 319069, hrt := by decide, hc1 := Block29952.hc1351457, hpExp := Block29952.hpExp351457, ht := by decide },
  { original := ⟨30061, by norm_num⟩, p := 351457, hp := Block29952.hp351457, r := 312156, t := 29712, hrt := by decide, hc1 := Block29952.hc1351457, hpExp := Block29952.hpExp351457, ht := by decide },
  { original := ⟨30062, by norm_num⟩, p := 351469, hp := Block29952.hp351469, r := 136901, t := 341755, hrt := by decide, hc1 := Block29952.hc1351469, hpExp := Block29952.hpExp351469, ht := by decide },
  { original := ⟨30063, by norm_num⟩, p := 351469, hp := Block29952.hp351469, r := 211802, t := 169257, hrt := by decide, hc1 := Block29952.hc1351469, hpExp := Block29952.hpExp351469, ht := by decide },
  { original := ⟨30064, by norm_num⟩, p := 351469, hp := Block29952.hp351469, r := 338365, t := 191926, hrt := by decide, hc1 := Block29952.hc1351469, hpExp := Block29952.hpExp351469, ht := by decide },
  { original := ⟨30065, by norm_num⟩, p := 351497, hp := Block29952.hp351497, r := 154042, t := 313567, hrt := by decide, hc1 := Block29952.hc1351497, hpExp := Block29952.hpExp351497, ht := by decide },
  { original := ⟨30066, by norm_num⟩, p := 351503, hp := Block29952.hp351503, r := 168650, t := 165840, hrt := by decide, hc1 := Block29952.hc1351503, hpExp := Block29952.hpExp351503, ht := by decide },
  { original := ⟨30067, by norm_num⟩, p := 351517, hp := Block29952.hp351517, r := 53913, t := 74933, hrt := by decide, hc1 := Block29952.hc1351517, hpExp := Block29952.hpExp351517, ht := by decide },
  { original := ⟨30068, by norm_num⟩, p := 351517, hp := Block29952.hp351517, r := 78086, t := 192833, hrt := by decide, hc1 := Block29952.hc1351517, hpExp := Block29952.hpExp351517, ht := by decide },
  { original := ⟨30069, by norm_num⟩, p := 351517, hp := Block29952.hp351517, r := 184694, t := 83751, hrt := by decide, hc1 := Block29952.hc1351517, hpExp := Block29952.hpExp351517, ht := by decide },
  { original := ⟨30070, by norm_num⟩, p := 351529, hp := Block29952.hp351529, r := 37224, t := 321454, hrt := by decide, hc1 := Block29952.hc1351529, hpExp := Block29952.hpExp351529, ht := by decide },
  { original := ⟨30071, by norm_num⟩, p := 351529, hp := Block29952.hp351529, r := 61858, t := 21058, hrt := by decide, hc1 := Block29952.hc1351529, hpExp := Block29952.hpExp351529, ht := by decide },
  { original := ⟨30072, by norm_num⟩, p := 351529, hp := Block29952.hp351529, r := 164947, t := 9017, hrt := by decide, hc1 := Block29952.hc1351529, hpExp := Block29952.hpExp351529, ht := by decide },
  { original := ⟨30073, by norm_num⟩, p := 351551, hp := Block29952.hp351551, r := 243805, t := 56564, hrt := by decide, hc1 := Block29952.hc1351551, hpExp := Block29952.hpExp351551, ht := by decide },
  { original := ⟨30074, by norm_num⟩, p := 351563, hp := Block29952.hp351563, r := 250368, t := 78872, hrt := by decide, hc1 := Block29952.hc1351563, hpExp := Block29952.hpExp351563, ht := by decide },
  { original := ⟨30075, by norm_num⟩, p := 351587, hp := Block29952.hp351587, r := 246130, t := 148702, hrt := by decide, hc1 := Block29952.hc1351587, hpExp := Block29952.hpExp351587, ht := by decide },
  { original := ⟨30076, by norm_num⟩, p := 351653, hp := Block29952.hp351653, r := 6546, t := 83657, hrt := by decide, hc1 := Block29952.hc1351653, hpExp := Block29952.hpExp351653, ht := by decide },
  { original := ⟨30077, by norm_num⟩, p := 351653, hp := Block29952.hp351653, r := 163597, t := 51913, hrt := by decide, hc1 := Block29952.hc1351653, hpExp := Block29952.hpExp351653, ht := by decide },
  { original := ⟨30078, by norm_num⟩, p := 351653, hp := Block29952.hp351653, r := 238908, t := 216083, hrt := by decide, hc1 := Block29952.hc1351653, hpExp := Block29952.hpExp351653, ht := by decide },
  { original := ⟨30079, by norm_num⟩, p := 351661, hp := Block29952.hp351661, r := 48285, t := 185047, hrt := by decide, hc1 := Block29952.hc1351661, hpExp := Block29952.hpExp351661, ht := by decide },
  { original := ⟨30080, by norm_num⟩, p := 351707, hp := Block29952.hp351707, r := 316472, t := 177243, hrt := by decide, hc1 := Block29952.hc1351707, hpExp := Block29952.hpExp351707, ht := by decide },
  { original := ⟨30081, by norm_num⟩, p := 351731, hp := Block29952.hp351731, r := 295974, t := 114118, hrt := by decide, hc1 := Block29952.hc1351731, hpExp := Block29952.hpExp351731, ht := by decide },
  { original := ⟨30082, by norm_num⟩, p := 351733, hp := Block29952.hp351733, r := 222346, t := 326370, hrt := by decide, hc1 := Block29952.hc1351733, hpExp := Block29952.hpExp351733, ht := by decide },
  { original := ⟨30083, by norm_num⟩, p := 351749, hp := Block29952.hp351749, r := 183786, t := 73159, hrt := by decide, hc1 := Block29952.hc1351749, hpExp := Block29952.hpExp351749, ht := by decide },
  { original := ⟨30084, by norm_num⟩, p := 351751, hp := Block29952.hp351751, r := 102561, t := 234709, hrt := by decide, hc1 := Block29952.hc1351751, hpExp := Block29952.hpExp351751, ht := by decide },
  { original := ⟨30085, by norm_num⟩, p := 351751, hp := Block29952.hp351751, r := 197526, t := 55877, hrt := by decide, hc1 := Block29952.hc1351751, hpExp := Block29952.hpExp351751, ht := by decide },
  { original := ⟨30086, by norm_num⟩, p := 351751, hp := Block29952.hp351751, r := 296794, t := 61165, hrt := by decide, hc1 := Block29952.hc1351751, hpExp := Block29952.hpExp351751, ht := by decide },
  { original := ⟨30087, by norm_num⟩, p := 351763, hp := Block29952.hp351763, r := 340178, t := 191056, hrt := by decide, hc1 := Block29952.hc1351763, hpExp := Block29952.hpExp351763, ht := by decide },
  { original := ⟨30088, by norm_num⟩, p := 351779, hp := Block29952.hp351779, r := 291513, t := 269044, hrt := by decide, hc1 := Block29952.hc1351779, hpExp := Block29952.hpExp351779, ht := by decide },
  { original := ⟨30089, by norm_num⟩, p := 351797, hp := Block29952.hp351797, r := 88554, t := 162288, hrt := by decide, hc1 := Block29952.hc1351797, hpExp := Block29952.hpExp351797, ht := by decide },
  { original := ⟨30090, by norm_num⟩, p := 351797, hp := Block29952.hp351797, r := 268563, t := 269880, hrt := by decide, hc1 := Block29952.hc1351797, hpExp := Block29952.hpExp351797, ht := by decide },
  { original := ⟨30091, by norm_num⟩, p := 351797, hp := Block29952.hp351797, r := 289532, t := 271426, hrt := by decide, hc1 := Block29952.hc1351797, hpExp := Block29952.hpExp351797, ht := by decide },
  { original := ⟨30092, by norm_num⟩, p := 351829, hp := Block29952.hp351829, r := 113377, t := 273550, hrt := by decide, hc1 := Block29952.hc1351829, hpExp := Block29952.hpExp351829, ht := by decide },
  { original := ⟨30093, by norm_num⟩, p := 351847, hp := Block29952.hp351847, r := 35439, t := 29685, hrt := by decide, hc1 := Block29952.hc1351847, hpExp := Block29952.hpExp351847, ht := by decide },
  { original := ⟨30094, by norm_num⟩, p := 351847, hp := Block29952.hp351847, r := 55192, t := 201697, hrt := by decide, hc1 := Block29952.hc1351847, hpExp := Block29952.hpExp351847, ht := by decide },
  { original := ⟨30095, by norm_num⟩, p := 351847, hp := Block29952.hp351847, r := 151075, t := 120465, hrt := by decide, hc1 := Block29952.hc1351847, hpExp := Block29952.hpExp351847, ht := by decide },
  { original := ⟨30096, by norm_num⟩, p := 351851, hp := Block29952.hp351851, r := 148439, t := 124430, hrt := by decide, hc1 := Block29952.hc1351851, hpExp := Block29952.hpExp351851, ht := by decide },
  { original := ⟨30097, by norm_num⟩, p := 351859, hp := Block29952.hp351859, r := 18741, t := 342133, hrt := by decide, hc1 := Block29952.hc1351859, hpExp := Block29952.hpExp351859, ht := by decide },
  { original := ⟨30098, by norm_num⟩, p := 351863, hp := Block29952.hp351863, r := 155452, t := 100374, hrt := by decide, hc1 := Block29952.hc1351863, hpExp := Block29952.hpExp351863, ht := by decide },
  { original := ⟨30099, by norm_num⟩, p := 351887, hp := Block29952.hp351887, r := 142764, t := 42827, hrt := by decide, hc1 := Block29952.hc1351887, hpExp := Block29952.hpExp351887, ht := by decide },
  { original := ⟨30100, by norm_num⟩, p := 351919, hp := Block29952.hp351919, r := 99784, t := 212364, hrt := by decide, hc1 := Block29952.hc1351919, hpExp := Block29952.hpExp351919, ht := by decide },
  { original := ⟨30101, by norm_num⟩, p := 351931, hp := Block29952.hp351931, r := 242114, t := 45154, hrt := by decide, hc1 := Block29952.hc1351931, hpExp := Block29952.hpExp351931, ht := by decide },
  { original := ⟨30102, by norm_num⟩, p := 351959, hp := Block29952.hp351959, r := 335724, t := 193425, hrt := by decide, hc1 := Block29952.hc1351959, hpExp := Block29952.hpExp351959, ht := by decide },
  { original := ⟨30103, by norm_num⟩, p := 351971, hp := Block29952.hp351971, r := 63641, t := 240338, hrt := by decide, hc1 := Block29952.hc1351971, hpExp := Block29952.hpExp351971, ht := by decide },
  { original := ⟨30104, by norm_num⟩, p := 351971, hp := Block29952.hp351971, r := 151319, t := 322850, hrt := by decide, hc1 := Block29952.hc1351971, hpExp := Block29952.hpExp351971, ht := by decide },
  { original := ⟨30105, by norm_num⟩, p := 351971, hp := Block29952.hp351971, r := 347263, t := 140754, hrt := by decide, hc1 := Block29952.hc1351971, hpExp := Block29952.hpExp351971, ht := by decide },
  { original := ⟨30106, by norm_num⟩, p := 351991, hp := Block29952.hp351991, r := 116331, t := 170219, hrt := by decide, hc1 := Block29952.hc1351991, hpExp := Block29952.hpExp351991, ht := by decide },
  { original := ⟨30107, by norm_num⟩, p := 352007, hp := Block29952.hp352007, r := 254285, t := 260234, hrt := by decide, hc1 := Block29952.hc1352007, hpExp := Block29952.hpExp352007, ht := by decide },
  { original := ⟨30108, by norm_num⟩, p := 352021, hp := Block29952.hp352021, r := 118341, t := 327122, hrt := by decide, hc1 := Block29952.hc1352021, hpExp := Block29952.hpExp352021, ht := by decide },
  { original := ⟨30109, by norm_num⟩, p := 352043, hp := Block29952.hp352043, r := 11834, t := 10816, hrt := by decide, hc1 := Block29952.hc1352043, hpExp := Block29952.hpExp352043, ht := by decide },
  { original := ⟨30110, by norm_num⟩, p := 352049, hp := Block29952.hp352049, r := 83368, t := 1747, hrt := by decide, hc1 := Block29952.hc1352049, hpExp := Block29952.hpExp352049, ht := by decide },
  { original := ⟨30111, by norm_num⟩, p := 352057, hp := Block29952.hp352057, r := 322718, t := 88756, hrt := by decide, hc1 := Block29952.hc1352057, hpExp := Block29952.hpExp352057, ht := by decide },
  { original := ⟨30112, by norm_num⟩, p := 352069, hp := Block29952.hp352069, r := 54363, t := 7197, hrt := by decide, hc1 := Block29952.hc1352069, hpExp := Block29952.hpExp352069, ht := by decide },
  { original := ⟨30113, by norm_num⟩, p := 352073, hp := Block29952.hp352073, r := 185008, t := 216230, hrt := by decide, hc1 := Block29952.hc1352073, hpExp := Block29952.hpExp352073, ht := by decide },
  { original := ⟨30114, by norm_num⟩, p := 352081, hp := Block29952.hp352081, r := 276989, t := 88169, hrt := by decide, hc1 := Block29952.hc1352081, hpExp := Block29952.hpExp352081, ht := by decide },
  { original := ⟨30115, by norm_num⟩, p := 352109, hp := Block29952.hp352109, r := 200579, t := 101836, hrt := by decide, hc1 := Block29952.hc1352109, hpExp := Block29952.hpExp352109, ht := by decide },
  { original := ⟨30116, by norm_num⟩, p := 352111, hp := Block29952.hp352111, r := 78645, t := 115973, hrt := by decide, hc1 := Block29952.hc1352111, hpExp := Block29952.hpExp352111, ht := by decide },
  { original := ⟨30117, by norm_num⟩, p := 352133, hp := Block29952.hp352133, r := 58358, t := 315328, hrt := by decide, hc1 := Block29952.hc1352133, hpExp := Block29952.hpExp352133, ht := by decide },
  { original := ⟨30118, by norm_num⟩, p := 352181, hp := Block29952.hp352181, r := 91778, t := 190645, hrt := by decide, hc1 := Block29952.hc1352181, hpExp := Block29952.hpExp352181, ht := by decide },
  { original := ⟨30119, by norm_num⟩, p := 352193, hp := Block29952.hp352193, r := 269505, t := 139972, hrt := by decide, hc1 := Block29952.hc1352193, hpExp := Block29952.hpExp352193, ht := by decide },
  { original := ⟨30120, by norm_num⟩, p := 352217, hp := Block29952.hp352217, r := 235422, t := 250226, hrt := by decide, hc1 := Block29952.hc1352217, hpExp := Block29952.hpExp352217, ht := by decide },
  { original := ⟨30121, by norm_num⟩, p := 352229, hp := Block29952.hp352229, r := 97838, t := 339797, hrt := by decide, hc1 := Block29952.hc1352229, hpExp := Block29952.hpExp352229, ht := by decide },
  { original := ⟨30122, by norm_num⟩, p := 352249, hp := Block29952.hp352249, r := 16897, t := 314935, hrt := by decide, hc1 := Block29952.hc1352249, hpExp := Block29952.hpExp352249, ht := by decide },
  { original := ⟨30123, by norm_num⟩, p := 352249, hp := Block29952.hp352249, r := 232940, t := 194617, hrt := by decide, hc1 := Block29952.hc1352249, hpExp := Block29952.hpExp352249, ht := by decide },
  { original := ⟨30124, by norm_num⟩, p := 352249, hp := Block29952.hp352249, r := 258783, t := 194946, hrt := by decide, hc1 := Block29952.hc1352249, hpExp := Block29952.hpExp352249, ht := by decide },
  { original := ⟨30125, by norm_num⟩, p := 352273, hp := Block29952.hp352273, r := 144385, t := 64845, hrt := by decide, hc1 := Block29952.hc1352273, hpExp := Block29952.hpExp352273, ht := by decide },
  { original := ⟨30126, by norm_num⟩, p := 352309, hp := Block29952.hp352309, r := 162110, t := 15773, hrt := by decide, hc1 := Block29952.hc1352309, hpExp := Block29952.hpExp352309, ht := by decide },
  { original := ⟨30127, by norm_num⟩, p := 352327, hp := Block29952.hp352327, r := 58624, t := 104911, hrt := by decide, hc1 := Block29952.hc1352327, hpExp := Block29952.hpExp352327, ht := by decide },
  { original := ⟨30128, by norm_num⟩, p := 352349, hp := Block29952.hp352349, r := 147691, t := 120653, hrt := by decide, hc1 := Block29952.hc1352349, hpExp := Block29952.hpExp352349, ht := by decide },
  { original := ⟨30129, by norm_num⟩, p := 352357, hp := Block29952.hp352357, r := 89820, t := 61214, hrt := by decide, hc1 := Block29952.hc1352357, hpExp := Block29952.hpExp352357, ht := by decide },
  { original := ⟨30130, by norm_num⟩, p := 352357, hp := Block29952.hp352357, r := 126023, t := 89042, hrt := by decide, hc1 := Block29952.hc1352357, hpExp := Block29952.hpExp352357, ht := by decide },
  { original := ⟨30131, by norm_num⟩, p := 352357, hp := Block29952.hp352357, r := 338836, t := 202101, hrt := by decide, hc1 := Block29952.hc1352357, hpExp := Block29952.hpExp352357, ht := by decide },
  { original := ⟨30132, by norm_num⟩, p := 352369, hp := Block29952.hp352369, r := 338735, t := 238700, hrt := by decide, hc1 := Block29952.hc1352369, hpExp := Block29952.hpExp352369, ht := by decide },
  { original := ⟨30133, by norm_num⟩, p := 352381, hp := Block29952.hp352381, r := 144935, t := 289639, hrt := by decide, hc1 := Block29952.hc1352381, hpExp := Block29952.hpExp352381, ht := by decide },
  { original := ⟨30134, by norm_num⟩, p := 352403, hp := Block29952.hp352403, r := 268719, t := 172314, hrt := by decide, hc1 := Block29952.hc1352403, hpExp := Block29952.hpExp352403, ht := by decide },
  { original := ⟨30135, by norm_num⟩, p := 352411, hp := Block29952.hp352411, r := 105578, t := 172121, hrt := by decide, hc1 := Block29952.hc1352411, hpExp := Block29952.hpExp352411, ht := by decide },
  { original := ⟨30136, by norm_num⟩, p := 352411, hp := Block29952.hp352411, r := 266818, t := 300758, hrt := by decide, hc1 := Block29952.hc1352411, hpExp := Block29952.hpExp352411, ht := by decide },
  { original := ⟨30137, by norm_num⟩, p := 352411, hp := Block29952.hp352411, r := 349339, t := 231943, hrt := by decide, hc1 := Block29952.hc1352411, hpExp := Block29952.hpExp352411, ht := by decide },
  { original := ⟨30138, by norm_num⟩, p := 352421, hp := Block29952.hp352421, r := 138653, t := 170712, hrt := by decide, hc1 := Block29952.hc1352421, hpExp := Block29952.hpExp352421, ht := by decide },
  { original := ⟨30139, by norm_num⟩, p := 352421, hp := Block29952.hp352421, r := 189415, t := 166674, hrt := by decide, hc1 := Block29952.hc1352421, hpExp := Block29952.hpExp352421, ht := by decide },
  { original := ⟨30140, by norm_num⟩, p := 352421, hp := Block29952.hp352421, r := 321182, t := 15035, hrt := by decide, hc1 := Block29952.hc1352421, hpExp := Block29952.hpExp352421, ht := by decide },
  { original := ⟨30141, by norm_num⟩, p := 352441, hp := Block29952.hp352441, r := 114324, t := 59607, hrt := by decide, hc1 := Block29952.hc1352441, hpExp := Block29952.hpExp352441, ht := by decide },
  { original := ⟨30142, by norm_num⟩, p := 352463, hp := Block29952.hp352463, r := 269293, t := 101877, hrt := by decide, hc1 := Block29952.hc1352463, hpExp := Block29952.hpExp352463, ht := by decide },
  { original := ⟨30143, by norm_num⟩, p := 352481, hp := Block29952.hp352481, r := 240773, t := 240060, hrt := by decide, hc1 := Block29952.hc1352481, hpExp := Block29952.hpExp352481, ht := by decide },
  { original := ⟨30144, by norm_num⟩, p := 352489, hp := Block29952.hp352489, r := 84881, t := 155304, hrt := by decide, hc1 := Block29952.hc1352489, hpExp := Block29952.hpExp352489, ht := by decide },
  { original := ⟨30145, by norm_num⟩, p := 352493, hp := Block29952.hp352493, r := 340259, t := 265151, hrt := by decide, hc1 := Block29952.hc1352493, hpExp := Block29952.hpExp352493, ht := by decide },
  { original := ⟨30146, by norm_num⟩, p := 352523, hp := Block29952.hp352523, r := 10810, t := 150231, hrt := by decide, hc1 := Block29952.hc1352523, hpExp := Block29952.hpExp352523, ht := by decide },
  { original := ⟨30147, by norm_num⟩, p := 352543, hp := Block29952.hp352543, r := 61134, t := 349853, hrt := by decide, hc1 := Block29952.hc1352543, hpExp := Block29952.hpExp352543, ht := by decide },
  { original := ⟨30148, by norm_num⟩, p := 352549, hp := Block29952.hp352549, r := 186651, t := 106097, hrt := by decide, hc1 := Block29952.hc1352549, hpExp := Block29952.hpExp352549, ht := by decide },
  { original := ⟨30149, by norm_num⟩, p := 352607, hp := Block29952.hp352607, r := 314448, t := 168372, hrt := by decide, hc1 := Block29952.hc1352607, hpExp := Block29952.hpExp352607, ht := by decide },
  { original := ⟨30150, by norm_num⟩, p := 352619, hp := Block29952.hp352619, r := 352491, t := 83067, hrt := by decide, hc1 := Block29952.hc1352619, hpExp := Block29952.hpExp352619, ht := by decide },
  { original := ⟨30151, by norm_num⟩, p := 352633, hp := Block29952.hp352633, r := 54806, t := 81233, hrt := by decide, hc1 := Block29952.hc1352633, hpExp := Block29952.hpExp352633, ht := by decide },
  { original := ⟨30152, by norm_num⟩, p := 352633, hp := Block29952.hp352633, r := 81634, t := 209568, hrt := by decide, hc1 := Block29952.hc1352633, hpExp := Block29952.hpExp352633, ht := by decide },
  { original := ⟨30153, by norm_num⟩, p := 352633, hp := Block29952.hp352633, r := 292102, t := 61832, hrt := by decide, hc1 := Block29952.hc1352633, hpExp := Block29952.hpExp352633, ht := by decide },
  { original := ⟨30154, by norm_num⟩, p := 352661, hp := Block29952.hp352661, r := 318303, t := 244961, hrt := by decide, hc1 := Block29952.hc1352661, hpExp := Block29952.hpExp352661, ht := by decide },
  { original := ⟨30155, by norm_num⟩, p := 352691, hp := Block29952.hp352691, r := 49393, t := 253599, hrt := by decide, hc1 := Block29952.hc1352691, hpExp := Block29952.hpExp352691, ht := by decide },
  { original := ⟨30156, by norm_num⟩, p := 352711, hp := Block29952.hp352711, r := 152550, t := 336036, hrt := by decide, hc1 := Block29952.hc1352711, hpExp := Block29952.hpExp352711, ht := by decide },
  { original := ⟨30157, by norm_num⟩, p := 352739, hp := Block29952.hp352739, r := 54020, t := 196599, hrt := by decide, hc1 := Block29952.hc1352739, hpExp := Block29952.hpExp352739, ht := by decide },
  { original := ⟨30158, by norm_num⟩, p := 352739, hp := Block29952.hp352739, r := 291326, t := 259390, hrt := by decide, hc1 := Block29952.hc1352739, hpExp := Block29952.hpExp352739, ht := by decide },
  { original := ⟨30159, by norm_num⟩, p := 352739, hp := Block29952.hp352739, r := 306702, t := 249489, hrt := by decide, hc1 := Block29952.hc1352739, hpExp := Block29952.hpExp352739, ht := by decide },
  { original := ⟨30160, by norm_num⟩, p := 352741, hp := Block29952.hp352741, r := 187263, t := 277075, hrt := by decide, hc1 := Block29952.hc1352741, hpExp := Block29952.hpExp352741, ht := by decide },
  { original := ⟨30161, by norm_num⟩, p := 352753, hp := Block29952.hp352753, r := 22396, t := 257639, hrt := by decide, hc1 := Block29952.hc1352753, hpExp := Block29952.hpExp352753, ht := by decide },
  { original := ⟨30162, by norm_num⟩, p := 352757, hp := Block29952.hp352757, r := 208891, t := 329333, hrt := by decide, hc1 := Block29952.hc1352757, hpExp := Block29952.hpExp352757, ht := by decide },
  { original := ⟨30163, by norm_num⟩, p := 352771, hp := Block29952.hp352771, r := 344212, t := 207556, hrt := by decide, hc1 := Block29952.hc1352771, hpExp := Block29952.hpExp352771, ht := by decide },
  { original := ⟨30164, by norm_num⟩, p := 352817, hp := Block29952.hp352817, r := 21899, t := 237687, hrt := by decide, hc1 := Block29952.hc1352817, hpExp := Block29952.hpExp352817, ht := by decide },
  { original := ⟨30165, by norm_num⟩, p := 352837, hp := Block29952.hp352837, r := 119789, t := 107931, hrt := by decide, hc1 := Block29952.hc1352837, hpExp := Block29952.hpExp352837, ht := by decide },
  { original := ⟨30166, by norm_num⟩, p := 352837, hp := Block29952.hp352837, r := 148279, t := 210637, hrt := by decide, hc1 := Block29952.hc1352837, hpExp := Block29952.hpExp352837, ht := by decide },
  { original := ⟨30167, by norm_num⟩, p := 352837, hp := Block29952.hp352837, r := 180019, t := 34269, hrt := by decide, hc1 := Block29952.hc1352837, hpExp := Block29952.hpExp352837, ht := by decide },
  { original := ⟨30168, by norm_num⟩, p := 352841, hp := Block29952.hp352841, r := 306705, t := 334210, hrt := by decide, hc1 := Block29952.hc1352841, hpExp := Block29952.hpExp352841, ht := by decide },
  { original := ⟨30169, by norm_num⟩, p := 352853, hp := Block29952.hp352853, r := 216707, t := 120139, hrt := by decide, hc1 := Block29952.hc1352853, hpExp := Block29952.hpExp352853, ht := by decide },
  { original := ⟨30170, by norm_num⟩, p := 352883, hp := Block29952.hp352883, r := 195884, t := 131451, hrt := by decide, hc1 := Block29952.hc1352883, hpExp := Block29952.hpExp352883, ht := by decide },
  { original := ⟨30171, by norm_num⟩, p := 352883, hp := Block29952.hp352883, r := 210634, t := 98798, hrt := by decide, hc1 := Block29952.hc1352883, hpExp := Block29952.hpExp352883, ht := by decide },
  { original := ⟨30172, by norm_num⟩, p := 352883, hp := Block29952.hp352883, r := 330535, t := 122634, hrt := by decide, hc1 := Block29952.hc1352883, hpExp := Block29952.hpExp352883, ht := by decide },
  { original := ⟨30173, by norm_num⟩, p := 352909, hp := Block29952.hp352909, r := 83436, t := 191093, hrt := by decide, hc1 := Block29952.hc1352909, hpExp := Block29952.hpExp352909, ht := by decide },
  { original := ⟨30174, by norm_num⟩, p := 352931, hp := Block29952.hp352931, r := 177096, t := 58830, hrt := by decide, hc1 := Block29952.hc1352931, hpExp := Block29952.hpExp352931, ht := by decide },
  { original := ⟨30175, by norm_num⟩, p := 352939, hp := Block29952.hp352939, r := 78777, t := 312219, hrt := by decide, hc1 := Block29952.hc1352939, hpExp := Block29952.hpExp352939, ht := by decide },
  { original := ⟨30176, by norm_num⟩, p := 352939, hp := Block29952.hp352939, r := 177089, t := 72541, hrt := by decide, hc1 := Block29952.hc1352939, hpExp := Block29952.hpExp352939, ht := by decide },
  { original := ⟨30177, by norm_num⟩, p := 352939, hp := Block29952.hp352939, r := 336090, t := 321118, hrt := by decide, hc1 := Block29952.hc1352939, hpExp := Block29952.hpExp352939, ht := by decide },
  { original := ⟨30178, by norm_num⟩, p := 352973, hp := Block29952.hp352973, r := 139457, t := 211767, hrt := by decide, hc1 := Block29952.hc1352973, hpExp := Block29952.hpExp352973, ht := by decide },
  { original := ⟨30179, by norm_num⟩, p := 352973, hp := Block29952.hp352973, r := 159554, t := 28635, hrt := by decide, hc1 := Block29952.hc1352973, hpExp := Block29952.hpExp352973, ht := by decide },
  { original := ⟨30180, by norm_num⟩, p := 352973, hp := Block29952.hp352973, r := 185314, t := 112571, hrt := by decide, hc1 := Block29952.hc1352973, hpExp := Block29952.hpExp352973, ht := by decide },
  { original := ⟨30181, by norm_num⟩, p := 353011, hp := Block29952.hp353011, r := 16360, t := 72517, hrt := by decide, hc1 := Block29952.hc1353011, hpExp := Block29952.hpExp353011, ht := by decide },
  { original := ⟨30182, by norm_num⟩, p := 353021, hp := Block29952.hp353021, r := 112499, t := 331854, hrt := by decide, hc1 := Block29952.hc1353021, hpExp := Block29952.hpExp353021, ht := by decide },
  { original := ⟨30183, by norm_num⟩, p := 353047, hp := Block29952.hp353047, r := 55397, t := 331046, hrt := by decide, hc1 := Block29952.hc1353047, hpExp := Block29952.hpExp353047, ht := by decide },
  { original := ⟨30184, by norm_num⟩, p := 353081, hp := Block29952.hp353081, r := 82846, t := 34909, hrt := by decide, hc1 := Block29952.hc1353081, hpExp := Block29952.hpExp353081, ht := by decide },
  { original := ⟨30185, by norm_num⟩, p := 353099, hp := Block29952.hp353099, r := 12869, t := 61803, hrt := by decide, hc1 := Block29952.hc1353099, hpExp := Block29952.hpExp353099, ht := by decide },
  { original := ⟨30186, by norm_num⟩, p := 353117, hp := Block29952.hp353117, r := 108057, t := 310574, hrt := by decide, hc1 := Block29952.hc1353117, hpExp := Block29952.hpExp353117, ht := by decide },
  { original := ⟨30187, by norm_num⟩, p := 353137, hp := Block29952.hp353137, r := 70960, t := 339969, hrt := by decide, hc1 := Block29952.hc1353137, hpExp := Block29952.hpExp353137, ht := by decide },
  { original := ⟨30188, by norm_num⟩, p := 353147, hp := Block29952.hp353147, r := 282801, t := 172514, hrt := by decide, hc1 := Block29952.hc1353147, hpExp := Block29952.hpExp353147, ht := by decide },
  { original := ⟨30189, by norm_num⟩, p := 353149, hp := Block29952.hp353149, r := 203370, t := 226098, hrt := by decide, hc1 := Block29952.hc1353149, hpExp := Block29952.hpExp353149, ht := by decide },
  { original := ⟨30190, by norm_num⟩, p := 353161, hp := Block29952.hp353161, r := 112300, t := 196030, hrt := by decide, hc1 := Block29952.hc1353161, hpExp := Block29952.hpExp353161, ht := by decide },
  { original := ⟨30191, by norm_num⟩, p := 353173, hp := Block29952.hp353173, r := 9994, t := 150546, hrt := by decide, hc1 := Block29952.hc1353173, hpExp := Block29952.hpExp353173, ht := by decide },
  { original := ⟨30192, by norm_num⟩, p := 353173, hp := Block29952.hp353173, r := 191578, t := 242736, hrt := by decide, hc1 := Block29952.hc1353173, hpExp := Block29952.hpExp353173, ht := by decide },
  { original := ⟨30193, by norm_num⟩, p := 353173, hp := Block29952.hp353173, r := 284038, t := 313064, hrt := by decide, hc1 := Block29952.hc1353173, hpExp := Block29952.hpExp353173, ht := by decide },
  { original := ⟨30194, by norm_num⟩, p := 353201, hp := Block29952.hp353201, r := 68714, t := 122714, hrt := by decide, hc1 := Block29952.hc1353201, hpExp := Block29952.hpExp353201, ht := by decide },
  { original := ⟨30195, by norm_num⟩, p := 353203, hp := Block29952.hp353203, r := 280178, t := 283625, hrt := by decide, hc1 := Block29952.hc1353203, hpExp := Block29952.hpExp353203, ht := by decide },
  { original := ⟨30196, by norm_num⟩, p := 353263, hp := Block29952.hp353263, r := 97575, t := 263163, hrt := by decide, hc1 := Block29952.hc1353263, hpExp := Block29952.hpExp353263, ht := by decide },
  { original := ⟨30197, by norm_num⟩, p := 353317, hp := Block29952.hp353317, r := 304353, t := 120989, hrt := by decide, hc1 := Block29952.hc1353317, hpExp := Block29952.hpExp353317, ht := by decide },
  { original := ⟨30198, by norm_num⟩, p := 353321, hp := Block29952.hp353321, r := 89631, t := 270311, hrt := by decide, hc1 := Block29952.hc1353321, hpExp := Block29952.hpExp353321, ht := by decide },
  { original := ⟨30199, by norm_num⟩, p := 353333, hp := Block29952.hp353333, r := 21541, t := 116902, hrt := by decide, hc1 := Block29952.hc1353333, hpExp := Block29952.hpExp353333, ht := by decide },
  { original := ⟨30200, by norm_num⟩, p := 353333, hp := Block29952.hp353333, r := 165310, t := 309411, hrt := by decide, hc1 := Block29952.hc1353333, hpExp := Block29952.hpExp353333, ht := by decide },
  { original := ⟨30201, by norm_num⟩, p := 353333, hp := Block29952.hp353333, r := 241708, t := 280353, hrt := by decide, hc1 := Block29952.hc1353333, hpExp := Block29952.hpExp353333, ht := by decide },
  { original := ⟨30202, by norm_num⟩, p := 353341, hp := Block29952.hp353341, r := 315650, t := 184574, hrt := by decide, hc1 := Block29952.hc1353341, hpExp := Block29952.hpExp353341, ht := by decide },
  { original := ⟨30203, by norm_num⟩, p := 353359, hp := Block29952.hp353359, r := 329340, t := 297959, hrt := by decide, hc1 := Block29952.hc1353359, hpExp := Block29952.hpExp353359, ht := by decide },
  { original := ⟨30204, by norm_num⟩, p := 353389, hp := Block29952.hp353389, r := 95282, t := 314502, hrt := by decide, hc1 := Block29952.hc1353389, hpExp := Block29952.hpExp353389, ht := by decide },
  { original := ⟨30205, by norm_num⟩, p := 353411, hp := Block29952.hp353411, r := 133007, t := 94929, hrt := by decide, hc1 := Block29952.hc1353411, hpExp := Block29952.hpExp353411, ht := by decide },
  { original := ⟨30206, by norm_num⟩, p := 353429, hp := Block29952.hp353429, r := 245080, t := 55403, hrt := by decide, hc1 := Block29952.hc1353429, hpExp := Block29952.hpExp353429, ht := by decide },
  { original := ⟨30207, by norm_num⟩, p := 353453, hp := Block29952.hp353453, r := 248309, t := 2029, hrt := by decide, hc1 := Block29952.hc1353453, hpExp := Block29952.hpExp353453, ht := by decide },
  { original := ⟨30208, by norm_num⟩, p := 353459, hp := Block29952.hp353459, r := 69063, t := 326882, hrt := by decide, hc1 := Block29952.hc1353459, hpExp := Block29952.hpExp353459, ht := by decide },
  { original := ⟨30209, by norm_num⟩, p := 353459, hp := Block29952.hp353459, r := 84230, t := 282902, hrt := by decide, hc1 := Block29952.hc1353459, hpExp := Block29952.hpExp353459, ht := by decide },
  { original := ⟨30210, by norm_num⟩, p := 353459, hp := Block29952.hp353459, r := 259813, t := 97134, hrt := by decide, hc1 := Block29952.hc1353459, hpExp := Block29952.hpExp353459, ht := by decide },
  { original := ⟨30211, by norm_num⟩, p := 353471, hp := Block29952.hp353471, r := 222058, t := 41935, hrt := by decide, hc1 := Block29952.hc1353471, hpExp := Block29952.hpExp353471, ht := by decide },
  { original := ⟨30212, by norm_num⟩, p := 353501, hp := Block29952.hp353501, r := 322345, t := 180038, hrt := by decide, hc1 := Block29952.hc1353501, hpExp := Block29952.hpExp353501, ht := by decide },
  { original := ⟨30213, by norm_num⟩, p := 353527, hp := Block29952.hp353527, r := 66304, t := 319401, hrt := by decide, hc1 := Block29952.hc1353527, hpExp := Block29952.hpExp353527, ht := by decide },
  { original := ⟨30214, by norm_num⟩, p := 353531, hp := Block29952.hp353531, r := 200436, t := 100184, hrt := by decide, hc1 := Block29952.hc1353531, hpExp := Block29952.hpExp353531, ht := by decide },
  { original := ⟨30215, by norm_num⟩, p := 353567, hp := Block29952.hp353567, r := 296051, t := 86293, hrt := by decide, hc1 := Block29952.hc1353567, hpExp := Block29952.hpExp353567, ht := by decide },
  { original := ⟨30216, by norm_num⟩, p := 353611, hp := Block29952.hp353611, r := 181757, t := 144194, hrt := by decide, hc1 := Block29952.hc1353611, hpExp := Block29952.hpExp353611, ht := by decide },
  { original := ⟨30217, by norm_num⟩, p := 353629, hp := Block29952.hp353629, r := 121204, t := 333913, hrt := by decide, hc1 := Block29952.hc1353629, hpExp := Block29952.hpExp353629, ht := by decide },
  { original := ⟨30218, by norm_num⟩, p := 353641, hp := Block29952.hp353641, r := 246887, t := 224057, hrt := by decide, hc1 := Block29952.hc1353641, hpExp := Block29952.hpExp353641, ht := by decide },
  { original := ⟨30219, by norm_num⟩, p := 353657, hp := Block29952.hp353657, r := 85293, t := 154808, hrt := by decide, hc1 := Block29952.hc1353657, hpExp := Block29952.hpExp353657, ht := by decide },
  { original := ⟨30220, by norm_num⟩, p := 353657, hp := Block29952.hp353657, r := 160358, t := 267405, hrt := by decide, hc1 := Block29952.hc1353657, hpExp := Block29952.hpExp353657, ht := by decide },
  { original := ⟨30221, by norm_num⟩, p := 353657, hp := Block29952.hp353657, r := 176003, t := 285101, hrt := by decide, hc1 := Block29952.hc1353657, hpExp := Block29952.hpExp353657, ht := by decide },
  { original := ⟨30222, by norm_num⟩, p := 353677, hp := Block29952.hp353677, r := 70920, t := 188774, hrt := by decide, hc1 := Block29952.hc1353677, hpExp := Block29952.hpExp353677, ht := by decide },
  { original := ⟨30223, by norm_num⟩, p := 353681, hp := Block29952.hp353681, r := 316077, t := 214170, hrt := by decide, hc1 := Block29952.hc1353681, hpExp := Block29952.hpExp353681, ht := by decide },
  { original := ⟨30224, by norm_num⟩, p := 353699, hp := Block29952.hp353699, r := 73613, t := 301194, hrt := by decide, hc1 := Block29952.hc1353699, hpExp := Block29952.hpExp353699, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime29952 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert29952 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert29952_original : CertSeq 29952 cert29952 := by intro i; fin_cases i <;> rfl

theorem cert29952_rawRoot (i : Fin 256) : rawEval (cert29952 i).p (cert29952 i).r = 0 := by
  exact cert_rawRoot (cert29952 i)

@[simp] theorem prime29952_absNorm (i : Fin 256) :
    (prime29952 i).asIdeal.absNorm = (cert29952 i).p := by
  simp [prime29952]

@[simp] theorem prime29952_inertiaDeg (i : Fin 256) :
    (prime29952 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime29952]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert29952_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert29952_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime29952_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime29952_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
